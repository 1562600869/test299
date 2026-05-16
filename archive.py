#!/usr/bin/env python3
import sys
import os
import re
import time
import sqlite3
import urllib.request
import urllib.parse
import urllib.robotparser
from html.parser import HTMLParser
from collections import deque
from urllib.parse import urljoin, urlparse
import argparse
import json
import hashlib


class SimpleHTMLParser(HTMLParser):
    VOID_ELEMENTS = {'br', 'img', 'input', 'meta', 'link', 'hr', 'area', 'base', 'col', 'embed', 'param', 'source', 'track', 'wbr'}
    
    def __init__(self):
        super().__init__()
        self.title = ""
        self.meta = {}
        self.links = []
        self.images = []
        self.stylesheets = []
        self.tags_stack = []
        self.content_parts = []
        self.in_noise_tag = False
        self.noise_tags = {'script', 'style', 'nav', 'footer', 'header', 'aside', 'iframe', 'noscript'}
        
    def handle_starttag(self, tag, attrs):
        attrs_dict = dict(attrs)
        
        if tag not in self.VOID_ELEMENTS:
            self.tags_stack.append(tag)
        
        if tag in self.noise_tags:
            self.in_noise_tag = True
            
        if tag == 'a' and 'href' in attrs_dict:
            href = attrs_dict['href']
            if not href.startswith(('javascript:', 'mailto:', '#')):
                self.links.append(href)
                
        if tag == 'img' and 'src' in attrs_dict:
            self.images.append(attrs_dict['src'])
            
        if tag == 'link' and 'rel' in attrs_dict and attrs_dict['rel'] == 'stylesheet':
            if 'href' in attrs_dict:
                self.stylesheets.append(attrs_dict['href'])
                
        if tag == 'meta':
            if 'name' in attrs_dict and 'content' in attrs_dict:
                self.meta[attrs_dict['name']] = attrs_dict['content']
            elif 'property' in attrs_dict and 'content' in attrs_dict:
                self.meta[attrs_dict['property']] = attrs_dict['content']
                
    def handle_endtag(self, tag):
        if self.tags_stack and self.tags_stack[-1] == tag:
            self.tags_stack.pop()
            
        if tag in self.noise_tags and not any(t in self.noise_tags for t in self.tags_stack):
            self.in_noise_tag = False
            
    def handle_data(self, data):
        if not self.in_noise_tag:
            stripped = data.strip()
            if stripped:
                if self.tags_stack and self.tags_stack[-1] == 'title':
                    self.title = stripped
                self.content_parts.append(stripped)
                
    def get_clean_text(self):
        return ' '.join(self.content_parts)


class Readability:
    def __init__(self, html):
        self.html = html
        self.parser = SimpleHTMLParser()
        self.parser.feed(html)
        
    def extract_content(self):
        paragraphs = re.findall(r'<p[^>]*>(.*?)</p>', self.html, re.DOTALL | re.IGNORECASE)
        clean_paragraphs = []
        
        for p in paragraphs:
            text = re.sub(r'<[^>]+>', '', p)
            text = re.sub(r'\s+', ' ', text).strip()
            if len(text) > 50:
                clean_paragraphs.append(text)
                
        if clean_paragraphs:
            return '\n\n'.join(clean_paragraphs)
        return self.parser.get_clean_text()


class RobotsChecker:
    def __init__(self):
        self.robot_rules = {}
        
    def _path_to_regex(self, path):
        pattern = path.replace('*', '.*').replace('?', '.')
        pattern = re.escape(pattern).replace(r'\.\*', '.*').replace(r'\.', '.')
        return pattern
        
    def _parse_robots_txt(self, base_url):
        robots_url = urljoin(base_url, '/robots.txt')
        disallow_patterns = []
        crawl_delay = 1
        
        try:
            headers = {'User-Agent': '*'}
            req = urllib.request.Request(robots_url, headers=headers)
            with urllib.request.urlopen(req, timeout=10) as response:
                content = response.read().decode('utf-8', errors='ignore')
                
            in_user_agent = False
            for line in content.split('\n'):
                line = line.strip()
                if not line or line.startswith('#'):
                    continue
                    
                if ':' not in line:
                    continue
                    
                key, value = line.split(':', 1)
                key = key.strip().lower()
                value = value.strip()
                
                if key == 'user-agent':
                    in_user_agent = (value == '*' or value == 'WebArchiver')
                elif in_user_agent and key == 'disallow':
                    if value:
                        disallow_patterns.append(self._path_to_regex(value))
                elif in_user_agent and key == 'crawl-delay':
                    try:
                        crawl_delay = float(value)
                    except:
                        pass
                        
        except Exception as e:
            pass
            
        return disallow_patterns, crawl_delay
        
    def can_fetch(self, url):
        parsed = urlparse(url)
        base_url = f"{parsed.scheme}://{parsed.netloc}"
        
        if base_url not in self.robot_rules:
            disallow_patterns, crawl_delay = self._parse_robots_txt(base_url)
            self.robot_rules[base_url] = (disallow_patterns, crawl_delay)
            
        disallow_patterns, _ = self.robot_rules[base_url]
        path = parsed.path
        
        for pattern in disallow_patterns:
            if re.match(pattern, path):
                return False
                
        return True
        
    def get_crawl_delay(self, url):
        parsed = urlparse(url)
        base_url = f"{parsed.scheme}://{parsed.netloc}"
        
        if base_url not in self.robot_rules:
            disallow_patterns, crawl_delay = self._parse_robots_txt(base_url)
            self.robot_rules[base_url] = (disallow_patterns, crawl_delay)
            
        _, crawl_delay = self.robot_rules[base_url]
        return crawl_delay if crawl_delay else 1


class URLManager:
    def __init__(self, db_path='visited_urls.db'):
        self.db_path = db_path
        self._ensure_dir()
        self._init_db()
        
    def _ensure_dir(self):
        dir_path = os.path.dirname(self.db_path)
        if dir_path and not os.path.exists(dir_path):
            os.makedirs(dir_path, exist_ok=True)
        
    def _init_db(self):
        conn = sqlite3.connect(self.db_path)
        cursor = conn.cursor()
        cursor.execute('''
            CREATE TABLE IF NOT EXISTS visited_urls (
                url TEXT PRIMARY KEY,
                visited_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )
        ''')
        conn.commit()
        conn.close()
        
    def is_visited(self, url):
        conn = sqlite3.connect(self.db_path)
        cursor = conn.cursor()
        cursor.execute('SELECT 1 FROM visited_urls WHERE url = ?', (url,))
        result = cursor.fetchone() is not None
        conn.close()
        return result
        
    def mark_visited(self, url):
        conn = sqlite3.connect(self.db_path)
        cursor = conn.cursor()
        try:
            cursor.execute('INSERT INTO visited_urls (url) VALUES (?)', (url,))
            conn.commit()
        except sqlite3.IntegrityError:
            pass
        conn.close()
        
    def count_visited(self):
        conn = sqlite3.connect(self.db_path)
        cursor = conn.cursor()
        cursor.execute('SELECT COUNT(*) FROM visited_urls')
        count = cursor.fetchone()[0]
        conn.close()
        return count


class WebArchiver:
    def __init__(self, output_dir='archive'):
        self.output_dir = output_dir
        self.robots_checker = RobotsChecker()
        self.url_manager = URLManager(os.path.join(output_dir, 'visited_urls.db') if output_dir else 'visited_urls.db')
        
    def ensure_dir(self, path):
        dir_path = os.path.dirname(path)
        if dir_path and not os.path.exists(dir_path):
            os.makedirs(dir_path, exist_ok=True)
            
    def get_local_path(self, url):
        parsed = urlparse(url)
        path = parsed.netloc + parsed.path
        
        if not path.endswith('.html') and not path.endswith('/'):
            path += '.html'
        elif path.endswith('/'):
            path += 'index.html'
            
        return os.path.join(self.output_dir, path)
        
    def download_url(self, url):
        if not self.robots_checker.can_fetch(url):
            print(f"Robots.txt disallows: {url}")
            return None
            
        delay = self.robots_checker.get_crawl_delay(url)
        time.sleep(delay)
        
        try:
            headers = {'User-Agent': 'Mozilla/5.0 (compatible; WebArchiver/1.0)'}
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=30) as response:
                return response.read()
        except Exception as e:
            print(f"Error downloading {url}: {e}")
            return None
            
    def fetch(self, url):
        content = self.download_url(url)
        if content is None:
            return False
            
        local_path = self.get_local_path(url)
        self.ensure_dir(local_path)
        
        with open(local_path, 'wb') as f:
            f.write(content)
            
        print(f"Saved to: {local_path}")
        return True
        
    def extract(self, html_content, base_url=None):
        if isinstance(html_content, bytes):
            html_content = html_content.decode('utf-8', errors='ignore')
            
        parser = SimpleHTMLParser()
        parser.feed(html_content)
        
        readability = Readability(html_content)
        content = readability.extract_content()
        
        links = []
        for href in parser.links:
            if base_url:
                href = urljoin(base_url, href)
            links.append(href)
            
        images = []
        for src in parser.images:
            if base_url:
                src = urljoin(base_url, src)
            images.append(src)
            
        result = {
            'title': parser.title,
            'content': content,
            'links': links,
            'images': images,
            'meta': parser.meta
        }
        
        return result
        
    def crawl(self, start_url, max_depth=2):
        queue = deque([(start_url, 0)])
        parsed_start = urlparse(start_url)
        base_domain = parsed_start.netloc
        count = 0
        
        while queue:
            url, depth = queue.popleft()
            
            if self.url_manager.is_visited(url) or depth > max_depth:
                continue
                
            parsed = urlparse(url)
            if parsed.netloc != base_domain:
                continue
                
            print(f"Crawling [{depth}/{max_depth}]: {url}")
            self.url_manager.mark_visited(url)
            count += 1
            
            content = self.download_url(url)
            if content is None:
                continue
                
            local_path = self.get_local_path(url)
            self.ensure_dir(local_path)
            
            try:
                html_str = content.decode('utf-8', errors='ignore')
                result = self.extract(html_str, url)
                
                with open(local_path, 'w', encoding='utf-8') as f:
                    f.write(html_str)
                    
                json_path = local_path.replace('.html', '.json')
                with open(json_path, 'w', encoding='utf-8') as f:
                    json.dump(result, f, ensure_ascii=False, indent=2)
                    
                if depth < max_depth:
                    for link in result['links']:
                        if not self.url_manager.is_visited(link):
                            queue.append((link, depth + 1))
                            
            except Exception as e:
                print(f"Error processing {url}: {e}")
                
        print(f"Crawling complete. Visited {count} pages.")


def main():
    parser = argparse.ArgumentParser(description='Web Content Extraction and Archiving Tool')
    subparsers = parser.add_subparsers(dest='command', required=True)
    
    fetch_parser = subparsers.add_parser('fetch', help='Download a single webpage')
    fetch_parser.add_argument('url', help='URL to fetch')
    fetch_parser.add_argument('-o', '--output', default='archive', help='Output directory')
    
    extract_parser = subparsers.add_parser('extract', help='Extract content from HTML')
    extract_parser.add_argument('input', help='HTML file or URL')
    extract_parser.add_argument('--url', help='Base URL for resolving relative links')
    
    crawl_parser = subparsers.add_parser('crawl', help='Crawl website recursively')
    crawl_parser.add_argument('url', help='Start URL')
    crawl_parser.add_argument('-d', '--depth', type=int, default=2, help='Maximum crawl depth')
    crawl_parser.add_argument('-o', '--output', default='archive', help='Output directory')
    
    args = parser.parse_args()
    
    if args.command == 'fetch':
        archiver = WebArchiver(args.output)
        archiver.fetch(args.url)
        
    elif args.command == 'extract':
        if args.input.startswith(('http://', 'https://')):
            archiver = WebArchiver()
            content = archiver.download_url(args.input)
            if content:
                result = archiver.extract(content, args.input)
                print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            with open(args.input, 'r', encoding='utf-8') as f:
                content = f.read()
            archiver = WebArchiver()
            result = archiver.extract(content, args.url)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            
    elif args.command == 'crawl':
        archiver = WebArchiver(args.output)
        archiver.crawl(args.url, args.depth)


if __name__ == '__main__':
    main()
