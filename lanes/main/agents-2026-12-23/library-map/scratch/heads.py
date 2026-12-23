"""name | title | short extract of the header, for all modules of mods.txt (reading aid)"""
import re,sys
from maplib import *
for l in open('mods.txt'):
    n=l.strip()[len(P):];t=open(R+'lean/'+l.strip().replace('.','/')+'.lean').read()
    m=re.search(r'/-!(.*?)-/',t,re.S);h=m.group(1) if m else ''
    ti=re.search(r'^\s*#+ (.*)',h,re.M);title=ti.group(1) if ti else ''
    b=h.replace(ti.group(0),'',1) if ti else h
    b=' '.join(b.split());title=title.replace('CROSS-ROOT: ','')
    b=re.sub(r'\(?A-R\d+[^ )]*\)?','',b)
    if len(b)>210:
        i=b.find('**'); b=b[:210] if i<0 or i<90 else b[:80]+' … '+b[i:i+140]
    print(f'{n}|{title}|{b}')
