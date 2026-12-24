import glob,re,os
D='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/'
st={}
for f in sorted(glob.glob(D+'*.md')):
    t=open(f,errors='replace').read()
    m=re.search(r'(?im)^\W*status\W*[:：]?\W*(\w+)',t)
    s=m[1].upper() if m else 'NONE'
    st.setdefault(s,[]).append(os.path.basename(f))
for k,v in st.items():
    print(k,len(v)); 
    if k not in('DONE','RELEASED','ABANDONED','COMPLETE','COMPLETED'): print('   ','\n    '.join(v[-40:]))
