# LeikeHeizmann14-Ex9  
from loopdsl import loop
VARS,step,elements,order = loop('p:N q:N',['q>0,p>0,q<p: q=q-1', 'q>0,p>0,p<q: p=p-1'],['p>0,q>0,p<q: p', 'p>0,q>0,q<p: q'])
