# The test of gaps.py is not empty: with gaps too short for the tuples, or different finite gaps, common types are ordered differently.
from gaps import cmp
for eq,g,h,m,Lm in [((1,),[1,4],[2,4],1,3),((1,),[2,4],[3,4],1,3),((1,1),[3,0,3],[3,1,3],1,3),((1,1),[3,1,3],[3,2,3],1,3),((1,),[0,4],[1,4],2,2),((1,),[1,4],[3,4],2,2)]:
    a,b,c,bad=cmp(eq,g,h,m,Lm); print(m,Lm,eq,g,h,'common',c,'order different',len(bad),bad[:1])
