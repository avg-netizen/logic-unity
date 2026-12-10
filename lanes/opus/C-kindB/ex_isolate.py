from common import *
E = np.array([[1,1,0],[0,0,0],[0,0,1]],dtype=object)*Fr(1)
Id = np.eye(3,dtype=int).astype(object)*Fr(1)
R = np.array([[1,0,0],[0,0,1],[0,0,1]],dtype=object)*Fr(1)
M = {'f':Id,'0':Id,'1':E,'2':E,'t':E,'L':E,'R':R}
for nm,G in gaps(M).items(): assert (G==0).all(), nm
for nm,G in gaps(isolate(M,1)).items(): print(nm, G.tolist())
