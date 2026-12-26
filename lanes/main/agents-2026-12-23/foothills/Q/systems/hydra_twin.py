# Hydra, head farthest to the right, with an exception for twins: if the last two subtrees at the root are equal,
# the cut makes no copies
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import hydra_right as H
KIND='tree'; elements=H.elements; sample=H.sample
def calls(t,n): return H.calls(t,0 if len(t)>1 and t[-1]==t[-2] else n)
