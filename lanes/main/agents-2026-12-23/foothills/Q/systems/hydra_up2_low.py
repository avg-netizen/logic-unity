# hydra_up2.py on trees of height at most 3 only (steps do not make trees higher)
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import hydra_up2 as H
KIND='tree'; calls=H.calls
def high(t): return 1+max(map(high,t)) if t else 0
def elements(n): return [t for t in H.elements(n) if high(t)<=3]
def sample(r):
    while 1:
        t=H.sample(r)
        if high(t)<=3: return t
