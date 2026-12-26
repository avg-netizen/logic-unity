# The worms read from the other end
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import worms as W
KIND='word'; elements=W.elements; sample=W.sample
def calls(x,n): return [y[::-1] for y in W.calls(x[::-1],n)]
