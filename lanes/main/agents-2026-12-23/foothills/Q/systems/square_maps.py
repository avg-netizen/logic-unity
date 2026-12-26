# square.py with its own list of maps: shows the use of maps()
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import square as Q
KIND='word'; inside=Q.inside; elements=Q.elements; calls=Q.calls; sample=Q.sample
def maps():
    rests=[('nothing',lambda x:()),('the word without its last letter',lambda x:x[:-1])]
    parts=rests+[('the letters 0',lambda x:(0,)*x.count(0))]
    labels=[('length',len),('2 if the last letter is a 1 in a square place, else 1',lambda x:2 if x[-1]==1 and Q.sq(len(x)) else 1)]
    return rests,parts,labels
