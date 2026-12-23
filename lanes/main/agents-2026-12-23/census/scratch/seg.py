import sys
f,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
L=[l.split()[1:] for l in open(f)]
def t(r): return '['+','.join('([%s],%s)'%tuple(w.split('/')) for w in r)+']'
print('import LogicUnity.CrossRepo.RoadCrossRootOpsCount\n'+''.join(open('Four.lean').readlines()[1:4]))
print('def a : Pat := %s\ndef b : Pat := %s\nset_option maxHeartbeats 0 in\ntheorem one : walk b %d a = true := by decide +kernel\n#eval do IO.println ((← IO.FS.readFile "/proc/self/status").drop 700)'%(t(L[a]),t(L[b]),b-a))
