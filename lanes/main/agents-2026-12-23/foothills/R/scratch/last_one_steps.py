import sys; sys.dont_write_bytecode=True
import importlib
mod=importlib.import_module(sys.argv[4]); import testlim
lim=[None if x=='n' else int(x) for x in sys.argv[3].split(',')]
testlim.run(int(sys.argv[1]),int(sys.argv[2]),lim,mod.rule(lim))
