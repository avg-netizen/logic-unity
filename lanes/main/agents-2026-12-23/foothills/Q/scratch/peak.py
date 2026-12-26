"""runs a command, then prints its peak memory and time"""
import sys,subprocess,resource,time
t=time.time(); c=subprocess.call(sys.argv[1:]); print(f'PEAK {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1048576:.1f} GB, {time.time()-t:.0f} s',flush=True); sys.exit(c)
