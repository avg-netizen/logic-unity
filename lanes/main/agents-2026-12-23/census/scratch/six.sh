#!/bin/bash
# six.sh: orb on the tapes with 6 rows, in 16 parts one after the other; r6.P.out
cd "$(dirname "$0")"; ulimit -v 8000000
for p in $(seq 0 15); do ./orb 1000000 20000 6 $p 16 > r6.$p.out 2> r6.$p.err; echo "part $p EXIT $? lines $(wc -l < r6.$p.out) $(date +%T)" >> six.log; done
