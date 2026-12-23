#!/bin/bash
# six3.sh: waits for the end of six2.sh, then asks for OrdA on the outside tapes with 6 rows
cd "$(dirname "$0")"; until grep -q EXIT k6u.txt.err 2>/dev/null; do sleep 15; done; ./ca.sh out6.in a6.txt 16 20
