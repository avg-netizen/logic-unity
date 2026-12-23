#!/bin/bash
# six2.sh: classes of the tapes with 6 rows whose calls do not lead to the base
cd "$(dirname "$0")"; ./cl.sh r6l.in k6l.txt 16 20; ./cl.sh r6u.in k6u.txt 12 6
