#!/bin/bash
# mk.sh <Name>: <Name>.body with the line @@@ replaced by the common header hd.txt
cd "$(dirname "$0")" && sed -e '/^@@@$/{r hd.txt
d}' $1.body > $1.lean
