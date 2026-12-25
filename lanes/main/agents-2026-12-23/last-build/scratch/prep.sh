#!/bin/bash
# prep.sh [write]: own.txt, new.txt; the six root files and MODULES.md from what is committed at HEAD (without "write": only the check)
# BASE: the commit that is built; SKIP: files of running lanes, committed but unfinished, that stay out (a regular expression on the path)
export BASE=${BASE:-HEAD} SKIP=${SKIP-'RoadPatMatAdd|RoadPatOrd(?!Trans)|GeminiCrossRootOrdECallOut'}
D=$(cd "$(dirname "$0")" && pwd); A=$D/../..
python3 $D/lists.py && python3 $A/check-gemini-3/scratch/roots.py $1 && python3 $A/clean-up-3/scratch/rest.py $1 && python3 $D/modules.py $1
