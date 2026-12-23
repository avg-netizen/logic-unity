#!/bin/bash
# commit.sh "<subject>" <file>...: commit exactly these files (paths from the repository root), one agent at a time
cd /home/other/storage/projects/palace2/projects/logic-unity || exit 1
exec 9>/home/other/.cache/logic-unity-commit.lock; flock 9
s=$1; shift
git add -- "$@" && git commit -q -m "$s

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>" -- "$@" && git log --oneline -1
