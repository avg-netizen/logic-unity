#!/bin/bash
# mk2.sh Name: as mk.sh, but the short names S F K of TrackA stay closed (for modules on row shapes)
sed 's/^open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw/open LogicUnity.TrackA hiding S F K\nopen Ordinal LogicUnity.TrackA.Raw/' hdr.txt | cat h-$1.txt - b-$1.txt > $1.lean
