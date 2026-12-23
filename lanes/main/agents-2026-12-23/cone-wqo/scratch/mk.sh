#!/bin/bash
# mk.sh Name: header + common header + body
cat h-$1.txt hdr.txt b-$1.txt > $1.lean
