sed -e '/^HDR$/{r hdr.txt
d}' $1 > $2.lean; ../../tools/check.sh $2 ${3:-300}
