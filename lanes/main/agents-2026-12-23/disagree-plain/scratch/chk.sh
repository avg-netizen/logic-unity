timeout ${2:-170} bash checkfull.sh $1 ${3:-165} >/dev/null; cut -c1-1000 $1.log | sed 's/^\/home.*scratch\///' | head -c ${4:-5000}
