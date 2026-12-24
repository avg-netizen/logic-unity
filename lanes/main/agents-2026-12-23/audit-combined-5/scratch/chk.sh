bash checkfull.sh $1 ${2:-165} >/dev/null; grep -v '^lean-slot' $1.log | cut -c1-1000 | sed 's/^\/home.*scratch\///' | head -c ${3:-9000}; tail -c 200 $1.log | grep -c . ; ls -la $1.log
