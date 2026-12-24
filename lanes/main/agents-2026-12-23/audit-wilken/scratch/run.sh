cd "$(dirname "$0")"
python3 -I -u -c "
import sys; sys.argv=['x','$2']; sys.path.insert(0,'.')
exec(open('$1.py').read())" > $1-$2.log 2>&1
