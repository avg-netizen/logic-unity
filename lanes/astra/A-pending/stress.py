"""Longer scoped terms, and explicit two- and three-binder capture tests."""
from collections import Counter
import json
import random
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp as B
import level4 as L
from check_rules import compare
from scoped_terms import Node, rows_of, step, term_of

N = Node('N')
K = Node('K')


def generated(rng, n):
    rows = []
    path = []
    for i in range(3,n+3):
        choices = [(('N',0), (), 0, ())]
        weights = [1]
        for j,(a, h, parent, grand, env) in enumerate(path):
            pre = tuple(path[:j+1])
            def option(row, context, weight):
                choices.append((row,pre,a,context))
                weights.append(weight * (5 if j+1 == len(path) else 1))
            option(('N',a), env, 1)
            for tri in env:
                option(('K',)+tri+(a,),env,5)
            if h in ('N','K') and parent:
                option(('C',parent,a),env,8)
            if h == 'C':
                tri = (grand,parent,a)
                option(('T',)+tri,(tri,)+env,10)
        row,pre,parent,env = rng.choices(choices,weights,k=1)[0]
        rows.append(row)
        path = list(pre) + [(i,row[0],parent,pre[-1][2] if pre else 0, env)]
    return tuple(rows)


def named():
    def nest(owner, f):
        return Node(owner.head, owner.kids+(Node('C',(Node('T',f),)),), owner.depth)
    # The innermost source has a K head. It also contains a local unit whose two K
    # references are respectively local and free when that source is transplanted.
    inner = nest(K,(K,Node('K',(),1)))
    inner = nest(inner,(K,))
    t = (Node('N',(nest(Node('N',(N,)),(inner,)),)),)
    s = rows_of(t)
    assert term_of(s) == t
    compare(s,3)
    tag, result = step(t)
    copied = result[0].kids[0].kids[-1].kids[0].kids[0].kids[-1].kids[0].kids[0]
    assert copied.head == 'K' and copied.depth == 1
    assert [v.depth for v in copied.kids[0].kids[0].kids] == [0,2]
    return {'rows':s,'case':tag,'copied_head_depth':copied.depth,
            'depths_inside_copied_marker':[v.depth for v in copied.kids[0].kids[0].kids]}


def main():
    rng = random.Random(1163)
    seen = set()
    cases = Counter()
    depths = Counter()
    def depth(n):
        return max([n.depth if n.head == 'K' else -1]+[depth(k) for k in n.kids])
    while len(seen)<10000:
        s = generated(rng,rng.randint(10,30))
        if s in seen or not any(r[0]=='K' for r in s):
            continue
        seen.add(s)
        tag, outputs = compare(s,3)
        cases[tag]+=1
        depths[max(map(depth,term_of(s)))]+=1
        for out in outputs:
            compare(out,2)
    return {'seed':1163,'distinct_inputs':len(seen),'variable_rows':[10,30],
            'first_mmax':3,'second_mmax':2,'cases':cases,'max_K_depth':depths,'capture':named()}


if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
