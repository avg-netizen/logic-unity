"""Locally bound heads for the depth-first N/C/T/K grammar. No raw operation in step()."""
from dataclasses import dataclass, replace
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import level4 as L


@dataclass(frozen=True)
class Node:
    head: str
    kids: tuple = ()
    depth: int = 0  # on K: 0 denotes the enclosing marker, 1 the next enclosing marker


def term_of(seq):
    roots = L.parse(seq)
    if roots is None:
        return None

    def node(items, env):
        tag, depth = 'N', 0
        if items and items[0][0] == 'copy':
            tag, depth = 'K', env.index(items[0][1])
            items = items[1:]
        kids = tuple(node(it[1], env) if it[0] == 'child' else unit(it[1], env) for it in items)
        return Node(tag, kids, depth)

    def unit(forest, env):
        kids = []
        for el in forest:
            if L.is_marker(el):
                nested = (el[2],) + env
                kids.append(Node('T', tuple(node(it[1], nested) for it in el[1])))
            else:
                kids.append(node(el, env))
        return Node('C', tuple(kids))

    return tuple(node(items, ()) for items in roots)


def rows_of(roots):
    rows = []

    def visit(n, parent, grandparent, tri, env):
        i = len(rows) + 3
        if n.head == 'K':
            row = ('K',) + env[n.depth] + (parent,)
        elif n.head == 'C':
            row = ('C', grandparent, parent)
            tri = (grandparent, parent, i)
        elif n.head == 'T':
            row = ('T',) + tri
            env = (tri,) + env
        else:
            row = ('N', parent)
        rows.append(row)
        for child in n.kids:
            visit(child, i, parent, tri, env)

    for root in roots:
        visit(root, 0, 0, None, ())
    return tuple(rows)


def lift(n, by, cutoff=0):
    """Transport a source node past 'by' enclosing markers; protect internal binders."""
    if by == 0:
        return n
    depth = n.depth + by if n.head == 'K' and n.depth >= cutoff else n.depth
    cut = cutoff + (n.head == 'T')
    return Node(n.head, tuple(lift(k, by, cut) for k in n.kids), depth)


def step(roots, m=0):
    """One successor, limit E(m), or transient step. Walk only the rightmost path."""
    if not roots:
        return 'zero', roots
    if not roots[-1].kids:
        return 'successor', roots[:-1]

    def descend(n, source, env):
        # source is (snapshot of the unit's owner, lexical depth at its capture)
        if not n.kids:
            snap, depth = env[n.depth] if n.head == 'K' else source
            return 'M', (lift(snap, len(env) - depth),)
        last = n.kids[-1]
        prefix = replace(n, kids=n.kids[:-1])
        if last == Node('N'):
            return 'limit', (prefix,) * (2 ** m)
        if last.head == 'C':
            source = (prefix, len(env))
        # The binder is in scope below T. The row T itself reads the unit's source.
        if n.head == 'T':
            env = (source,) + env
        case, tail = descend(last, source, env)
        return case, (replace(n, kids=prefix.kids + tail),)

    case, tail = descend(roots[-1], None, ())
    return case, roots[:-1] + tail


def sequences(bound):
    """Generate the legal next rows directly from the current ancestor path.
    Stack records (index, head, parent, grandparent, marker triples)."""
    def visit(s, stack):
        yield s
        if len(s) == bound:
            return
        i = len(s) + 3
        yield from visit(s + (('N', 0),), ((i, 'N', 0, 0, ()),))
        for j, (a, h, parent, grand, env) in enumerate(stack):
            prefix = stack[:j + 1]
            choices = [(('N', a), env)] + [(('K',) + tri + (a,), env) for tri in env]
            if h in ('N', 'K') and parent:
                choices.append((('C', parent, a), env))
            if h == 'C':
                tri = (grand, parent, a)
                choices.append((('T',) + tri, (tri,) + env))
            for row, scope in choices:
                yield from visit(s + (row,), prefix + ((i, row[0], a, parent, scope),))
    yield from visit((), ())
