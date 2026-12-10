"""A partial numerical valuation. Explicitly reject unresolved operator compositions."""
from scoped_terms import Node, term_of
import ordinals as o


class Unsupported(Exception):
    pass


def action(r, s):
    if r == 0:
        return o.add(s, o.power(s))
    i = o.power(o.power(s))
    return o.phi(r-1, i, o.index(r-1, i, s))


def apply(r, i, c, s):
    """Hier (MH g_r i) c s, in relative Veblen form."""
    if not i and not c:
        return action(r, s)
    limit = i and i[-1] != o.ONE[0]
    if not c and not limit:
        return apply(r, i[:-1], o.power(s), s)
    # For limit i, MH already advances along the range. Otherwise Hier at 1 does.
    level = i if limit else o.add(o.ONE, i)
    e = c if limit else o.minus_left_one(c)
    b = o.index(r, level, s)
    return o.phi(r, level, o.add(b, o.power(e)) if e else b)


def uses(n, depth=0):
    return (n.head == 'K' and n.depth == depth) or any(
        uses(q, depth + (n.head == 'T')) for q in n.kids)


def items(n, env):
    s = env[n.depth] if n.head == 'K' else o.ZERO
    for k in n.kids:
        if k.head == 'C':
            s = unit(k, s, env)
        else:
            s = o.add(s, o.power(items(k, env)))
    return s


def unit(u, s, env):
    r, i, c = 0, o.ZERO, o.ZERO
    at_limit = False
    for j, k in enumerate(u.kids):
        if k.head != 'T':
            c = o.add(c, o.power(items(k, env)))
            continue
        if c or at_limit:
            raise Unsupported
        kids = k.kids
        bare = Node('K')
        if kids == (bare,) and not i:
            r += 1
            continue
        if kids == (bare, Node('N')) and not i:
            # Continuity at omega and absorption of the finite initial segment r.
            at_limit = True
            continue
        if kids == (bare, bare) and not i and not s and j+1 == len(u.kids):
            # At empty input M replaces the final K by N, giving the sibling limit.
            return o.BOUND
        active = [t for t, q in enumerate(kids) if uses(q)]
        if active and not (active == [len(kids)-1] and kids[-1] == bare and j+1 == len(u.kids)):
            raise Unsupported
        kappa = o.ZERO
        for q in kids:
            kappa = o.add(kappa, o.power(items(q, (s,) + env)))
        i = o.add(i, o.power(kappa))
    if at_limit:
        b = o.lambda_index(s)
        return o.lambda_at(o.add(b, o.power(c)) if c else b)
    return apply(r, i, c, s)


def value(s):
    roots = term_of(s)
    if roots is None:
        raise Unsupported
    v = o.ZERO
    for n in roots:
        v = o.add(v, o.power(items(n, ())))
    return v
