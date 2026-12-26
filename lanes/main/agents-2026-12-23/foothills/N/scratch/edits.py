"""Test of the reduction in NOTE.md: unit-moving machines -> edits p a z -> p b y (y an end part of p a z, b < a).
Rules see p, b, y only (never a or z), each by a regular expression.  Letters are linearly ordered."""
import re, sys, random
from collections import deque
CUT = False      # True: the first letter of y may be lowered (two-letter version)
class Sys:
    def __init__(s, prog, k):
        # prog[n] = (i, j, nxt, zero): if counter i > 0 move a unit to j and go to nxt, else go to zero; None = stop
        s.prog, s.k = prog, k
        s.mic = [(n, f) for n in range(len(prog)) for f in 'tdefg']
        N = len(s.mic); s.N = N
        s.X = {m: chr(0x100+q) for q, m in enumerate(s.mic)}
        s.Y = {m: chr(0x200+q) for q, m in enumerate(s.mic)}
        s.xi = {v: m for m, v in s.X.items()}; s.yi = {v: m for m, v in s.Y.items()}
        s.bar = [chr(0x400+i) for i in range(k+2)]     # bar[0] after X, bar[i] after block i, bar[k+1] at the end
        s.ordr = ''.join(s.X.values())+''.join(s.Y.values())+'cmUT'+''.join(s.bar)
        s.rk = {c: i for i, c in enumerate(s.ordr)}
    SEG = '(?:UcT|UUcT)*'
    def parse(s, w):
        """X-letters, blocks, Y-letters or None"""
        r = '([\u0100-\u01ff]+)'+s.bar[0]+''.join('([cmUT]*)'+s.bar[i] for i in range(1, s.k+1))+'([\u0200-\u02ff]+)'+s.bar[-1]
        m = re.fullmatch(r, w)
        return m and (m[1], list(m.groups()[1:-1]), m[m.lastindex])
    def shape(s, B, mic):
        """blocks allowed in micro state mic"""
        n, f = mic; i, j = s.prog[n][:2] if s.prog[n] else (0, 0)
        for l, b in enumerate(B, 1):
            r = s.SEG
            if l == i and f in 'de': r += '(?:UmT)?'
            if l == j and f == 'f': r += '(?:U|UU|UUc)?'
            if l == j and f == 'g': r += '(?:UUc)?'
            if not re.fullmatch(r, b): return False
        return True
    def target(s, B, mic):
        n, f = mic
        if s.prog[n] is None: return None
        i, j, nx, ze = s.prog[n]
        if f == 't': return (n, 'd') if 'UU' in B[i-1] else (ze, 't')
        if f == 'd': return (n, 'e') if 'm' in B[i-1] else None
        if f == 'e': return (n, 'f') if 'm' not in B[i-1] else None
        if f == 'f': return (n, 'g') if B[j-1].endswith('UUc') else None
        if f == 'g': return (nx, 't') if re.fullmatch(s.SEG, B[j-1]) else None
    def al(s, p, b, y):
        P = s.parse(p+b+y)
        if not P: return False
        X, B, Y = P
        if b in s.xi:
            return p != '' and p[-1] != b and y[0] == s.bar[0] and s.yi[Y[-1]] == s.xi[b] and s.shape(B, s.yi[Y[-1]])
        mic = s.xi[X[-1]]
        if b in s.yi:
            return p[-1] in s.yi and p[-1] != b and y == s.bar[-1] and s.shape(B, mic) and s.target(B, mic) == s.yi[b]
        if s.yi[Y[-1]] != mic or s.prog[mic[0]] is None or not s.shape(B, mic): return False
        n, f = mic; i, j = s.prog[n][:2]
        blk = re.split('['+''.join(s.bar)+']', p)
        l, q = len(blk)-1, blk[-1]
        S = s.SEG
        if b == 'm': return f == 'd' and l == i and bool(re.fullmatch(S+'U', q)) and y[:2] == 'T'+s.bar[i]
        if b == 'c' and y[0] == 'T': return f == 'e' and l == i and bool(re.fullmatch(S+'U', q)) and y[:2] == 'T'+s.bar[i]
        if l != j or y[0] != s.bar[j]: return False
        if f == 'f': return bool(re.fullmatch(S+{'U': 'U?', 'c': 'UU'}.get(b, '[^U]'), q)) if b in 'Uc' else False
        if f == 'g': return b == 'T' and bool(re.fullmatch(S+'UUc', q))
        return False
    def steps(s, C):
        out = set()
        ends = [t for t in range(len(C)) if C[t] == 'T' or C[t] in s.bar]   # al refuses every other y
        for h in range(len(C)):
            for b in s.ordr:
                if s.rk[b] >= s.rk[C[h]]: break
                if (b in s.xi) != (C[h] in s.xi or C[h] == s.bar[0]) and b in s.xi: continue   # shape
                for t in ends:
                    for c in ([C[t]] if not CUT else [c for c in ['T']+s.bar if s.rk[c] <= s.rk[C[t]]]):
                        if s.al(C[:h], b, c+C[t+1:]): out.add((h, b, t, c))
        return out
    def val(s, C):
        X, B, Y = s.parse(C)
        return s.xi[X[-1]], s.yi[Y[-1]], tuple(b.count('UU') for b in B)
    def start(s, n, cs):
        return s.X[(n, 't')]+s.bar[0]+''.join('UUcT'*c+s.bar[i+1] for i, c in enumerate(cs))+s.Y[(n, 't')]+s.bar[-1]
TIDY = True
def explore(S, n, cs, cap):
    """all words reachable; checks each step against the machine; returns (number, cyc/end/cap)"""
    C0 = S.start(n, cs); seen = {C0: None}; dq = deque([C0]); stat = {'exact': 0, 'loss': 0, 'idle': 0}; bad = 0; tidy = 0
    while dq and len(seen) < cap:
        C = dq.popleft(); x, yy, v = S.val(C)
        for h, b, t, c in S.steps(C):
            D = C[:h]+b+c+C[t+1:]; x2, y2, v2 = S.val(D)
            # what the machine allows: control changes along target, units fall by one in d/e, rise by one in f/g
            tot, tot2 = sum(v), sum(v2)
            if (x2, y2, v2) == (x, yy, v): kind = 'idle' if h < len(C) and (len(D) < len(C) or b in 'cUTm' or D < C) else 'bad'
            elif b in S.xi: kind = 'exact' if x2 == yy and v2 == v else 'bad'
            elif b in S.yi: kind = 'exact' if v2 == v and y2 == S.target(S.parse(C)[1], x) else 'bad'
            elif all(a <= c for a, c in zip(v2, v)): kind = 'exact' if tot2 == tot-1 and b == 'm' else 'loss'
            else: kind = 'exact' if b == 'U' and tot2 == tot+1 and x[1] == 'f' and v2[S.prog[x[0]][1]-1] == v[S.prog[x[0]][1]-1]+1 else 'bad'
            stat[kind] = stat.get(kind, 0)+1
            if kind == 'bad' and bad < 3: bad += 1; print('BAD', S.val(C), S.val(D), repr(b), h, t)
            # Tidy: y = C[t:], a later edit inside y with an end part of C that properly contains y
            y = c+C[t+1:]
            for e in range(len(y) if TIDY else 0):
                for b2 in S.ordr:
                    if S.rk[b2] >= S.rk[y[e]]: break
                    for t2 in range(t+1):
                        for c2 in ([C[t2]] if not CUT else [c for c in S.ordr if S.rk[c] <= S.rk[C[t2]]]):
                            if (t2 < t or S.rk[c2] > S.rk[c]) and S.al(C[:h]+b+y[:e], b2, c2+C[t2+1:]): tidy += 1
            if D not in seen: seen[D] = C; dq.append(D)
    return len(seen), 'all' if not dq else 'cap', stat, 'tidy violations', tidy
if __name__ == '__main__':
    P1 = [(1, 2, 0, 1), None]                       # move all of 1 to 2, stop: ends
    P2 = [(1, 2, 0, 1), (2, 1, 1, 0)]               # to and fro: runs for ever (also with no unit at all)
    P3 = [(1, 2, 1, 2), (2, 3, 0, 2), None]
    from functools import lru_cache
    cap = int(sys.argv[1]); mode = sys.argv[2]; CUT = 'cut' in sys.argv
    Sys.al = lru_cache(maxsize=2000000)(Sys.al)
    if mode == 'all':
        TIDY = 'tidy' in sys.argv
        for name, P, k, st in [('ends', P1, 2, (1, 0)), ('ends', P1, 2, (2, 0)), ('ends', P3, 3, (1, 1, 0)), ('loops', P2, 2, (1, 0))]:
            S = Sys(P, k); print(name, st, *explore(S, 0, st, cap)); sys.stdout.flush()
    else:                                            # random words, also senseless ones, long random runs
        random.seed(5); res = {}
        for name, P in [('ends', P1), ('loops', P2)]:
            S = Sys(P, 2); L = []
            for _ in range(cap):
                g = lambda A: ''.join(random.choice(A) for _ in range(random.randint(1, 3)))
                seg = lambda: ''.join(random.choice(['UcT', 'UUcT', 'UUcT', 'UmT', 'UUc', 'U', 'c', 'T']) for _ in range(random.randint(0, 3)))
                C = g(list(S.X.values()))+S.bar[0]+seg()+S.bar[1]+seg()+S.bar[2]+g(list(S.Y.values()))+S.bar[3]
                if random.random() < .5: q = random.choice(S.mic); C = S.X[q]+C[:C.index(S.bar[3])]+S.Y[q]+S.bar[3]; C = C.replace(S.bar[0], S.X[q]+S.bar[0])
                n = 0
                while n < 300:
                    st = S.steps(C)
                    if not st: break
                    h, b, t, c = random.choice(sorted(st)); C = C[:h]+b+c+C[t+1:]; n += 1
                L.append(n)
            print(name, 'random runs', len(L), 'stopped by itself', sum(n < 300 for n in L), 'longest of these', max([n for n in L if n < 300]))
