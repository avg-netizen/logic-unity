import port as P
def gen(W, NS, EXPS):
    exprs = {1: ['S']}; cnfs = {0: [()]}
    for w in range(1, W + 1):
        out = []
        for hw in range(1, w + 1):
            heads = [(None, e) for e in EXPS] if hw == 1 else [(a, e) for a in exprs.get(hw - 1, []) for e in EXPS]
            for h in heads:
                for t in cnfs.get(w - hw, []): out.append((h,) + t)
        cnfs[w] = out
        ex = []
        if w >= 3:
            for wp in range(1, w - 1):
                for wq in range(1, w - wp):
                    for p in exprs.get(wp, []):
                        for q in exprs.get(wq, []):
                            for c in cnfs.get(w - 1 - wp - wq, []):
                                for n in range(NS): ex.append(('M', n, p, q, c))
            exprs[w] = ex
        else: exprs.setdefault(w, [])
    return exprs, cnfs
