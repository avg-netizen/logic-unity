def words(L, J):
    """all words with at most L letters that begin with 0, jumps <= J"""
    lev = [(0,)]; yield (0,)
    for _ in range(L - 1):
        nx = []
        for w in lev:
            for a in range(w[-1] + J + 1):
                p = [x for x in w if x < a]
                if a == 0 or a - p[-1] <= J: nx.append(w + (a,)); yield w + (a,)
        lev = nx
