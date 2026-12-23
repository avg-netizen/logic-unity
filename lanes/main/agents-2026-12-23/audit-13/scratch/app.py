p='EXPOSITION.md'
s=open(p).read()
ex=open('/tmp/claude-1002/s/862958720427/scratchpad/ex.txt').read().strip()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
# B.8
r("\nFor the joint class no least number of rows is proved.\n","""
For the joint class no least number of rows is proved.

*A lower bound.* Call a tape *flat* if it begins with `S (0,1,2,3,4,5)/3 (3,4,5,6)` and every further row, as row number j, has the form (3,4,j,j+1) or (0,1,2,s,j,j+1)/3 with s ≥ 5 [`FlatTape`]. For every rank ε_f, f < ε₀, of the recursive class one of its shortest tapes is flat; let L be its number of rows [`class_flat`].

- Let P be a valid tape of this rank, stable without its last row, from which calls under the rules 2, 3 and 5 lead to a flat tape of the recursive class. If L ≥ 14, then P has at least (L+16)/3 rows [`calls_third`].
- If one call is enough and the rank is ε_(2m−1), m > 0, then P has at least 2m+5 rows, and a tape of the joint class has exactly so many; the class needs 4m+4 [`one_exact`].

Nothing is proved about tapes that lead to no flat tape. So this is no lower bound for all valid tapes, nor for the joint class.
""")
# D
k=s.index("**The class `OrdA`** is defined like")
j=s.index("\n\n",k)+2
s=s[:j]+"""**Names, an example.** The first tape has the first 7 rows of the tape of C; the two others have 18 rows and differ in the last row only [`epsT_in`, `epsT_outside`, `innT_out`]. The first name says: the first 7 rows of T_0. The rank of the last tape is known, though it is in none of these classes [`innT_outside`].

"""+ex.split("\n\n",1)[1] .replace("","") +"""

**Calls that leave a class.** The classes are closed when one goes from a call under rule 2, 3 or 5 back to the tape, but not from a tape to its calls. With N = 2^(n+1):

- For the 8 rows of C see section 4. No number is given from which on the calls lie above ε_(ε₀) [`seed_out`].
- There is a tape of rank ε_(C+ω), a rank of the recursive class, whose call n has the rank ε_(C+N). This is a rank of `OrdW` and not of `OrdP` [`core_om`].
- There is a tape of rank `S_0(C, C, w)`, an attained description, whose call n has the rank `S_0(C, C, N)`. This is not a rank of `OrdW` [`point_om`].

**Small tapes, and tapes outside.** Four valid tapes with four rows are known to be outside `OrdA` [`four_out`]: `(0,1,2)(0,1,2,3)`, then one of (1,3,4), (0,1,3,4), (2,3,4), (1,2,3,4), then (0,1,2,3,4,5)/3. No tape that begins with one of them is in `OrdA` [`four_stay`].
More generally there is a test on a valid tape H; if H passes, then no longer tape that begins with H is in `OrdA` [`holds_out`]. Not every tape outside passes: three with five rows, for example `(0,1,2)(0,1,2,3)(0,2,3,4)(0,1,2,3,4,5)/3(0,1,3,5,6)/2`, are outside `OrdA`, and with one more row they give tapes of `OrdZ` [`three_spec`, `three_fail`].

| rows | valid tapes [`valid_counts`] | in `OrdC` | not in `OrdC` | not known |
|---|---|---|---|---|
| 2 | 1 | 1 | 0 | 0 |
| 3 | 7 | 7 | 0 | 0 |
| 4 | 112 | 100 | 4 | 8 |
| 5 | 4032 | 2996 | 417 | 619 |
| 6 | 318528 | 198732 | 50490 | 69306 |

The numbers of valid tapes are proved, and so are the lines for two and three rows [`three_in`]. The other entries are *[computation]*: programs that are only partly proved applied proved tests to all tapes. "Not known" means that a search did not finish within its limits.

"""+s[j:]
# E
r("**Least length along a chain.** For every v","**Least length along a chain.** (For the chain of the ε-jump and all ranks below H see appendix F.) For every v")
# F
r("More precisely, for every rank below ε_(ω^ω) a program finds from the normal term the least number of rows of a tape of this rank reached from the chain, and such a tape with this number of rows [`rows_least`, `rows_met`].",
  "For every rank below ε_(ω^ω) a program finds the least number of rows from the normal term [`rows_least`, `rows_met`]; for all ranks below H it is the function N of section 5, computed from the name [`rowsC_least`, `rowsC_term`].")
r("**The sequences.** Let x⟨i⟩ be","""**The function N.** Here u and v are names, and N(u) is the least number of rows of a tape of rank u reached from the chain.

- N(u+v) + 2 = N(u) + N(v) if no part of u is smaller than the first part of v [`rowsC_add`]; in general N(u+v) + 2 ≤ N(u) + N(v) [`rowsC_add_le`]. If u ≠ 0 has the first part p, then N(u·ω) = N(p) + 1 [`rowsC_mulW`].
- For every k ≥ 2 there is a name with N(u) = k [`names_least`]. The largest name with N(u) ≤ k is the rank of the first k rows of any T_n that has so many rows [`rowsC_top`].
- For a limit u there are numbers z < m with N(u[n]) = z − 1 + 2^(n+1)·(m−z) for all n [`rowsC_fs`]. They are not determined by N(u): ω² and ω^ω both need 5 rows, and their sequences differ in N [`not_by_norm`].
- If v < u and N(v) ≤ 2^(n+1)+1, then h_v(n) < h_u(n), and for n ≥ 1 also g_v(n) < g_u(n) [`lt_norm`]; no larger bound on N(v) is enough for all u and v [`hardy_sharp`, `fast_sharp`]. This gives the start log₂ N(v), rounded down, of section 5. It is not always the least one: for N(v) = 4 or 5 already n = 1 is enough.

**The sequences at epsilon numbers.** Let N = 2^(n+1), a number here.

- ε_(x+1)[n] is a tower of N+1 letters ω with ε_x·2 on top, for x < ω^ω [`fs_eps_low_succ`].
- Above C put i_0 = C and i_(k+1) = i_k + ε_(i_k). For x < ε_(i_k), x > 0, one has ε_(i_k+x)[n] = ε_(i_k+x[n]) if x is a limit, and for x+1 in place of x, also for x = 0, the tower of N+1 letters ω with ε_(i_k+x)·2 on top [`fs_eps_up`, `fs_eps_up_succ`]. This covers every index above C and below the next fixed point of a ↦ ε_a [`walk_cover`]. The same holds above certain larger fixed points, but not above all of them [`fix_between`].
- The calls of *canonical tapes* can be other ones, since these tapes need not be reached from the chain. At ε_(ω^ω) the canonical tape gives ε_(ω^N) [`idx_new`], the sequence of the name ε_(ω^(N−1)). For the canonical tapes of the joint class a program computes from the term of the rank a term for the rank of call n [`seqZ_call`]. It gives no answer exactly for 0, for successors, and for the terms that end in C in a certain sense, such as C and C·ω^C [`seqZ_none`].

**The sequences below ε₀.** Let x⟨i⟩ be""")
r("In the last line the index 3+e+1 is e+1 if e ≥ ω","In the last line the index 3+e+1 is e+1 if e ≥ ω")
i=s.index("**Runs.** Let a tape of rank x be reached")
s=s[:i]+"""**Small runs.** For the start 0 and one tape of each rank, built from the stem by sums and ω-pointers, one gets [`small_ranks`, `steps_small`, `run_tapWW`, `run_tapW2`]:

| rank | 1 | 2 | ω | ω+1 | ω·2 | ω² |
|---|---|---|---|---|---|---|
| end of the counter if only rule 3 raises it | 1 | 2 | 2 | 5 | 10 | 10 |
| number of steps if every step raises it | 1 | 2 | 3 | 6 | 20 | 135 |

"""+s[i:]
s=s.rstrip("\n")+"""

The index at rank ω^e is thus e+1 for finite e ≥ 2 and e for ω ≤ e < ε₀. The one more for finite e comes from the 2^(k+1) copies that rule 4 makes under call k, where the definition of g has k+1; it is there already if only rule 3 counts. For e = 1 only h_ω(k) = k + 2^(k+1) ≤ r is proved from below, and g_2(k) is larger than this for k ≥ 1.

**The longest run.** Take the tapes reached from the chain with at most L rows and a rank below a given bound. Let M be the largest of their ranks.

- Below ε₀, L ≥ 3, M is the tower of L−3 letters ω, which is 1 for L = 3 [`top_eps0`]. Below ε_(ω^ω), L ≥ 8, M = ε_(ω^(L−8)) [`top_low`].
- If only rule 3 counts, the largest end of a counter that starts at k is h_M(k), for L ≤ 2^(k+1)+2 [`longest_norm`].
- If every step counts and M ≥ ω, the largest end r satisfies h_M(k) ≤ r and r + 4 ≤ g_M(m²+3m+4), m the larger of k and L [`longest_all`]. Below ε₀, L ≥ 5, let t be the tower of L−4 letters ω; then g_t(k) ≤ r and 2^(r+4) ≤ g_t(2^(m²+3m+4)) [`longest_tower`].
"""
open(p,'w').write(s)
