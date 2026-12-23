def sub(f,pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a[:80])
        s=s.replace(a,b)
    open(f,'w').write(s)
X='lanes/main/cross-root/'
sub(X+'EXPOSITION.md',[
 ("the program answers \"no\" for the recursive class, `OrdZ`, `OrdK` and `OrdP`, and gives neither a rank nor a comparison.",
  "the program answers \"no\" for every class it asks about, up to `OrdA`, which contains all the others [`four_out`], and gives neither a rank nor a comparison."),
 ("This is an isomorphism of orders [`noteIso`]; for the way back no program is given.",
  "This is an isomorphism of orders [`noteIso`]. A program goes back: from a name it returns the notation of its ordinal, or the answer that the ordinal is at least ε₀ [`noteN_iff`, `noteN_none`, `noteIso_symm`]. For a tape of `OrdK` it returns the notation of the rank in the same way [`noteK_iff`, `noteK_none`]."),
 ("**The sequences.** Let x⟨i⟩ be","""**Rows and coefficients.** Write x in Cantor normal form, with a natural number as coefficient of each term and the exponents written in the same way. Let c be the largest coefficient, those inside the exponents included [`mc`]. Let h be the height: 0 for x = 0, otherwise one more than the height of the leading exponent [`hgt`].
A tape of rank x that is reached from the chain has at least c + 2, at least h + 2 and at least c + h + 1 rows [`coef_rows`]. For every number k > 0 a tape reached from the chain has rank k and k + 2 rows, and for ω, ω^ω, ω^(ω^ω), … there are such tapes with h + 2 = c + h + 1 rows [`coef_sharp`, `hgt_sharp`, `leastN_met`].
More precisely, for every rank below ε_(ω^ω) a program finds from the normal term the least number of rows of a tape of this rank reached from the chain, and such a tape with this number of rows [`rows_least`, `rows_met`].
The restriction to the chain is needed: for every k there is a tape of `OrdK` with k + 3 rows and the rank 2^k [`rows_out`]; for k ≥ 2 it is not reached from the chain [`out_cone`].

**The sequences.** Let x⟨i⟩ be"""),
 ("| x < ε₀, e ≥ ω | g_e(k) ≤ r | 2^(r+4) ≤ g_(e+1)(2^(m²+3m+4)) if m ≥ K | [`run_log`] |",
  "| 0 < x < ε₀ | g_e(k) ≤ r | 2^(r+4) ≤ g_(3+e+1)(2^(m²+3m+4)) | [`run_log_all`] |"),
 ("In the last line K depends on x only; that there is one is proved, but none is computed. For tapes",
  "In the last line the index 3+e+1 is e+1 if e ≥ ω [`run_log_inf`]; whether it can be lowered for finite e is open. The line has no unknown constant, because the coefficients of x are bounded by the rows as above. For tapes"),
])
sub(X+'LOG.md',[
 ("in the cone of a root a proper prefix is no longer than any tape of the cone of at least its rank (`prefix_least`).","in the cone of a root a proper prefix of the root with a rank is no longer than any tape of the cone of at least this rank (`prefix_least`)."),
 ("Runs of tapes of chain cones in which every step counts, 0 < x < ε₀, e = log x, m = max k |P|: F_e(k) ≤ run and 2^(run+4)","Runs of tapes of chain cones in which every step counts, from the counter k, 0 < x < ε₀, e = log x, m = max k |P|, `run` the counter at the end: F_e(k) ≤ run and 2^(run+4)"),
 ("are larger from the largest coefficient of y on (`hardy_lt_coef`, `run_lt_rows`).","are larger from the largest coefficient of y on (`hardy_lt_coef`, `slow_lt_coef`; for tapes of chain cones, from |P| − 2 on, P the tape of rank y: `run_lt_rows`)."),
 ("New questions: `--calls N` (the rule and the first calls),","New questions: `--calls N` (the rule and the first calls; what is said about ranks assumes that the tape has one, and since audit-11 the output says so where no class shows it),"),
])
sub('lanes/main/agents-2026-12-23/coefficients/NOTE.md',[
 ("`prefix_floor`: the same seen from any root above.","`prefix_floor`: for a tape of the same rank as `A`, seen from any root above."),
 ("every `k`, `m = max k |P|`, `run = runK 1 1 P k`, `F = fast`:","every `k`, `m = max k |P|`, `run = runK 1 1 P k` (the counter at the end, not the number of steps), `F = fast`:"),
])
