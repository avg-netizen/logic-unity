import subprocess
A="lanes/main/agents-2026-12-23/"
C=[
("ROADMAP.md",
"Open: the theorem as one sentence, which would give derivability in RCA₀.",
"**These statements are now sentences of second-order arithmetic, and RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order (`kt_cod_prv`); the canonical codes are a linear order, without hypothesis (`lin_prv`); KT(Σ) implies that no sequence of sources descends (`kt_src_prv`) and that each sequence of recognized tapes has one that is covered by a later one (`kt_cov_prv`)** [Lean; method, KT(Σ) and the sentence for sources: second reader N:audit-method; the three on tapes not audited; N:finite-linear]. The derivations exist by the completeness theorem; none is written down."),
("ROADMAP-DETAILS.md",
"The theorem as a sentence for `rca_prv` is open.",
"For rows, print, the parser, the canonical codes, their order and covering there is one formula each that defines them in every model of RCA₀ (`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not audited, `"+A+"finite-formulas/NOTE.md`]. The theorem as a sentence (`RoadWeakBaseLin*`, `"+A+"finite-linear/NOTE.md`) [Lean]: `ktSent` is KT(Σ), a formula written by hand with 252 symbols before the translation to the pure language; `srcSent`: no sequence of sources descends; `codSent`: the canonical codes are a well-order; `linSent`: they are a linear order; `covSent`: each sequence of recognized tapes has i < j with tape i covered by tape j. What each says in a model of RCA₀ is a theorem (`tru_ktSent` and so on). RCA₀ derives ktSent ⟹ srcSent, ktSent ⟹ codSent, ktSent ⟹ covSent, and linSent (`kt_src_prv`, `kt_cod_prv`, `kt_cov_prv`, `lin_prv`). Checks: `ktSent`, `srcSent`, `codSent` are true in ℕ; RCA₀ refutes `srcSent` with the order reversed, and the statement on descending codes with ≤ in place of <. Method and `srcSent` have a second reader (`"+A+"audit-method/NOTE.md`), the sentences on tapes have none."),
("ROADMAP-DETAILS.md",
"**Not claimed:** a derivation in RCA₀ (the calculus and the axioms of RCA₀ are in Lean since 24 December, `RoadWeakBaseDrv*`, and KT(Σ) ⇒ well-order of the canonical codes is proved in every model of RCA₀, but not yet stated as one sentence of the language; in ω-models every arrow is vacuous)",
"**Not claimed:** a derivation in RCA₀ that is written down (that one exists is proved: `kt_cod_prv`, by the completeness theorem, from the proof in every model of RCA₀; in ω-models every arrow is vacuous)"),
("lanes/main/mixed/EXPOSITION.md",
"- *It is not a derivation in RCA₀.* For that the theorem must be written as one sentence of the language of RCA₀; this is in work.",
"- *No derivation in RCA₀ is written down.* That one exists is proved in Lean: the theorem is one sentence of the language of RCA₀, true in every model, so derivable by the completeness theorem [`kt_cod_prv`; `lin_prv` for the linear order; not audited]."),
]
if __name__=="__main__":
    for f,o,n in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True).stdout
        print(t.count(o),f,"::",o[:70])
