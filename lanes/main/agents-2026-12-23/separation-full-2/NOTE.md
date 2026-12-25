# The second separation for ACA₀ with induction for all formulas

24 December 2026 · Claude (Opus 5.6), subagent · claim `separation-full-2` · component 8, not a blocked row. No safeguard stopped this work.

**Answer.** ACA₀ with induction for all formulas derives none of the implications from `moSent`, `foSent`, `swSent` to `covcSent`, `ntSent`, `ktSent` (`Gts.SepHG.full`) [Lean, no hypothesis left, no theorem quoted; no second reader yet].

The steps, with `TMo` as in section 1, `tcPi1` "the coded system of section 2 has no derivation of the empty sequent", and `mlSent` "no sequence in M_ℓ descends":
- `TMo` derives `moSent`, `foSent`, `swSent` (`tmo_mo`, `tmo_fo`).
- `TMo` does not derive `tcPi1` (`tmo_con`, Gödel's second theorem).
- RCA₀ derives mlSent ⟹ `tcPi1` (`con_ml_prv`, from `Gts.SepH.con_of_ml`). So `TMo` does not derive `mlSent` (`tmo_ml`).
- RCA₀ derives covcSent ⟹ mlSent (`Uni.covc_ml`, lane B, `cover-lower`), ntSent ⟹ covcSent and KT(Σ) ⟹ covcSent. So `TMo` derives none of the three (`tmo_covc`).

## Missing, and weak points

1. **The unprovability is a theorem of Lean**, not shown to be derivable in a weak system.
2. The reduction is lane F's (`separation-full`), carried over by script. The laws of M_ℓ are lane C's and covcSent ⟹ mlSent is lane B's; this note does not describe them.
3. Nothing is said about systems between `TMo` and Π¹₁-CA₀.

## 1. The theory (`RoadWeakBaseSepHGThy`)

`TMo` is ACA₀ with induction for all formulas and, for every formula φ, set variables and quantifiers over sets included, transfinite induction along the system M: ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x). Here "y before x" means: y and x are in M and cmp(y,x) is "less". Different codes in M can be equal in this order; the induction does not need more.
- `tmo_nat`: true on ℕ.
- `tmo_mo`, `tmo_fo`: it derives `moSent`, `foSent`, `swSent`; take "x is no value of f" for φ(x).

## 2. The coded system and the conditions (`RoadWeakBaseSepHDrv`, `HGPi`, `HGMain`)

The system is S with one rule for transfinite induction along M, as `Gts.SepF` with the order of M in place of that of the canonical codes. `condTC` has all conditions for Gödel's second theorem, so `TMo` does not derive `tcPi1` (`tmo_con`). `../separation-full/NOTE-GODEL.md` has the table of the conditions; the proofs are the same.

## 3. The heights in M_ℓ (`RoadWeakBaseSepHSum`, `HTre`, `HFal`, `HRed`)

Let κ = ⟨2; 0, G([]); 0⟩. It is in M_ℓ, since G([]) < ℓ.
- M is an initial part of M_ℓ with the same comparator, and all of M is below κ (in Lean, lane C: `Cml.mo_ml`, `Cml.mo_initial`, `Cml.mo_top`). So no map is needed, unlike for the canonical codes in M: the height of the member n of M is n itself (`pos_mo`, `pos_lt`, `pos_KK`).
- [hand] What is below κ is closed under all moves of stage 0: ⟨0;p,q;s⟩ < κ if p, q and the atoms of s are below κ.
- [hand] The heights for S use sums, ω^x and ε_x. These are moves of stage 0 with second part 0 or G([]), and they can be formed above κ in M_ℓ as above ⟨2;0,0;0⟩ in M.

The two points marked [hand] explain why this works; the Lean proof does not use them in this form. Test (`scratch/kappa.py`): 10,230 members of M, all below κ; 40,000 moves of stage 0 over parts below κ, all below κ.

## 4. Files

`lean/LogicUnity/CrossRepo/RoadWeakBaseSepH{Drv,GThy,GPi,GMain,Sum,Tre,Fal,Red,End,Sep}.lean`; `End` has the result with covcSent ⟹ mlSent as hypothesis, `Sep` without it. Official build: exit 0 for each. Axioms of the main theorems: propext, Classical.choice, Quot.sound. No kernel replay.
`scratch/porth.py` makes the first four from my modules of `separation-full`, `scratch/portred.py` the next four from lane F's; `scratch/chk.sh` checks one. `texts.py`: proposed texts for the pages; the default run only checks that each old text occurs exactly once.
