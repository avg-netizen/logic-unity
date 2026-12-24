import LogicUnity.CrossRepo.RoadWeakBaseUrdCode
/-! Second reading of `RoadWeakBaseUrd*`: the statements written again, with `Cod`, `srcT`, `prt`, `cLt`, `can` opened. -/
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Urd
universe u
variable (𝔐 : Model.{u}) [RCA0 𝔐]
/-- print, from its clauses -/
example (p : 𝔐.N) : prt p = app stm (RR 0 (rea 0 (tid (cp 0 p)))) := rfl
example (p q k l : 𝔐.N) (hp : Leg p) (hq : Leg q) (h : RR k p = RR l q) : cp k p = cp l q := unique_reading hp hq h
example (p : 𝔐.N) (h : Leg p) : prs (app stm (RR 0 p)) ≠ 0 ∧ Leg (pd (prs (app stm (RR 0 p)))) ∧ RR 0 (pd (prs (app stm (RR 0 p)))) = RR 0 p ∧ cp 0 (pd (prs (app stm (RR 0 p)))) = cp 0 p :=
  ⟨(prs_rows h).1, srcT_leg _, (prs_rows h).2, (parse_value h).2⟩
example (p : 𝔐.N) (h : Leg p) : Leg (rea 0 (tid (cp 0 p))) := leg_can h
example (p : 𝔐.N) (h : Leg p) : prs (prt p) ≠ 0 ∧ prt (pd (prs (prt p))) = prt p := cod_print h
example (U : 𝔐.N) : (prs U ≠ 0 ∧ prt (pd (prs U)) = U) ↔ ∃ p, Leg p ∧ prt p = U := cod_iff
example (p q : 𝔐.N) (h : Leg p) (k : Leg q) : cLt (prt p) (prt q) ↔ cE (cp 0 p) (cp 0 q) = .lt := cLt_print h k
/-- the corollary of the paper from Theorems U and A, by the steps of the paper: tidy(r⟨0⟩) = tidy(p⟨0⟩) gives the same canonical source, so the same print -/
example (p r : 𝔐.N) (h : can r = can p) : prt r = prt p := prt_congr h
#print axioms unique_reading
#print axioms prs_rows
#print axioms parse_value
#print axioms leg_can
#print axioms cod_print
#print axioms cod_iff
#print axioms cLt_print
#print axioms no_other
#print axioms blocks
