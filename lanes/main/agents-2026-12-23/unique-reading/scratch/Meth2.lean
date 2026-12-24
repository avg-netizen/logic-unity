import LogicUnity.CrossRepo.RoadWeakBaseUrdCode
import LogicUnity.CrossRepo.RoadWeakBaseRstStd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Urd
universe u
-- the statements, with all hypotheses
example (𝔐 : Model.{u}) [RCA0 𝔐] (p q k l : 𝔐.N) (hp : Leg p) (hq : Leg q) (h : RR k p = RR l q) : cp k p = cp l q := unique_reading hp hq h
example (𝔐 : Model.{u}) [RCA0 𝔐] (p : 𝔐.N) (h : Leg p) : prs (app stm (RR 0 p)) ≠ 0 ∧ RR 0 (pd (prs (app stm (RR 0 p)))) = RR 0 p := prs_rows h
example (𝔐 : Model.{u}) [RCA0 𝔐] (p : 𝔐.N) (h : Leg p) : prs (prt p) ≠ 0 ∧ prt (pd (prs (prt p))) = prt p := cod_print h
example (𝔐 : Model.{u}) [RCA0 𝔐] (U : 𝔐.N) : Cod U ↔ ∃ p, Leg p ∧ prt p = U := cod_iff
-- in the model ℕ: the theorem that was taken from the library, now without its proof
example {x : standard.N} (h : Leg x) : Cod (prt x) := cod_print h
-- the hypotheses can be met, with two different sources of one tape: raise seed and seed
example (𝔐 : Model.{u}) [RCA0 𝔐] : RR 0 (rai (0 : 𝔐.N)) = RR 0 0 ∧ rai (0 : 𝔐.N) ≠ 0 ∧ Leg (rai (0 : 𝔐.N)) := ⟨by rw [RR_rai, RR_seed, RR_seed], cons_ne _ _, leg_rai.mpr leg_seed⟩
#print axioms unique_reading
#print axioms prs_rows
#print axioms cod_print
#print axioms cod_iff
#print axioms cLt_print
#print axioms no_other
#print axioms leg_can
