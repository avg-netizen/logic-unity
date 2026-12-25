import LinkFacts
import LogicUnity.CrossRepo.RoadIblpHeight

/-! Our height of a translated diagram is at most the outside one, the rank of accessibility (`Sound.acc`).  In the project
IBLP-PTO-Lean this rank is called R, and R 030 is the order type of the diagrams before D. -/
namespace LogicUnity.CrossRepo.IblpLink
open RoadIblpRows RoadIblpDiagram RoadIblpFacts RoadIblpHeight IBLP.WF030
open LogicUnity.TrackA.Raw RawCallOrder RoadIblpRuleE

theorem rank_T {X : IBLP.Diagram} (a : Acc IBLP.WF030.Child X) :
    Sound X → ∀ h : Acc RoadIblpFacts.Child (TX X), h.rank ≤ a.rank := by
  induction a with
  | intro X a ih =>
    intro S h
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨Y, ne, n, e⟩ => ?_
    have e' : Y = TX (IBLP.op X n) := e.trans (op_T S n)
    subst e'
    have c : IBLP.WF030.Child (IBLP.op X n) X := ⟨fun q => ne (by rw [q]; rfl), n, rfl⟩
    exact Order.succ_le_of_lt ((ih _ c (S.next n) _).trans_lt (Acc.rank_lt_of_rel (Acc.intro X a) c))

/-- the outside height of `op D 2` -/
noncomputable def R2 : Ordinal.{0} := (sound030.next 2).acc.rank

theorem height_two : height facts_D (.next .here 2) ≤ R2 := by
  have e : op RoadIblpD.D 2 = TX (IBLP.op IBLP.D 2) := by rw [← D_T, op_T sound030]
  have key : ∀ {Y} (_ : Y = TX (IBLP.op IBLP.D 2)) (h : Acc RoadIblpFacts.Child Y), h.rank ≤ R2 := by
    rintro _ rfl h; exact rank_T _ (sound030.next 2) h
  exact key e _

theorem R2_lt : R2 < sound030.acc.rank := Acc.rank_lt_of_rel sound030.acc ⟨by decide, 2, rfl⟩

/-- **D and every tape reached from it by calls have ranks below the outside height of `op D 2`.** -/
theorem below_D_rank_lt_R2 {P : Pat} (h : Relation.ReflTransGen (StepR rawStep) P rawD) {α : Ordinal.{0}}
    (r : HasRankRaw P α) : α < R2 := (below_D_rank_lt facts_D h r).trans_le height_two

theorem D_calls_le_R2 (h : Acc (StepR rawStep) rawD) : calls h ≤ R2 + 1 :=
  (rawD_calls_le facts_D h).trans (add_le_add_left height_two 1)

end LogicUnity.CrossRepo.IblpLink
open LogicUnity.CrossRepo.IblpLink
#check @below_D_rank_lt_R2
#print axioms below_D_rank_lt_R2
#print axioms D_calls_le_R2
#print axioms R2_lt
