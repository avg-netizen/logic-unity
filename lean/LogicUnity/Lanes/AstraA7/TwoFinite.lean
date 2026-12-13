import LogicUnity.Lanes.AstraA7.TwoAction
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- A finite list closed under the two transitions used by the action. -/
def Covers (L : List Pat) :=
  ∀ X∈L,(Valid X.dropLast → X.dropLast∈L) ∧
    (Raw.case X=.M → ∀ Y,M X=some Y → Y∈L)

theorem cover (a : Acc (Relation.TransGen (StepR rawStep)) P) (v : Valid P) (s : Stable P) :
    ∃ L : List Pat,P∈L ∧ Covers L := by
  induction a with
  | intro P ax ih =>
    have r := (ranked_iff_acc v).mpr (acc_transGen_iff.mp (Acc.intro P ax))
    have left : ∃ L : List Pat,Covers L ∧ (Valid P.dropLast → P.dropLast∈L) := by
      rcases base_or_more v with rfl|⟨U,t,rfl,vu⟩
      · refine ⟨[],by simp [Covers],fun e=>?_⟩
        have : 2≤1 := e.base_len
        omega
      obtain ⟨L,m,h⟩ := ih _ (strict v s vu r) vu (stable_prefix v s (List.prefix_append ..))
      exact ⟨L,h,by simpa using fun _ : Valid U=>m⟩
    have right : ∃ L : List Pat,Covers L ∧ (Raw.case P=.M → ∀ Q,M P=some Q → Q∈L) := by
      by_cases e : Raw.case P=.M
      · cases z : M P with
        | none => exact ⟨[],by simp [Covers],by simp⟩
        | some Q =>
          have q : StepR rawStep Q P := ⟨0,by erw [rawStep,e];exact z⟩
          obtain ⟨L,m,h⟩ := ih Q (.single q) (M_valid v z) (raw_stable v s q)
          exact ⟨L,h,fun _ _ w=>Option.some.inj w ▸ m⟩
      exact ⟨[],by simp [Covers],fun y=>(e y).elim⟩
    obtain ⟨L,l,hl⟩ := left
    obtain ⟨R,j,hj⟩ := right
    refine ⟨P::(L++R),by simp,?_⟩
    intro X hx
    simp only [List.mem_cons,List.mem_append] at hx ⊢
    rcases hx with rfl|m|m
    · exact ⟨fun x=>.inr (.inl (hl x)),fun c Y y=>.inr (.inr (hj c Y y))⟩
    · exact ⟨fun x=>.inr (.inl ((l X m).1 x)),fun c Y y=>.inr (.inl ((l X m).2 c Y y))⟩
    exact ⟨fun x=>.inr (.inr ((j X m).1 x)),fun c Y y=>.inr (.inr ((j X m).2 c Y y))⟩

theorem finite_route (v : Valid P) (s : Stable P) (r : Ranked P) :
    ∃ L : List Pat,∀ X,Route P X → X∈L := by
  obtain ⟨L,m,g⟩ := cover (acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)) v s
  refine ⟨L,fun X x=>?_⟩
  induction x with
  | here => exact m
  | pop _ u ih => simpa using (g _ ih).1 (by simpa using u)
  | call _ _ ca ma ih => exact (g _ ih).2 ca _ ma

#print axioms cover
#print axioms finite_route
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

