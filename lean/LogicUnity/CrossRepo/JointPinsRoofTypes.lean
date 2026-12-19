import LogicUnity.CrossRepo.JointPinsRoofCells

/-!
# A terminal type for joint pins

The two roofs may vary independently in a relative width-one
interval. In particular every full chart carries one terminal
type over all earlier pins, even on the gaps between its points.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


def SameRoofType (F : Finset Ω) (s a b : Ω) :=
  ∀ n x y, 0 < n → (∀ i < n, x i ∈ F ∧ y i ∈ F) → (At n x y a b ↔ At n x y s s)

theorem At.prefixes (u : At n x y a b) (l : ∀ i < n, x i ≤ p ∧ y i ≤ p) :
    Prefix n x p ∧ Prefix n y p := by
  refine ⟨⟨?_,fun i j => (l i j).1⟩,⟨?_,fun i j => (l i j).2⟩⟩
  · intro i j h t
    simpa only [Function.update_of_ne t.ne,Function.update_of_ne (h.trans t).ne]
      using (E.shape u).left i j h t.le
  intro i j h t
  simpa only [Function.update_of_ne t.ne,Function.update_of_ne (h.trans t).ne]
    using (E.shape u).right i j h t.le

theorem Age.type (h : Age q a b) (m : ∀ x ∈ F, x ≤ q)
    (l : a ≤ c) (t : c ≤ d) (g : d ≤ b) :
    SameRoofType F a c d := by
  intro n x y v i
  have f : ∀ j < n, x j ≤ q ∧ y j ≤ q :=
    fun j e => ⟨m _ (i _ e).1,m _ (i _ e).2⟩
  have e (r : Prefix n x q ∧ Prefix n y q) : At n x y c d ↔ At n x y a a :=
    (h.both v r.1 r.2 l t g).trans (h.both v r.1 r.2 le_rfl le_rfl h.le).symm
  exact ⟨fun u => (e (u.prefixes f)).mp u,fun u => (e (u.prefixes f)).mpr u⟩

theorem interval_type (h : Reach a b) (m : ∀ x ∈ F, x < a)
    (l : a ≤ c) (t : c ≤ d) (g : d ≤ b) :
    SameRoofType F a c d := by
  intro n x y v i
  have j : F.Nonempty := ⟨x 0,(i _ v).1⟩
  have k : Age (F.max' j) a b := h.param (m _ (F.max'_mem j))
  exact k.type (fun _ s => Finset.le_max' F _ s) l t g n x y v i

theorem Fixed_tail (v : FixedParam a p) (m : ∀ x ∈ F, x ≤ p)
    (l : a ≤ b) (t : b ≤ c) : SameRoofType F a b c :=
  Age.type (v c (l.trans t)) m l t le_rfl

theorem full_high {X : ℕ → Ω} (h : Full X) : S ≤ X 0 := by
  by_contra! b
  have supply : Supply Ω := fun k => ⟨_,fullDemand_realizable_of_full h k⟩
  obtain ⟨t,_,⟨r,D,l⟩,s,_,_⟩ := limitOfTops_stageOne hreg _ b
  exact (s.trans (leastTop_le_fullLeastTop supply l)).not_gt
    (separates supply (fullDemand_realizable_of_full h (r+1)) (Nat.lt_succ_self r))

theorem ExactOn.tops (h : ExactOn p G f) (k : PosCopy a p G f)
    (s : F ⊆ G) (l : ∀ x ∈ F, x < p) (i : z ∈ G) (j : t ∈ G) (w : a ≤ z)
    (u : SameRoofType F a z t) : SameRoofType F a (f z) (f t) := by
  intro n x y v m
  have o1 : On G n (Function.update x n z) (Function.update y n t) := by
    intro r r1
    rcases r1.eq_or_lt with rfl|r1
    · simpa using And.intro i j
    rw [Function.update_of_ne r1.ne,Function.update_of_ne r1.ne]
    exact ⟨s (m _ r1).1,s (m _ r1).2⟩
  have left : Left p n (Function.update x n z) := by
    have r (b) (c : b < n) : Function.update x n z b < p := by
      rw [Function.update_of_ne c.ne]
      exact l _ (m _ c).1
    exact ⟨(r _ v).le,r⟩
  have e := h.low k o1 left (.inr (by simpa using w))
  have eq (r : ℕ → Ω) (D : Ω) (b : ∀ i < n, r i ∈ F) :
      ∀ i ≤ n, (f ∘ Function.update r n D) i = Function.update r n (f D) i := by
    intro r1 j
    rcases j.eq_or_lt with rfl|d
    · simp
    simp only [Function.comp_apply,Function.update_of_ne d.ne]
    exact k.fix _ (s (b _ d)) (l _ (b _ d))
  have eqx := eq x z (fun _ b => (m _ b).1)
  have eqy := eq y t (fun _ b => (m _ b).2)
  refine Iff.trans ?_ (u n x y v m)
  exact ⟨fun r => e.mpr (E.congr r (fun _ t => (eqx _ t).symm)
    (fun _ t => (eqy _ t).symm)),fun r => (e.mp r).congr eqx eqy⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.At.prefixes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.interval_type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Fixed_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.full_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ExactOn.tops
