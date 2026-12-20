import LogicUnity.CrossRepo.JointPinsClosureNestedChild

/-!
# A moved proper coordinate forces a smaller relative interval

Choose the least relative level crossed by some movement.
The beginning of its final interval is a limit of lower relative
levels, all of which admit restoration. The original pair
witnessing failure at that level is strictly inside the child.
-/
namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {r : Ω}

def Mixed (q t c : Ω) := Region q t c ∧ ¬FixedBetween q t c

theorem Mixed.witness (H : Mixed q t c) :
    ∃ n x y i, E n x y ∧ t < x n ∧ y n < c ∧
      i < n ∧ q < x i ∧ x i < y i ∧ y i ≤ t := by
  have B := H.2
  unfold FixedBetween at B
  push Not at B
  obtain ⟨n,x,y,e,h,k,i,j,g,l,v⟩ := B
  exact ⟨n,x,y,i,e,h,k,j,g,(e.shape.le _ j.le).lt_of_ne v,
    H.1.proper _ _ _ e k _ j g.le l⟩

include hreg in
theorem first_age (R : Age q b a) :
    ∃ d, q < d ∧ d ≤ b ∧ Age q d a ∧
      ∀ z, q < z → z < d → ∃ s, z ≤ s ∧ s < d ∧ PrefixLevel q s := by
  obtain ⟨d,H,M⟩ := (@wellFounded_lt Ω _ _).has_min {z | Age q z a} ⟨b,R⟩
  have U : Age q d a := H
  refine ⟨d,U.lo,le_of_not_gt (M _ R),U,?_⟩
  intro z h j
  obtain ⟨s,k,l,P⟩ := missing_age hreg h (j.le.trans U.le) (fun W => M _ W j)
  exact ⟨s,k,lt_of_not_ge fun r => l.not_ge (P.blocks U r),P⟩

include hreg in
theorem nested_at (T : Region q t c) (K : PrefixLevel q a) (v : a ≤ t)
    (B : ¬FixedBetween q a c)
    (M : ∀ z, q < z → z < a → PrefixLevel q z → FixedBetween q z c) :
    ∃ d, Nested q d a t c ∧ ¬FixedBetween d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  unfold FixedBetween at B
  push Not at B
  obtain ⟨n,x,y,e,l,b,i,j,g,k,u⟩ := B
  have h := (e.shape.le _ j.le).lt_of_ne u
  have Y := T.pin K v e b j g k
  have r := h.trans_le Y
  have U : Age q (x i) a := age_no_level hreg g k (by
    intro z p s J
    exact u (M _ (g.trans_le p) s J _ _ _ e (s.trans l) b i j g p))
  obtain ⟨d,z,w,R,N⟩ := first_age hreg U
  have cm := w.trans_lt r
  have G : ¬PrefixLevel q d := fun P => cm.not_ge (P.blocks R le_rfl)
  have I : ¬Step d := by
    rintro ⟨s,p⟩
    rcases (p.le_of_lt z).eq_or_lt with rfl|f
    · exact G ((PrefixLevel.base _).next p)
    obtain ⟨V,J,L,A⟩ := N _ f p.lt
    exact G ((show PrefixLevel q s from le_antisymm (p.le_of_lt L) J ▸ A).next p)
  have D : LevelNet q d c := by
    intro x p
    obtain ⟨y,f⟩ := exists_covBy_of_noMaxOrder (max x q)
    have F := le_of_not_gt (f.2 (max_lt p z))
    have X := max_lt_iff.mp f.lt
    obtain ⟨s,U,W,A⟩ := N _ X.2 (F.lt_of_ne fun h => I ⟨_,h ▸ f⟩)
    have s' := X.2.trans_le U
    exact ⟨s,X.1.le.trans U,s',W,A,M _ s' (W.trans cm) A⟩
  have H : Nested q d a t c := ⟨T,z,cm,v,D,K,R⟩
  have o' := w.lt_of_ne fun eq =>
    u (eq.symm.trans ((H.fixed_iff hreg e b j).mp eq.symm).symm)
  exact ⟨d,H,fun J => u (J _ _ _ e l b i j o' k)⟩

theorem Mixed.child (H : Mixed q t S) : ∃ d a, Nested q d a t S ∧ Mixed d a S := by
  classical
  let W := {z | q < z ∧ PrefixLevel q z ∧ ¬FixedBetween q z S}
  have top : t ∈ W := ⟨H.1.lt,H.1.level hreg,H.2⟩
  obtain ⟨a,⟨_,L,B⟩,J⟩ := (@wellFounded_lt Ω _ _).has_min W ⟨_,top⟩
  have k := le_of_not_gt (J _ top)
  obtain ⟨d,N,K⟩ := nested_at hreg H.1 L k B (by
    intro r g l v
    exact Classical.byContradiction fun h => J _ ⟨g,v,h⟩ l)
  exact ⟨d,a,N,N.child hreg,K⟩

theorem mixed_in_gap (gap : S < C) : ∃ q t, Mixed q t S := by
  obtain ⟨q,p,t,a,b,r,T,L,Q,nz,g,l,v,w,h,M⟩ := initial_boundary hreg gap
  exact ⟨q,t,T.region hreg L Q nz (w.lt.trans h),
    fun D => l.ne (D _ _ _ M.2 w.lt h 1 (by decide) g (l.trans v).le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Mixed.child
#print axioms LogicUnity.CrossRepo.JointPinsClosure.mixed_in_gap
