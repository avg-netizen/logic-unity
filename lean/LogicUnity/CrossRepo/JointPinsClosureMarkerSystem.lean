import LogicUnity.CrossRepo.JointPinsClosureNestedGap

/-!
# The first point forced across a cut

Consider a class of positive copies bounded at a specified marker.
Suppose the bound is reached from a cut p and some finite test forces
the marker's image above or at p. If the first forced point w is
strictly above p, then the input w moves to p at the successor of w.
Indeed any finite set below w can be copied entirely below p.
Its top image can then be reset to p by invariance along the reach.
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


variable {G : Finset Ω → (Ω → Ω) → Prop} {w r : Ω}

def Marked (G : Finset Ω → (Ω → Ω) → Prop) (a p w : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < a) ∧
    ∀ B f, G B f → A ⊆ B → p ≤ f w

structure MarkerSystem (G : Finset Ω → (Ω → Ω) → Prop) (a c d p b t : Ω) : Prop where
  left : d < p
  band : p ≤ b
  high : b < a
  reach : Reach p t
  copy : ∀ B f, G B f → PosCopy c d B f
  start : ∀ B f, G B f → d ∈ B → f d = d
  bound : ∀ B f, G B f → b ∈ B → f b ≤ t
  mark : Marked G a p b

theorem MarkerSystem.reaches (D : MarkerSystem G a c d p b t)
    (j : w ≤ b) {B : Finset Ω} {f : Ω → Ω} (H : G B f)
    (W : w ∈ B) (V : b ∈ B) (l : p ≤ f w) : Reach p (f w) := by
  apply D.reach.lower l
  rcases j.eq_or_lt with rfl|j
  · exact D.bound _ _ H V
  exact ((D.copy _ _ H).mono _ W _ V j).le.trans (D.bound _ _ H V)

theorem MarkerSystem.rise (D : MarkerSystem G a c d p b t)
    (l : p < w) (j : w ≤ b) (M : Marked G a p w)
    (K : ∀ z, p ≤ z → z < w → ¬Marked G a p z) (s : w ⋖ r) :
    Motion d r p w := by
  classical
  obtain ⟨A,L,N⟩ := M
  refine ⟨l,unfold_E.mpr ⟨trip_shape D.left l.le s.lt,?_⟩⟩
  intro F U
  have low (z) (m : z ∈ F) := s.le_of_lt (U _ m)
  let T := insert p (F.filter (· < w))
  have h : T.Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  let z := T.max' h
  have k : p ≤ z := T.le_max' _ (Finset.mem_insert_self _ _)
  have q : z < w := (Finset.mem_insert.mp (T.max'_mem h)).elim
    (fun e => e.trans_lt l) (fun e => (Finset.mem_filter.mp e).2)
  have J := K z k q
  unfold Marked at J
  push Not at J
  let P := insert d (insert w (insert z (insert b (F ∪ A))))
  have va := j.trans_lt D.high
  obtain ⟨B,f,H,I,g⟩ := J P (by
    intro u m
    simp only [P,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [D.left.trans (l.trans va),va,q.trans va,D.high,(low _ m).trans_lt va,L _ m])
  have Y : F ⊆ B := fun _ m => I (by simp [P,m])
  have W : w ∈ B := I (by simp [P])
  have V : b ∈ B := I (by simp [P])
  have Z : z ∈ B := I (by simp [P])
  have C' := D.copy _ _ H
  have R := D.reaches j H W V (N _ _ H (fun _ m => I (by simp [P,m])))
  have under (u) (m : u ∈ F) (e : u < w) : f u < p := by
    have t : u ≤ z := T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,e⟩))
    rcases t.eq_or_lt with u'|u'
    · exact (congrArg f u').trans_lt g
    exact (C'.mono _ (Y m) _ Z u').trans g
  have O : OrderOn F (Function.update f w p) := by
    intro u m v n b'
    rw [Function.update_of_ne (b'.trans_le (low _ n)).ne]
    rcases (low _ n).eq_or_lt with rfl|v'
    · rw [Function.update_self]
      exact under _ m b'
    rw [Function.update_of_ne v'.ne]
    exact C'.mono _ (Y m) _ (Y n) b'
  refine ⟨Function.update f w p,O,?_,?_,?_,?_⟩
  · intro u m e
    exact (Function.update_of_ne (e.trans (D.left.trans l)).ne _ _).trans
      (C'.fix _ (Y m) e)
  · intro i e m
    interval_cases i
    · exact (Function.update_of_ne (D.left.trans l).ne _ _).trans (D.start _ _ H (Y m))
    · exact Function.update_self _ _ _
    exact (lt_irrefl r (U _ m)).elim
  · intro u m
    change Function.update f w p u < r
    rcases (low _ m).eq_or_lt with rfl|v
    · rw [Function.update_self]
      exact l.trans s.lt
    rw [Function.update_of_ne v.ne]
    exact (under _ m v).trans (l.trans s.lt)
  intro n x y e S'
  have R' : Reach (Function.update f w p w) (f w) := by
    rwa [Function.update_self]
  apply (top_iff O low S' R').mp
  rw [Function.update_idem,Function.update_eq_self]
  exact (C'.restrict Y).keep _ _ _ e S'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MarkerSystem.rise
