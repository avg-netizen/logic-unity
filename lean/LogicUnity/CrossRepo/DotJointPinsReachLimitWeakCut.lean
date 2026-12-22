import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWeakCut
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsOpusRestart
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c t : Ω} {n i : ℕ} {x y : ℕ → Ω}

def WeakReach (z a b : Ω) := E 1 (cons z (fun _ => a)) (cons z (fun _ => b))

theorem bottom_cannot_move (e : E n x y) (iN : i ≤ n) (X : x i = o) : y i = o := by
  classical
  have Z : i = 0 := by
    by_contra g
    have h0 := e.shape.left _ _ (Nat.pos_of_ne_zero g) iN
    exact ((botElem_le hreg _).trans_lt (h0.trans_eq X)).false
  subst i
  apply (botElem_le hreg _).antisymm'
  apply le_of_not_gt
  intro h
  let Q : Finset Ω := {o}
  have R := e.restrict (m:=0) (φ:=fun _ => 0) (by omega) rfl (Nat.zero_le _)
  obtain ⟨f,P⟩ := R.respond Q (by simpa [Q] using h)
  have T : f (o) < x 0 := P.bound _ (show (o) ∈ Q from by simp [Q])
  exact (botElem_le hreg _).not_gt (T.trans_eq X)

theorem coordinate_weak_reach (e : E n x y) (iN : i ≤ n) (H : o < x i) :
    WeakReach (o) (x i) (y i) := by
  classical
  have oX := botElem_le hreg (x 0)
  rcases oX.eq_or_lt with X|X
  · have Yi := bottom_cannot_move hreg e (Nat.zero_le _) X.symm
    have ip : 0 < i := Nat.pos_of_ne_zero fun e => H.ne ((congrArg x e).trans X.symm).symm
    let φ : ℕ → ℕ := fun j => if j = 0 then 0 else i
    have I : ∀ r s, r < s → s ≤ 1 → φ r < φ s := by
      intro r s L B
      obtain rfl : r = 0 := by omega
      obtain rfl : s = 1 := by omega
      simpa [φ] using ip
    have R := e.restrict I (by simp [φ]) (by simpa [φ] using iN)
    apply R.congr
    · intro j h
      interval_cases j <;> simp [φ,Function.comp_def,cons,X.symm]
    · intro j h
      interval_cases j <;> simp [φ,Function.comp_def,cons,Yi]
  let φ : ℕ → ℕ := fun j => if j = 0 then 0 else i+1
  have I : ∀ r s, r < s → s ≤ 1 → φ r < φ s := by
    intro r s L B
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 1 := by omega
    simp [φ]
  have R := (e.param X).restrict I (by simp [φ]) (by simp [φ]; omega)
  apply R.congr
  · intro j h
    interval_cases j <;> simp [φ,Function.comp_def,cons]
  · intro j h
    interval_cases j <;> simp [φ,Function.comp_def,cons]

theorem noCross_iff_weak (t : Ω) :
    NoCross t ↔ ∀ a < t, ¬WeakReach (o) a t := by
  refine ⟨fun H a L R => L.not_ge ?_,?_⟩
  · exact le_of_not_gt fun z => (H _ _ _ R 1 (by decide) L).not_ge le_rfl
  intro H n x y e i iN L
  apply lt_of_not_ge
  intro G
  have AX : o < x i := (botElem_le hreg _).lt_of_ne fun E => by
    have Y := bottom_cannot_move hreg e iN E.symm
    exact (L.trans_le G).not_ge (E.symm.trans Y.symm).ge
  have R := coordinate_weak_reach hreg e iN AX
  have T := R.weaken (e:=x i) (c:=t) le_rfl L.le G
    (fun j h => by
      have r : j = 0 := by omega
      simpa only [r,cons] using AX.trans L) (Or.inr rfl)
  apply H _ L
  exact T.congr (by intro j l; interval_cases j <;> simp [cons])
    (by intro j l; interval_cases j <;> simp [cons])

theorem weak_trans (A : WeakReach (o) a b) (B : WeakReach (o) b c) :
    WeakReach (o) a c := E.comp A B

theorem weak_bottom_successor (K : o ⋖ b) : NoCross b := by
  intro n x y e i iN L
  have R := (botElem_le hreg _).antisymm' (K.le_of_lt L)
  exact (bottom_cannot_move hreg e iN R).trans_lt K.lt

structure WeakCutBase (a t : Ω) : Prop where
  cut : NoCross a
  le : a ≤ t
  greatest : ∀ p, NoCross p → p ≤ t → p ≤ a

theorem weak_cut_base (t : Ω) : ∃ a, WeakCutBase a t := by
  let S := {a | ∀ p, NoCross p → p ≤ t → p ≤ a}
  obtain ⟨a,M,Min⟩ := (@wellFounded_lt Ω _ _).has_min S ⟨t,fun _ _ => id⟩
  refine ⟨a,?_,le_of_not_gt (Min t (fun _ _ => id)),M⟩
  intro n x y e i iN L
  have G : ¬∀ p, NoCross p → p ≤ t → p ≤ x i := fun h => Min _ h L
  push Not at G
  obtain ⟨p,Hp,Pt,Z⟩ := G
  exact (Hp _ _ _ e i iN Z).trans_le (M _ Hp Pt)

theorem weak_cut_base_reach (B : WeakCutBase a t) (A : o < a) :
    WeakReach (o) a t := by
  classical
  by_contra N
  obtain ⟨p,⟨G,T,P⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {p | a ≤ p ∧ p ≤ t ∧ ¬WeakReach (o) a p} ⟨t,B.le,le_rfl,N⟩
  have ap : a < p := G.lt_of_ne (fun e => P (e ▸ (E.refl (by
    intro i j h l
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact A) : WeakReach (o) a a)))
  have C := (noCross_iff_weak hreg p).mpr (by
    intro x X R
    rcases lt_or_ge x a with L|L
    · exact (B.cut _ _ _ R 1 (by decide) L).not_ge G
    have W : WeakReach (o) a x := of_not_not fun H => Min x ⟨L,X.le.trans T,H⟩ X
    exact P (weak_trans hreg W R))
  exact ap.not_ge (B.greatest _ C T)

#print axioms coordinate_weak_reach
#print axioms noCross_iff_weak
#print axioms weak_cut_base
#print axioms weak_cut_base_reach
end LogicUnity.CrossRepo.DotJointPinsReachLimitWeakCut
