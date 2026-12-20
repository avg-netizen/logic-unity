import LogicUnity.CrossRepo.JointPinsClosureInsertMiddle

/-!
# Transporting a fixed point through a positive copy

An exact fixed image below the input roof is preserved by any
supported copy, including when the point falls outside the listed
coordinates. This retains the base and the original finite pin together.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem ExactImage.map (Z : ExactImage n x y q q) (e : E n x y)
    (l : q < y n) (H : PosCopy a b F f) (M : On F n x y) (Q : q ∈ F) :
    ExactImage n (f ∘ x) (f ∘ y) (f q) (f q) := by
  classical
  obtain ⟨i,⟨k,h⟩,T⟩ := (@wellFounded_lt ℕ _ _).has_min {i | i ≤ n ∧ q ≤ y i}
    ⟨n,le_rfl,l.le⟩
  have W := H.keep _ _ _ e M
  rcases h.eq_or_lt with v|v
  · have j := k.lt_of_ne fun r => l.ne (v.trans (congrArg _ r))
    obtain ⟨g,V,P⟩ := Z {q} (by simpa using l)
    have e' := (V.pin i k (by simp [v])).symm.trans ((congrArg g v.symm).trans P)
    have X := fixed_test_of_pin W j (congrArg f (e'.trans v))
    simpa only [Function.comp_apply,←v] using X.exact W
  have hi : q < x i := by
    rcases k.eq_or_lt with rfl|k
    · obtain ⟨g,V,P⟩ := Z {q} (by simpa using l)
      exact P.symm.trans_lt (V.bound _ (Finset.mem_singleton_self _))
    obtain ⟨g,V,P⟩ := Z {q,y i} (by
      intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      exacts [l,e.shape.right _ _ k le_rfl])
    exact P.symm.trans_lt ((V.mono _ (by simp) _ (by simp) v).trans_eq
      (V.pin _ k.le (by simp)))
  rcases Nat.eq_zero_or_pos i with rfl|s
  · intro G low
    obtain ⟨g,V⟩ := W.respond (insert (f q) G) (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      exacts [H.mono _ Q _ (M _ le_rfl).2 l,low _ m])
    have I := Finset.subset_insert (f q) G
    have U : PosCopy (f (x n)) (f (x 0)) (insert (f q) G) g :=
      ⟨V.mono,V.fix,V.bound,V.keep⟩
    have R := U.restrict I
    exact ⟨g,⟨R.mono,R.fix,fun _ h m => V.pin _ h (I m),R.bound,R.keep⟩,
      V.fix _ (Finset.mem_insert_self _ _) (H.mono _ Q _ (M _ k).1 hi)⟩
  exact Z.carry e s k (fun _ u => lt_of_not_ge fun g => T _ ⟨u.le.trans k,g⟩ u)
    hi H M Q

theorem OpenSlide.active_rigid (D : OpenSlide (o) q p a)
    (e : E n x y) (j : i < n) (U : ActivePin (o) q (y i)) (k : x i = y i)
    {s : ℕ} (h : s < n) (V : ActivePin (o) q (x s) ∨ ActivePin (o) q (y s)) :
    x s = y s :=
  D.after_fixed hreg e j U.1 k h.le (V.elim And.left
    (fun v => (D.floor hreg).pass hreg e h v.1))

theorem OpenSlide.active_identity (D : OpenSlide (o) q p a)
    (e : E n x y) (j : i < n) (U : ActivePin (o) q (y i)) (k : x i = y i)
    (V : ActivePin (o) q (x n) ∨ ActivePin (o) q (y n)) :
    ∀ s ≤ n, x s = y s := by
  have W : FiniteLayer q (y n) := V.elim
    (fun v => (D.after_fixed hreg e j U.1 k le_rfl v.1) ▸ v.1) And.left
  rcases D.layer_cases hreg e W with L|Z|⟨s,T⟩
  · exact ((L _ j).not_ge U.1.le).elim
  · exact Z
  exact (T.moves.ne (D.after_fixed hreg e j U.1 k T.index.le T.source)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ExactImage.map
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.active_identity
