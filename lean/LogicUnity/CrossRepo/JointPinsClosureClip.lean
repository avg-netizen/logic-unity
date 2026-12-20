import LogicUnity.CrossRepo.JointPinsClosureAlternate

/-!
# Restoring the open lower interval at a limit of common starts

For copies staying within the common endpoint, the images
below the limiting start can be discarded whenever the
remaining images stay above that cut. In particular the
common endpoint has a lower test with just the lower bound
on the limiting start as a side condition.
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



variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

theorem RegionLimit.floor (L : RegionLimit q d t c) (e : E n x y)
    (k : y n < c) (j : i < n) (l : d ≤ y i) (v : y i ≤ t) : d ≤ x i := by
  by_contra! h
  obtain ⟨_,w,g,_,T⟩ := L.2 _ h
  exact w.not_gt (T.over e k j (g.trans_le l) v)

include hreg in
theorem RegionLimit.clip (L : RegionLimit q d t c) (g : d ≤ t) (k : t < c)
    (H : PosCopy a b F f) (low : ∀ z ∈ F, z ≤ t) (high : ∀ z ∈ F, f z ≤ t)
    (above : ∀ z ∈ F, d ≤ z → d ≤ f z) (v : d ≤ a) :
    PosCopy a d F (resetAt d f) := by
  classical
  let B := insert q (F.filter (· < d))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have h : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun r => r.trans_lt L.1) (fun r => (Finset.mem_filter.mp r).2)
  obtain ⟨r,w,u,_,T⟩ := L.2 _ h
  have K (z) (j : z ∈ F) (l : z < d) : z ≤ r :=
    (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j,l⟩))).trans w.le
  have O := reset_order H.mono K (fun _ j h => u.trans_le (above _ j h))
  refine ⟨O,fun _ _ h => if_pos h,?_,?_⟩
  · intro z j
    by_cases l : z < d
    · exact (show resetAt d f z = z from if_pos l).trans_lt (l.trans_le v)
    exact (show resetAt d f z = f z from if_neg l).trans_lt (H.bound _ j)
  intro n x y e mem
  rcases lt_or_ge (y n) d with Y|Y
  · exact all_low e Y f
  have U := low _ (mem _ le_rfl).2
  have V := high _ (mem _ le_rfl).2
  have W := H.keep _ _ _ e mem
  have R := (L.reach hreg g).2
  have A := above _ (mem _ le_rfl).2 Y
  have Z : resetAt d f (y n) = f (y n) := if_neg Y.not_gt
  by_cases J : ∃ i < n, d ≤ y i
  · obtain ⟨i,j,s⟩ := J
    have high' := L.floor e (U.trans_lt k) j s (low _ (mem _ j.le).2)
    have X := high'.trans_lt (e.shape.left _ _ j le_rfl)
    refine unfold_E.mpr ⟨image_shape e.shape O mem,?_⟩
    intro G small
    have small' : ∀ z ∈ G, z < (f ∘ y) n := fun _ z => (small _ z).trans_eq Z
    obtain ⟨p,P,M⟩ := T.fixed _ _ _ W (V.trans_lt k) _ j
      (u.le.trans (above _ (mem _ j.le).2 s)) (high _ (mem _ j.le).2) G small'
    refine ⟨p,P.mono,?_,?_,?_,P.keep⟩
    · intro z m l
      change z < resetAt d f (x 0) at l
      by_cases z' : x 0 < d
      · rw [show resetAt d f (x 0) = x 0 from if_pos z'] at l
        exact M _ m (l.le.trans (K _ (mem _ (Nat.zero_le _)).1 z'))
      exact P.fix _ m (by simpa [resetAt,z'] using l)
    · intro l h m
      have h' : l < n := h.lt_of_ne (by
        intro j
        subst l
        exact (lt_irrefl _) (small _ m))
      change resetAt d f (y l) ∈ G at m
      change p (resetAt d f (y l)) = resetAt d f (x l)
      rcases lt_or_ge (y l) d with a'|a'
      · have ji : l < i := by
          by_contra! e'
          rcases e'.eq_or_lt with rfl|e'
          exacts [a'.not_ge s,a'.not_ge (s.trans (e.shape.right _ _ e' h).le)]
        rw [L.prior e (U.trans_lt k) j s (low _ (mem _ j.le).2) ji a']
        rw [show resetAt d f (y l) = y l from if_pos a'] at m ⊢
        exact M _ m (K _ (mem _ h).2 a')
      have a'' := L.floor e (U.trans_lt k) h' a' (low _ (mem _ h).2)
      rw [show resetAt d f (y l) = f (y l) from if_neg a'.not_gt] at m ⊢
      rw [show resetAt d f (x l) = f (x l) from if_neg a''.not_gt]
      exact P.pin _ h m
    change ∀ z ∈ G, p z < resetAt d f (x n)
    rw [show resetAt d f (x n) = f (x n) from if_neg X.not_gt]
    exact P.bound
  push Not at J
  rcases lt_or_ge (x n) d with X|X
  · have B' := e.weaken le_rfl X.le Y J (.inr rfl)
    have D := B'.lift (show Reach (Function.update y n d n) (f (y n)) from
      by simpa using R.lower A V)
    refine D.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [resetAt,X]
    · simp [j.ne,resetAt,(e.shape.le _ j.le).trans_lt (J _ j)]
    · simp [Z]
    simp [j.ne,resetAt,J _ j]
  have x' := above _ (mem _ le_rfl).1 X
  rcases Nat.eq_zero_or_pos n with rfl|p
  · refine W.congr ?_ ?_ <;> intro i j <;> interval_cases i
    · simp [resetAt,X.not_gt]
    simp [Z]
  exact carried e (R.lower Y U) p X J x' (W.shape.le _ le_rfl) (R.lower A V)

theorem TowerBoundary.test (U : TowerBoundary q d t S) : RaisedTest d t t := by
  classical
  obtain ⟨A,l,J⟩ := U.base.level hreg
  let B := insert d (insert t A)
  have D : d ∈ B := by simp [B]
  have T : t ∈ B := by simp [B]
  have K : ∀ z ∈ B, z ≤ t := by
    intro z j
    simp only [B,Finset.mem_insert] at j
    rcases j with rfl|rfl|j
    exacts [U.lt.le,le_rfl,l _ j]
  refine ⟨B,K,?_⟩
  intro F h a b f H v
  by_contra! g
  have M := H.restrict h
  have low (z) (j : z ∈ B) : f z ≤ t := (K _ j).eq_or_lt.elim
    (fun u => ((congrArg f u).trans_lt g).le) (fun u => ((M.mono _ j _ T u).trans g).le)
  have high (z) (j : z ∈ B) (u : d ≤ z) : d ≤ f z := u.eq_or_lt.elim
    (fun k => v.trans_eq (congrArg f k)) (fun k => v.trans (M.mono _ D _ j k).le)
  have C' := U.limit.clip hreg U.lt.le U.base.bound M K low high (v.trans (M.bound _ D).le)
  have Y := J B (fun _ z => by simp [B,z]) _ _ _ C'
    (fun _ z k => C'.fix _ z (k.trans_lt U.limit.1))
  exact Y.not_gt ((show resetAt d f t = f t from if_neg U.lt.not_gt).trans_lt g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.clip
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.test
