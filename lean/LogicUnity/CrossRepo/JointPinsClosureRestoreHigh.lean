import LogicUnity.CrossRepo.JointPinsClosurePrepare

/-!
# Restoring all low positions under a high terminal source

Select the last proper pin whose image changed. The copied row
can be tested while fixing the original value of that pin and
all earlier ones. This restores them in a single operation.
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


variable {F : Finset Ω} {f : Ω → Ω}

def restoreThrough (a : Ω) (f : Ω → Ω) (z : Ω) := if z ≤ a then z else f z

omit [WellFoundedLT Ω] in
theorem restore_order (M : OrderOn F f) (P : a ∈ F) (l : a ≤ f a) :
    OrderOn F (restoreThrough a f) := by
  intro x i y j h
  by_cases k : y ≤ a
  · simp [restoreThrough,h.le.trans k,k,h]
  have z := lt_of_not_ge k
  rw [show restoreThrough a f y = f y from if_neg k]
  by_cases g : x ≤ a
  · rw [show restoreThrough a f x = x from if_pos g]
    exact (g.trans l).trans_lt (M _ P _ j z)
  rw [show restoreThrough a f x = f x from if_neg g]
  exact M _ i _ j h

omit [WellFoundedLT Ω] in
theorem image_shape (H : Shape n x y) (M : OrderOn F f) (m : On F n x y) :
    Shape n (f ∘ x) (f ∘ y) := by
  refine ⟨fun _ _ j k => M _ (m _ (j.le.trans k)).1 _ (m _ k).1
    (H.left _ _ j k),fun _ _ j k => M _ (m _ (j.le.trans k)).2 _ (m _ k).2
    (H.right _ _ j k),?_⟩
  intro i j
  rcases (H.le _ j).eq_or_lt with h|h
  · exact (congrArg f h).le
  exact (M _ (m i j).1 _ (m i j).2 h).le

def AlignedSteps (q a t c : Ω) :=
  ∀ b, q < b → Step b → b ≤ a → Aligned b t c

theorem restore_high (A : AlignedSteps q a t c)
    (e : E n x y) (m : On F n x y)
    (W : E n (f ∘ x) (f ∘ y)) (u : f (y n) < c) (h : a < x n)
    (M : OrderOn F (restoreThrough a f))
    (V : ∀ z ∈ F, z ≤ a → PastStep q a z (f z) ∧ f z ≤ t)
    (D : ∀ i < n, x i ≤ a → x i = y i) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have k := h.trans_le (e.shape.le _ le_rfl)
  have le (z) (b : z ∈ F) : restoreThrough a f z ≤ f z := by
    by_cases r : z ≤ a
    · simpa [restoreThrough,r] using (V z b r).1.le
    simp [restoreThrough,r]
  let I := (Finset.range n).filter fun i => x i ≤ a ∧ x i ≠ f (x i)
  have mem (i) : i ∈ I ↔ i < n ∧ x i ≤ a ∧ x i ≠ f (x i) := by simp [I]
  have unchanged (i) (j : i ≤ n) (b : i ∉ I) :
      restoreThrough a f (x i) = f (x i) ∧ restoreThrough a f (y i) = f (y i) := by
    rcases j.eq_or_lt with rfl|j
    · simp [restoreThrough,h.not_ge,k.not_ge]
    by_cases l : x i ≤ a
    · have z : x i = f (x i) := Classical.byContradiction fun d => b ((mem _).mpr ⟨j,l,d⟩)
      have g := D _ j l
      rw [←g]
      exact ⟨(show restoreThrough a f (x i) = x i from if_pos l).trans z,
        (show restoreThrough a f (x i) = x i from if_pos l).trans z⟩
    exact ⟨if_neg l,if_neg (fun d => l ((e.shape.le _ j.le).trans d))⟩
  by_cases B : I.Nonempty
  · let i := I.max' B
    obtain ⟨j,l,v⟩ := (mem i).mp (I.max'_mem B)
    obtain ⟨J,L⟩ := V _ (m _ j.le).1 l
    obtain ⟨b,r,g,z,w,d⟩ := J.resolve_left v
    rw [D _ j l] at d L
    refine unfold_E.mpr ⟨image_shape e.shape M m,?_⟩
    intro G low
    have y' : (restoreThrough a f ∘ y) n = f (y n) := if_neg k.not_ge
    rw [y'] at low
    obtain ⟨g,H,K⟩ := A b r g w _ _ _ W u _ j d L G low
    refine ⟨g,H.mono,fun _ m' r => H.fix _ m' (r.trans_le (le _ (m _ (Nat.zero_le _)).1)),
      ?_,?_,H.keep⟩
    · intro s t k'
      by_cases J : s ∈ I
      · obtain ⟨v,l,_⟩ := (mem _).mp J
        have e' := D _ v l
        have b' : x s ≤ b := by
          rcases (I.le_max' _ J).eq_or_lt with g|g
          · exact (congrArg x g).le.trans z
          exact (e.shape.left _ _ g j.le).le.trans z
        change restoreThrough a f (y s) ∈ G at k'
        change g (restoreThrough a f (y s)) = restoreThrough a f (x s)
        rw [←e',show restoreThrough a f (x s) = x s from if_pos l] at k' ⊢
        exact K _ k' b'
      obtain ⟨p,q⟩ := unchanged _ t J
      change restoreThrough a f (y s) ∈ G at k'
      change g (restoreThrough a f (y s)) = restoreThrough a f (x s)
      rw [q] at k' ⊢
      exact (H.pin _ t k').trans p.symm
    change ∀ z ∈ G, g z < restoreThrough a f (x n)
    rw [show restoreThrough a f (x n) = f (x n) from if_neg h.not_ge]
    exact H.bound
  exact W.congr (fun _ j => (unchanged _ j (fun r => B ⟨_,r⟩)).1.symm)
    (fun _ j => (unchanged _ j (fun r => B ⟨_,r⟩)).2.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_high
