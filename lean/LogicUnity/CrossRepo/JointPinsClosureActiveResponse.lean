import LogicUnity.CrossRepo.JointPinsClosureExactTransport

/-!
# Responses within a bounded active interval

A proper fixed point between p and the upper limit bounds the next
image of p. Thus recursive restoration of the response is available
with the same upper limit.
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


variable {r z' : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

def ActiveReset (z q p d c : Ω) :=
  ∀ r F f, ActiveCopy z q p d c r F f →
    PosCopy c r F (activeReset z q f)

def FixActive (z q : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ G : Finset Ω, (∀ b ∈ G, b < y n) →
    ∃ g, Response n x y E E G g ∧ ∀ b ∈ G, ActivePin z q b → g b = b

include hreg in
theorem ActiveReset.response (J : ActiveReset (o) q p d (x n))
    (u : q ⋖ p) (e : E n x y) (j : i < n) (k : x i = y i)
    (l : p ≤ y i) (h : y i < d) (Q : ExactImage n x y q q) :
    FixActive (o) q n x y := by
  classical
  intro G low
  let A := insert (o) (insert q (insert p (insert (y i) G)))
  obtain ⟨B,I,C',V⟩ := close_test A
  have O : o ∈ B := I (by simp [A])
  have T : q ∈ B := I (by simp [A])
  have P : p ∈ B := I (by simp [A])
  have Y : y i ∈ B := I (by simp [A])
  have Z : G ⊆ B := fun _ m => I (by simp [A,m])
  have t := e.shape.right _ _ j le_rfl
  have r := u.lt.trans_le l
  obtain ⟨f,H,W⟩ := Q B (by
    intro z m
    obtain ⟨s,g,v⟩ := V _ m
    refine v.trans_lt ?_
    simp only [A,Finset.mem_insert] at g
    rcases g with rfl|rfl|rfl|rfl|g
    exacts [(botElem_le hreg q).trans_lt (r.trans t),r.trans t,l.trans_lt t,t,low _ g])
  have L := (H.pin _ j.le Y).trans k
  have R : f p < d := by
    rcases l.eq_or_lt with z|z
    · exact ((congrArg f z).trans L).trans_lt h
    exact (H.mono _ P _ Y z).trans (L.trans_lt h)
  have M : ActiveCopy (o) q p d (x n) (x 0) B f :=
    ⟨⟨⟨H.mono,H.fix,H.bound,H.keep⟩,C',T,W⟩,O,response_bot hreg e H O,P,R⟩
  have D := (J _ _ _ M).restrict Z
  refine ⟨_,⟨D.mono,D.fix,?_,D.bound,D.keep⟩,fun _ _ v => active_in v⟩
  intro s b m
  by_cases a : ActivePin (o) q (y s)
  · rw [active_in a]
    exact le_antisymm ((M.lower (Z m) a.1).trans_eq (H.pin _ b (Z m))) (e.shape.le _ b)
  exact (active_out a).trans (H.pin _ b (Z m))

theorem ActiveCopy.exchange (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (e : E n x y) (M : On F n x y)
    (j : i < n) (U : ActivePin (o) q (y i)) (k : x i = y i)
    (X : ¬ActivePin (o) q (x n)) (Y : ¬ActivePin (o) q (y n))
    (V : FixActive (o) q n (f ∘ x) (f ∘ y)) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  have O := active_order (o) B.toRootMap
  refine unfold_E.mpr ⟨image_shape e.shape O M,?_⟩
  intro A low
  rw [Function.comp_apply,active_out Y] at low
  obtain ⟨g,H,G⟩ := V A low
  refine ⟨g,H.mono,fun _ m l => H.fix _ m (l.trans_le
    (B.toRootMap.active_le (o) (M _ (Nat.zero_le _)).1)),?_,?_,H.keep⟩
  · intro s h m
    have l := h.lt_of_ne fun u => by
      subst s
      rw [Function.comp_apply,active_out Y] at m
      exact lt_irrefl _ (low _ m)
    by_cases W : ActivePin (o) q (x s) ∨ ActivePin (o) q (y s)
    · have A := D.active_rigid hreg e j U k l W
      have P := W.elim (fun t => A ▸ t) id
      simp only [Function.comp_apply,A,active_in P] at m ⊢
      exact G _ m P
    push Not at W
    rw [Function.comp_apply,active_out W.2] at m ⊢
    rw [Function.comp_apply,active_out W.1]
    exact H.pin _ h m
  rw [Function.comp_apply,active_out X]
  exact H.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveReset.response
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.exchange
