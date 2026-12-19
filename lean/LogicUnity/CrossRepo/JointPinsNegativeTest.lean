import LogicUnity.CrossRepo.JointPinsOneMark

/-!
# Reflecting a negative E row with a finite positive extension

For a failed row retain a single failing test as well. The pin
values required of the answer and all its compulsory fixed points
must be restored by the first copy. For the left roof a weak
upper bound suffices.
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


def On (F : Finset Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ i ≤ n, x i ∈ F ∧ y i ∈ F

def Left (a : Ω) (n : ℕ) (x : ℕ → Ω) :=
  x 0 ≤ a ∧ ∀ i < n, x i < a

theorem pull_shape (u : PosCopy a b F f) (s : On F n x y)
    (d : Shape n (f ∘ x) (f ∘ y)) : Shape n x y := by
  have ref {p q : Ω} (i : p ∈ F) (j : q ∈ F) (t : f p < f q) : p < q := by
    by_contra! l
    rcases l.eq_or_lt with rfl|l
    exacts [lt_irrefl _ t,(u.mono _ j _ i l).not_gt t]
  exact ⟨fun i j ij jn => ref (s i (ij.trans_le jn).le).1 (s j jn).1 (d.left i j ij jn),
    fun i j ij jn => ref (s i (ij.trans_le jn).le).2 (s j jn).2 (d.right i j ij jn),
    fun i h => le_of_not_gt fun l => (u.mono _ (s i h).2 _ (s i h).1 l).not_ge (d.le i h)⟩

theorem pull_locked (u : PosCopy a b F f) (s : On F n x y)
    (l : ∀ z ∈ F, z < x 0 → f z = z) (p : ∀ i < n, f (x i) = x i) (t : f (x n) ≤ x n)
    (sub : G ⊆ F) (low : ∀ v ∈ G, v < y n)
    (e : E n (f ∘ x) (f ∘ y)) : ∃ g, Response n x y E E G g := by
  classical
  obtain ⟨h,v⟩ := e.respond (G.image f) (by
    intro r m
    obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp m
    exact u.mono _ (sub j) _ (s n le_rfl).2 (low _ j))
  have mem {w} (i : w ∈ G) : f w ∈ G.image f := Finset.mem_image_of_mem _ i
  refine ⟨h ∘ f,fun r j q k z => v.mono _ (mem j) _ (mem k) (u.mono _ (sub j) _ (sub k) z),
    ?_,?_,fun _ j => (v.bound _ (mem j)).trans_le t,?_⟩
  · intro q j r
    have y := u.mono q (sub j) _ (s 0 (Nat.zero_le _)).1 r
    exact (v.fix _ (mem j) y).trans (l _ (sub j) r)
  · intro i w m
    rcases w.eq_or_lt with rfl|w
    · exact (lt_irrefl _ (low _ m)).elim
    exact (v.pin i w.le (mem m)).trans (p _ w)
  intro m U V r z
  exact v.keep m _ _ (u.keep m U V r (fun i h => ⟨sub (z i h).1,sub (z i h).2⟩))
    (fun i h => ⟨mem (z i h).1,mem (z i h).2⟩)

theorem pull_response (u : PosCopy a b F f) (s : On F n x y)
    (l : x 0 ≤ b) (p : ∀ i < n, f (x i) = x i) (t : f (x n) ≤ x n)
    (sub : G ⊆ F) (low : ∀ v ∈ G, v < y n)
    (e : E n (f ∘ x) (f ∘ y)) : ∃ g, Response n x y E E G g :=
  pull_locked u s (fun _ j r => u.fix _ j (r.trans_le l)) p t sub low e

def Locked (F : Finset Ω) (f : Ω → Ω) (n : ℕ) (x : ℕ → Ω) :=
  (∀ z ∈ F, z < x 0 → f z = z) ∧ (∀ i < n, f (x i) = x i) ∧ f (x n) ≤ x n

theorem failure_locked (l : y n < c) (a b : Ω) :
    ∃ G : Finset Ω, (∀ p ∈ G, p < c) ∧ ∀ (F : Finset Ω) (f : Ω → Ω),
      G ⊆ F → PosCopy a b F f → On F n x y → Locked F f n x →
      E n (f ∘ x) (f ∘ y) → E n x y := by
  classical
  by_cases e : E n x y
  · exact ⟨∅,by simp,fun _ _ _ _ _ _ _ => e⟩
  by_cases d : Shape n x y
  case neg =>
    exact ⟨∅,by simp,fun _ _ _ u s _ h => (d (pull_shape u s h.shape)).elim⟩
  have b := (not_and.mp (mt unfold_E.mpr e)) d
  push Not at b
  obtain ⟨G,w,p⟩ := b
  refine ⟨G,fun _ m => (w _ m).trans l,?_⟩
  intro F f sub u s lo h
  obtain ⟨g,v⟩ := pull_locked u s lo.1 lo.2.1 lo.2.2 sub w h
  exact (p g v).elim

theorem left_locked (u : PosCopy a a F f) (s : On F n x y) (lo : Left a n x) :
    Locked F f n x := by
  refine ⟨fun _ j v => u.fix _ j (v.trans_le lo.1),fun i j => u.fix _ (s i j.le).1 (lo.2 i j),?_⟩
  show f (x n) ≤ x n
  ·
    rcases lt_or_ge (x n) a with v|v
    · exact (u.fix _ (s n le_rfl).1 v).le
    exact (u.bound _ (s n le_rfl).1).le.trans v
theorem failure_test (l : y n < c) (a : Ω) :
    ∃ G : Finset Ω, (∀ p ∈ G, p < c) ∧ ∀ (F : Finset Ω) (f : Ω → Ω),
      G ⊆ F → PosCopy a a F f → On F n x y → Left a n x →
      E n (f ∘ x) (f ∘ y) → E n x y := by
  obtain ⟨G,t,g⟩ := failure_locked (x:=x) l a a
  exact ⟨G,t,fun _ _ v u s lo => g _ _ v u s (left_locked u s lo)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.pull_shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.pull_locked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.failure_locked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.left_locked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.pull_response
#print axioms LogicUnity.CrossRepo.JointPinsRoom.failure_test
