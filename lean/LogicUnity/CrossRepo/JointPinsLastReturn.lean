import LogicUnity.CrossRepo.JointPinsRaiseMaximum

/-!
# Producing an interior fixed pin after an arbitrary run of moves

At the first possible roof over the last live pin q, every test
has maximum at most q. Move q down in the response and put it
back along reach. All earlier pairs can be retained.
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


omit [WellFoundedLT Ω] in
theorem return_shape (s : Shape (n+1) x y) (c : y n < a) :
    Shape (n+1) (Function.update (Function.update x n (y n)) (n+1) a)
      (Function.update y (n+1) a) := by
  have m := s.le n (by omega)
  have v : Prefix (n+1) y (y n) := by
    refine ⟨fun i j l t => s.right _ _ l t.le,?_⟩
    intro i t
    rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|u
    · exact le_rfl
    exact (s.right _ _ u (by omega)).le
  have w : Prefix (n+1) (Function.update x n (y n)) (y n) := by
    constructor
    · intro i j l t
      rw [Function.update_of_ne (by omega : i ≠ n)]
      rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|u
      · rw [Function.update_self]
        exact (s.left _ _ l (by omega)).trans_le m
      rw [Function.update_of_ne u.ne]
      exact s.left _ _ l t.le
    intro i t
    rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|u
    · simp
    rw [Function.update_of_ne u.ne]
    exact (s.left _ _ u (by omega)).le.trans m
  refine ⟨w.inc c,v.inc c,?_⟩
  intro i t
  rcases t.eq_or_lt with rfl|u
  · simp
  rw [Function.update_of_ne u.ne,Function.update_of_ne u.ne]
  by_cases r : i = n
  · simp [r]
  rw [Function.update_of_ne r]
  exact s.le _ u.le

theorem last_return (h : E (n+1) x y) (w : Reach (x n) (y n)) (c : y n ⋖ a) :
    At (n+1) (Function.update x n (y n)) y a a := by
  classical
  have s := return_shape h.shape c.lt
  by_cases v : n = 0
  · subst n
    have e := E.refl s.right
    refine e.congr ?_ (fun _ _ => rfl)
    intro i t
    interval_cases i <;> simp
  refine unfold_E.mpr ⟨s,?_⟩
  intro F l
  rw [Function.update_self] at l
  let G := insert (y n) F
  have sub : F ⊆ G := Finset.subset_insert _ _
  have i : y n ∈ G := Finset.mem_insert_self _ _
  have k : ∀ z ∈ G, z ≤ y n := fun z m =>
    (Finset.mem_insert.mp m).elim Eq.le (fun j => c.le_of_lt (l z j))
  obtain ⟨f,u⟩ := h.respond G (fun _ o1 =>
    (k _ o1).trans_lt (h.shape.right n (n+1) (by omega) le_rfl))
  have e := u.pin n (by omega) i
  have r : Reach (f (y n)) (y n) := e.symm ▸ w
  let g := Function.update f (y n) (y n)
  have z : g (y n) = y n := Function.update_self ..
  have t : OrderOn G f := u.mono
  have m : OrderOn G g := t.top k (r.shape.le 0 le_rfl)
  refine ⟨g,fun _ j _ b => m _ (sub j) _ (sub b),?_,?_,?_,?_⟩
  · rw [Function.update_of_ne (by omega : 0 ≠ n+1),Function.update_of_ne (Ne.symm v)]
    intro b j d
    have b1 : b < y n := d.trans_le ((h.shape.left _ _ (by omega) (by omega)).le.trans
      (h.shape.le _ (by omega)))
    exact (Function.update_of_ne b1.ne _ _).trans (u.fix _ (sub j) d)
  · intro j b i'
    rcases b.eq_or_lt with rfl|d
    · rw [Function.update_self] at i'
      exact (lt_irrefl _ (l _ i')).elim
    rw [Function.update_of_ne d.ne] at i' ⊢
    rw [Function.update_of_ne d.ne]
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|k'
    · simp [z]
    rw [Function.update_of_ne k'.ne]
    exact (Function.update_of_ne (h.shape.right _ _ k' (by omega)).ne _ _).trans
      (u.pin j d.le (sub i'))
  · rw [Function.update_self]
    intro b j
    rcases (k b (sub j)).eq_or_lt with rfl|d
    · exact z.trans_lt c.lt
    exact (m _ (sub j) _ i d).trans (z.trans_lt c.lt)
  intro k1 A B e1 y1
  have g1 : On G k1 A B := fun _ j => ⟨sub (y1 _ j).1,sub (y1 _ j).2⟩
  exact (top_iff t k g1 r).mpr (u.keep _ _ _ e1 g1)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.return_shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.last_return
