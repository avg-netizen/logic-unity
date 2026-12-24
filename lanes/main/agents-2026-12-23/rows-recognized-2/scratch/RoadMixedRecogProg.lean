import RoadMixedRecogMap
import LogicUnity.CrossRepo.RoadMixedRowsProg

/-!
# Recognized Mixed tapes, part 7: a program for maps with exponent items

`remS m F G`: what is left of F when as many of its first trees as possible are put into G. **`remS_iff`**: nothing is left iff `Inc m F G`. `toS`: the forest of a list of rows. `covB X Y` compares two lists;
**`covB_iff`**: it decides whether there is a map (`IsMapS`), for the lists of forests with one root n.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.MixedRows (Lab)
open FF

def wid : FF → ℕ | .nil => 0 | .cons _ _ _ r => wid r + 1
theorem wid_app : ∀ F G : FF, wid (F ++ G) = wid F + wid G
  | .nil, _ => by simp [wid]
  | .cons _ _ _ r, G => by simp [wid, wid_app r G]; omega
def remS : Md → FF → FF → FF
  | _, F, .nil => F
  | m, F, .cons l' y k' r' =>
    let A := remS (m.sub y) F k'
    let B := match F with
      | .nil => .nil
      | .cons l x k r => if l = l' ∧ (l.dir = true → m = .top) ∧ (x = true → m.sub y = .exp) ∧ remS .top k k' = .nil then r else .cons l x k r
    remS m (if wid A ≤ wid B then A else B) r'

/-- S is what is left of F. -/
def Left (m : Md) (F G S : FF) : Prop := (∃ P, F = P ++ S ∧ Inc m P G) ∧ ∀ P Q, F = P ++ Q → Inc m P G → ∃ M, Q = M ++ S
theorem left_trans {m : Md} {G N C P Q S : FF} (h : Left m C G S) (e : P ++ Q = N ++ C) (k : Inc m P G) : ∃ M, Q = M ++ S := by
  rcases Inc.split e with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
  · exact h.2 M Q rfl k.snd
  · obtain ⟨P₂, a, _⟩ := h.1
    exact ⟨M ++ P₂, by rw [app_assoc, ← a]⟩
theorem suffix_of {F P Q A B : FF} (h : F = P ++ A) (k : F = Q ++ B) (l : wid B ≤ wid A) : ∃ N, A = N ++ B := by
  rcases Inc.split (h.symm.trans k) with ⟨M, _, b⟩ | ⟨M, _, b⟩
  · have := congrArg wid b
    rw [wid_app] at this
    cases M with
    | nil => exact ⟨.nil, b.symm⟩
    | cons => simp only [wid] at this; omega
  · exact ⟨M, b⟩
theorem remS_left : ∀ (G F : FF) (m : Md), Left m F G (remS m F G)
  | .nil, F, m => by
    refine ⟨⟨.nil, by simp [remS], .nil _ _⟩, fun P Q e h => ?_⟩
    cases P with
    | nil => exact ⟨.nil, by simpa [remS] using e.symm⟩
    | cons => exact (Inc.not_nil h).elim
  | .cons l' y k' r', F, m => by
    have hA := remS_left k' F (m.sub y)
    obtain ⟨⟨PA, eA, iA⟩, mA⟩ := hA
    generalize hAA : remS (m.sub y) F k' = A at eA mA
    have key : ∀ B : FF, (∃ P, F = P ++ B ∧ ∀ P₂, Inc m P₂ r' → Inc m (P ++ P₂) (.cons l' y k' r')) →
        (∀ l x k r Q, F = .cons l x k (r ++ Q) → l = l' → (l.dir = true → m = .top) → (x = true → m.sub y = .exp) → Inc .top k k' → r ++ Q = B) →
        Left m F (.cons l' y k' r') (remS m (if wid A ≤ wid B then A else B) r') := by
      rintro B ⟨PB, eB, iB⟩ mB
      generalize hC : (if wid A ≤ wid B then A else B) = C
      have hr := remS_left r' C m
      have sA : ∃ N, A = N ++ C := by
        split at hC
        · exact ⟨.nil, hC⟩
        · subst hC; exact suffix_of eA eB (by omega)
      have sB : ∃ N, B = N ++ C := by
        split at hC
        · subst hC; exact suffix_of eB eA (by assumption)
        · exact ⟨.nil, hC⟩
      constructor
      · obtain ⟨P₂, e, i⟩ := hr.1
        split at hC
        · subst hC; exact ⟨PA ++ P₂, by rw [app_assoc, ← e]; exact eA, .down rfl iA i⟩
        · subst hC; exact ⟨PB ++ P₂, by rw [app_assoc, ← e]; exact eB, iB _ i⟩
      · intro P Q e h
        cases h with
        | nil =>
          obtain ⟨P₂, e', _⟩ := hr.1
          obtain ⟨N, eN⟩ := sA
          exact ⟨PA ++ (N ++ P₂), by rw [nil_app] at e; rw [← e, eA, eN, app_assoc, app_assoc, ← e']⟩
        | mat a b i i' =>
          obtain ⟨N, eN⟩ := sB
          exact left_trans hr ((mB _ _ _ _ Q (by rw [e, cons_app]) rfl a b i).trans eN) i'
        | down z i i' =>
          subst z
          obtain ⟨M, eM⟩ := mA _ _ (e.trans (app_assoc _ _ _)) i
          obtain ⟨N, eN⟩ := sA
          exact left_trans hr (N := M ++ N) (by rw [eM, eN, app_assoc]) i'
    cases F with
    | nil => rw [remS, hAA]; exact key .nil ⟨.nil, rfl, fun _ h => .skip h⟩ (fun _ _ _ _ _ e => by cases e)
    | cons l x k r =>
      have hk := remS_left k' k .top
      rw [remS, hAA]
      split
      · rename_i c
        obtain ⟨rfl, c, b, d⟩ := c
        refine key r ⟨.cons l x k .nil, rfl, fun P₂ h => .mat c b ?_ h⟩ (fun _ _ _ _ _ e _ _ _ _ => by cases e; rfl)
        obtain ⟨P, e, i⟩ := hk.1
        rw [d, app_nil] at e; subst e; exact i
      · rename_i c
        refine key (.cons l x k r) ⟨.nil, rfl, fun _ h => .skip h⟩ (fun l₁ x₁ k₁ r₁ Q e a b b' i => ?_)
        cases e
        refine (c ⟨a, b, b', ?_⟩).elim
        obtain ⟨M, e⟩ := hk.2 k .nil (app_nil k).symm i
        cases M with
        | nil => exact e.symm
        | cons => cases e
theorem remS_iff {m : Md} {F G : FF} : remS m F G = .nil ↔ Inc m F G := by
  have h := remS_left G F m
  constructor
  · intro e
    obtain ⟨P, a, i⟩ := h.1
    rw [e, app_nil] at a; subst a; exact i
  · intro i
    obtain ⟨M, e⟩ := h.2 F .nil (app_nil F).symm i
    cases M with
    | nil => exact e.symm
    | cons => cases e
instance {m : Md} {F G : FF} : Decidable (Inc m F G) := decidable_of_iff _ remS_iff

/-- The forest of a list of rows; n bounds the length. -/
def toS : ℕ → ℕ → Ms → FF
  | n+1, d, (_, l, x) :: Z => .cons l x (toS n (d+1) (Z.takeWhile fun r => d < r.1)) (toS n d (Z.dropWhile fun r => d < r.1))
  | _, _, _ => .nil
theorem cut_fs {d : ℕ} (r : FF) : ∀ X : Ms, (∀ x ∈ X, d < x.1) → (X ++ fs d r).takeWhile (fun r => decide (d < r.1)) = X ∧ (X ++ fs d r).dropWhile (fun r => decide (d < r.1)) = fs d r
  | [], _ => by cases r <;> simp [fs]
  | x :: X, h => by
    have := cut_fs r X fun y m => h y (List.mem_cons_of_mem _ m)
    have hx := h x List.mem_cons_self
    simp [hx, this.1, this.2]
theorem fs_mem : ∀ (F : FF) (d : ℕ), ∀ x ∈ fs d F, d ≤ x.1
  | .nil, _, _, h => by simp [fs] at h
  | .cons l y k r, d, x, h => by
    simp only [fs, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := fs_mem k (d+1) x h; omega
    · exact fs_mem r d x h
theorem toS_fs : ∀ (F : FF) (n d : ℕ), (fs d F).length ≤ n → toS n d (fs d F) = F
  | .nil, n, d, _ => by cases n <;> rfl
  | .cons l x k r, 0, d, h => by simp [fs] at h
  | .cons l x k r, n+1, d, h => by
    obtain ⟨a, b⟩ := cut_fs (d := d) r (fs (d+1) k) fun x m => fs_mem k (d+1) x m
    simp only [fs, List.cons_append, List.length_cons, List.length_append] at h
    rw [fs, List.cons_append, toS, a, b, toS_fs k n (d+1) (by omega), toS_fs r n d (by omega)]
/-- The rows determine the forest. -/
theorem fs_inj {F G : FF} {d : ℕ} (h : fs d F = fs d G) : F = G := by
  rw [← toS_fs F _ d le_rfl, ← toS_fs G _ d le_rfl, h]

/-- **The program** for two lists of rows. -/
def covB (X Y : Ms) : Bool := decide (remS .top (toS X.length 0 X) (toS Y.length 0 Y) = .nil)
theorem covB_iff (C C' : FF) : covB (fs 0 (.cons .n false C .nil)) (fs 0 (.cons .n false C' .nil)) = true ↔ ∃ f, IsMapS (fs 0 (.cons .n false C .nil)) (fs 0 (.cons .n false C' .nil)) f := by
  rw [covB, decide_eq_true_iff, remS_iff, maps_iff, toS_fs _ _ _ le_rfl, toS_fs _ _ _ le_rfl]
#print axioms covB_iff
end LogicUnity.CrossRepo.MixedRecog
