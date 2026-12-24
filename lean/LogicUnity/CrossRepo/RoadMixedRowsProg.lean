import LogicUnity.CrossRepo.RoadMixedRowsMain

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 10: a program

`rem s F G`: what is left of F when as many of its first trees as possible are put into G. **`rem_iff`**: nothing is left iff `Inc s F G`. `rcovB U V` reads the two tapes and compares;
**`rcovB_iff`**: on canonical codes it decides ⊑.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open Frt

def wid : Frt → ℕ | .nil => 0 | .cons _ _ r => wid r + 1
theorem wid_app : ∀ F G : Frt, wid (F ++ G) = wid F + wid G
  | .nil, _ => by simp [wid]
  | .cons _ _ r, G => by simp [wid, wid_app r G]; omega
def rem : Bool → Frt → Frt → Frt
  | _, F, .nil => F
  | s, F, .cons l' k' r' =>
    let A := rem false F k'
    let B := match F with
      | .nil => .nil
      | .cons l k r => if l = l' ∧ (l.dir = true → s = true) ∧ rem true k k' = .nil then r else .cons l k r
    rem s (if wid A ≤ wid B then A else B) r'

/-- S is what is left of F. -/
def Left (s : Bool) (F G S : Frt) : Prop := (∃ P, F = P ++ S ∧ Inc s P G) ∧ ∀ P Q, F = P ++ Q → Inc s P G → ∃ M, Q = M ++ S
theorem left_trans {s : Bool} {G N C P Q S : Frt} (h : Left s C G S) (e : P ++ Q = N ++ C) (k : Inc s P G) : ∃ M, Q = M ++ S := by
  rcases split e with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
  · exact h.2 M Q rfl k.snd
  · obtain ⟨P₂, a, _⟩ := h.1
    exact ⟨M ++ P₂, by rw [app_assoc, ← a]⟩
theorem suffix_of {F P Q A B : Frt} (h : F = P ++ A) (k : F = Q ++ B) (l : wid B ≤ wid A) : ∃ N, A = N ++ B := by
  rcases split (h.symm.trans k) with ⟨M, _, b⟩ | ⟨M, _, b⟩
  · have := congrArg wid b
    rw [wid_app] at this
    cases M with
    | nil => exact ⟨.nil, b.symm⟩
    | cons => simp only [wid] at this; omega
  · exact ⟨M, b⟩
theorem rem_left : ∀ (G F : Frt) (s : Bool), Left s F G (rem s F G)
  | .nil, F, s => by
    refine ⟨⟨.nil, by simp [rem], .nil _ _⟩, fun P Q e h => ?_⟩
    cases P with
    | nil => exact ⟨.nil, by simpa [rem] using e.symm⟩
    | cons => exact (Inc.not_nil h).elim
  | .cons l' k' r', F, s => by
    have hA := rem_left k' F false
    obtain ⟨⟨PA, eA, iA⟩, mA⟩ := hA
    generalize hAA : rem false F k' = A at eA mA
    have key : ∀ B : Frt, (∃ P, F = P ++ B ∧ ∀ P₂, Inc s P₂ r' → Inc s (P ++ P₂) (.cons l' k' r')) →
        (∀ l k r Q, F = .cons l k (r ++ Q) → l = l' → (l.dir = true → s = true) → Inc true k k' → r ++ Q = B) → Left s F (.cons l' k' r') (rem s (if wid A ≤ wid B then A else B) r') := by
      rintro B ⟨PB, eB, iB⟩ mB
      generalize hC : (if wid A ≤ wid B then A else B) = C
      have hr := rem_left r' C s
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
        | mat a i i' =>
          obtain ⟨N, eN⟩ := sB
          exact left_trans hr ((mB _ _ _ Q (by rw [e, cons_app]) rfl a i).trans eN) i'
        | down z i i' =>
          subst z
          obtain ⟨M, eM⟩ := mA _ _ (e.trans (app_assoc _ _ _)) i
          obtain ⟨N, eN⟩ := sA
          exact left_trans hr (N := M ++ N) (by rw [eM, eN, app_assoc]) i'
    cases F with
    | nil => rw [rem, hAA]; exact key .nil ⟨.nil, rfl, fun _ h => .skip h⟩ (fun _ _ _ _ e => by cases e)
    | cons l k r =>
      have hk := rem_left k' k true
      rw [rem, hAA]
      split
      · rename_i c
        obtain ⟨rfl, c, d⟩ := c
        refine key r ⟨.cons l k .nil, rfl, fun P₂ h => .mat c ?_ h⟩ (fun _ _ _ _ e _ _ _ => by cases e; rfl)
        obtain ⟨P, e, i⟩ := hk.1
        rw [d, app_nil] at e; subst e; exact i
      · rename_i c
        refine key (.cons l k r) ⟨.nil, rfl, fun _ h => .skip h⟩ (fun l₁ k₁ r₁ Q e a b i => ?_)
        cases e
        refine (c ⟨a, b, ?_⟩).elim
        obtain ⟨M, e⟩ := hk.2 k .nil (app_nil k).symm i
        cases M with
        | nil => exact e.symm
        | cons => cases e
theorem rem_iff {s : Bool} {F G : Frt} : rem s F G = .nil ↔ Inc s F G := by
  have h := rem_left G F s
  constructor
  · intro e
    obtain ⟨P, a, i⟩ := h.1
    rw [e, app_nil] at a; subst a; exact i
  · intro i
    obtain ⟨M, e⟩ := h.2 F .nil (app_nil F).symm i
    cases M with
    | nil => exact e.symm
    | cons => cases e
instance {s : Bool} {F G : Frt} : Decidable (Inc s F G) := decidable_of_iff _ rem_iff

/-- The forest of a list of rows with depths; n bounds the length. -/
def toF : ℕ → ℕ → Ls → Frt
  | n+1, d, (_, l) :: Z => .cons l (toF n (d+1) (Z.takeWhile fun r => d < r.1)) (toF n d (Z.dropWhile fun r => d < r.1))
  | _, _, _ => .nil
theorem cut_fl {d : ℕ} (r : Frt) : ∀ X : Ls, (∀ x ∈ X, d < x.1) → (X ++ fl d r).takeWhile (fun r => decide (d < r.1)) = X ∧ (X ++ fl d r).dropWhile (fun r => decide (d < r.1)) = fl d r
  | [], _ => by cases r <;> simp [fl]
  | x :: X, h => by
    have := cut_fl r X fun y m => h y (List.mem_cons_of_mem _ m)
    have hx := h x List.mem_cons_self
    simp [hx, this.1, this.2]
theorem fl_mem : ∀ (F : Frt) (d : ℕ), ∀ x ∈ fl d F, d ≤ x.1
  | .nil, _, _, h => by simp [fl] at h
  | .cons l k r, d, x, h => by
    simp only [fl, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := fl_mem k (d+1) x h; omega
    · exact fl_mem r d x h
theorem toF_fl : ∀ (F : Frt) (n d : ℕ), (fl d F).length ≤ n → toF n d (fl d F) = F
  | .nil, n, d, _ => by cases n <;> rfl
  | .cons l k r, 0, d, h => by simp [fl] at h
  | .cons l k r, n+1, d, h => by
    obtain ⟨a, b⟩ := cut_fl (d := d) r (fl (d+1) k) fun x m => fl_mem k (d+1) x m
    simp only [fl, List.cons_append, List.length_cons, List.length_append] at h
    rw [fl, List.cons_append, toF, a, b, toF_fl k n (d+1) (by omega), toF_fl r n d (by omega)]

/-- **The program**: it reads two tapes and compares their kept rows. -/
def rcovB (U V : Pat) : Bool :=
  let X := read U
  let Y := read V
  decide (rem true (toF X.length 0 X) (toF Y.length 0 Y) = .nil)
theorem rcovB_iff (u v : QiCode) : rcovB u.val v.val = true ↔ RCov u.val v.val := by
  rw [rcovB, decide_eq_true_iff, rem_iff, rcov_iff, read_code, read_code, toF_fl _ _ _ le_rfl, toF_fl _ _ _ le_rfl]
instance (u v : QiCode) : Decidable (RCov u.val v.val) := decidable_of_iff _ (rcovB_iff u v)

end LogicUnity.CrossRepo.MixedRows
