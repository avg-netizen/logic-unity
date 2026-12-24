import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
import LogicUnity.CrossRepo.RoadMixedRowsValue
import Mathlib.SetTheory.Ordinal.Rank
import RoadMixedRecogForest

/-!
# Recognized Mixed tapes, part 3: the values of sources as ordinals, only through their order

`pos e`: the position of the value e in the order `cmpExpr`, among the values of sources (`G`). `ph c`: the ordinal of a sum c. Both only describe the order of the library: `pos_le`, `ph_le`.
**`ph_read`**: the ordinal of the sum of a word is the value of its script (`ov`), where a kid counts ω to the power B·(pos + 1).
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open GeminiFiniteProofL2 (cmpCnf cmpCnf_cons_cons CmpPreorder ChainSorted)
open GeminiFiniteProofS2 (raises_toExpr)
open LogicUnity.CrossRepo.MixedRows (L1)
open Alexander313.Carlson (coreBound)
open Ordinal

/-- The values of sources. -/
def G (e : Expr) : Prop := ∃ p : Mixed, p.toExpr 0 = e
theorem g_expr (p : Mixed) (j : ℕ) : G (p.toExpr j) := ⟨raises p j, by rw [raises_toExpr, Nat.zero_add]⟩
def Bef (u v : Expr) : Prop := G u ∧ G v ∧ cmpExpr u v = .lt
theorem bef_wf : WellFounded Bef := by
  classical
  let f (e : Expr) : Mixed := if h : G e then h.choose else .seed
  have hf {e : Expr} (h : G e) : (f e).toExpr 0 = e := by simp only [f, dif_pos h]; exact h.choose_spec
  refine Subrelation.wf (r := InvImage (fun u v : Mixed => u.exactLt v = true) f) ?_ (InvImage.wf f exactLt_wf)
  rintro u v ⟨a, b, c⟩
  show ((f u).cmp (f v) == .lt) = true
  rw [Mixed.cmp, hf a, hf b, c]; rfl
instance : IsWellFounded Expr Bef := ⟨bef_wf⟩
/-- The position of a value. -/
noncomputable def pos (e : Expr) : K := IsWellFounded.rank Bef e
theorem pos_lt {u v : Expr} (a : G u) (b : G v) (h : cmpExpr u v = .lt) : pos u < pos v := IsWellFounded.rank_lt_of_rel (r := Bef) ⟨a, b, h⟩
theorem pos_le {u v : Expr} (b : G v) (h : cmpExpr u v ≠ .gt) : pos u ≤ pos v := by
  rw [pos, IsWellFounded.rank_eq]
  exact Ordinal.iSup_le fun ⟨w, a, _, c⟩ => Order.succ_le_of_lt (pos_lt a b (L1.lt_of_lt_of_le c h))
theorem pos_eq {u v : Expr} (a : G u) (b : G v) (h : cmpExpr u v = .eq) : pos u = pos v :=
  le_antisymm (pos_le b (by simp [h])) (pos_le a (by simp [L1.eq_symm h]))
/-- The order is that of the positions. -/
theorem le_of_pos {u v : Expr} (a : G u) (b : G v) (h : pos u ≤ pos v) : cmpExpr u v ≠ .gt := fun e =>
  (pos_lt b a (by rw [L1.skew, e]; rfl)).not_ge h

/-! ### Sums -/

noncomputable def eo : Option Expr → NONote → K | none, f => f.repr | some u, f => coreBound * (pos u + 1) + f.repr
/-- The ordinal of a sum. -/
noncomputable def ph : Cnf → K | [] => 0 | (o, f) :: s => ω ^ eo o f + ph s
/-- The kids of a sum are values of sources. -/
def GS (s : Cnf) : Prop := ∀ u f, (some u, f) ∈ s → G u
/-- The value of a kid. -/
noncomputable def kp (e : Expr) : K := ω ^ (coreBound * (pos e + 1))

theorem repr_nil : (0 : NONote).repr = 0 := rfl
theorem eo_add (o : Option Expr) (e f : NONote) : eo o (e + f) = eo o e + f.repr := by cases o <;> simp [eo, NONote.repr_add, add_assoc]
theorem note_cmp {e f : NONote} : (cmpNONote e f = .lt → e.repr < f.repr) ∧ (cmpNONote e f = .eq → e = f) :=
  ⟨fun h => (CmpPreorder.cmpNONote_lt_iff e f).mp h, fun h => (CmpPreorder.cmpNONote_eq_iff e f).mp h⟩
theorem eo_cmp {o o' : Option Expr} {e f : NONote} (a : ∀ u, o = some u → G u) (b : ∀ u, o' = some u → G u) :
    (cmpOptExp o e o' f = .lt → eo o e < eo o' f) ∧ (cmpOptExp o e o' f = .eq → eo o e = eo o' f) := by
  have low {u v : Expr} (h : pos u < pos v) : eo (some u) e < eo (some v) f := by
    refine lt_of_lt_of_le ?_ le_self_add
    calc coreBound * (pos u + 1) + e.repr < coreBound * (pos u + 1) + coreBound := add_lt_add_right (nonote_repr_lt_coreBound e) _
      _ = coreBound * (pos u + 1 + 1) := by rw [mul_add _ (pos u + 1), mul_one]
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add_left (Order.add_one_le_of_lt h) 1)
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨note_cmp.1, fun h => by rw [note_cmp.2 h]⟩
    | some v =>
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      refine (nonote_repr_lt_coreBound e).trans_le ((?_ : _ ≤ coreBound * (pos v + 1)).trans le_self_add)
      exact le_mul_of_one_le_right bot_le le_add_self
  | some u =>
    cases o' with
    | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | some v =>
      have a := a u rfl; have b := b v rfl
      cases c : cmpExpr u v with
      | lt => exact ⟨fun _ => low (pos_lt a b c), fun h => by simp [cmpOptExp, cmpHead, c] at h⟩
      | gt => exact ⟨fun h => by simp [cmpOptExp, cmpHead, c] at h, fun h => by simp [cmpOptExp, cmpHead, c] at h⟩
      | eq =>
        have q := pos_eq a b c
        simp only [cmpOptExp, cmpHead, c, eo, q]
        exact ⟨fun h => add_lt_add_right (note_cmp.1 h) _, fun h => by rw [note_cmp.2 h]⟩
theorem opt_skew (o o' : Option Expr) (e f : NONote) : cmpOptExp o e o' f = (cmpOptExp o' f o e).swap := L1.cmpOptExp_skew o e o' f
theorem GS.tail {x : Option Expr × NONote} {s : Cnf} (h : GS (x :: s)) : GS s := fun u f m => h u f (List.mem_cons_of_mem _ m)
theorem GS.head {o : Option Expr} {f : NONote} {s : Cnf} (h : GS ((o, f) :: s)) : ∀ u, o = some u → G u := fun u e => h u f (by rw [e]; exact List.mem_cons_self)
theorem eo_le {o o' : Option Expr} {e f : NONote} (a : ∀ u, o = some u → G u) (b : ∀ u, o' = some u → G u) (h : cmpOptExp o e o' f ≠ .gt) : eo o e ≤ eo o' f := by
  cases c : cmpOptExp o e o' f with
  | lt => exact ((eo_cmp a b).1 c).le
  | eq => exact ((eo_cmp a b).2 c).le
  | gt => exact (h c).elim
/-- A sorted sum is below each power above its first term. -/
theorem ph_lt : ∀ {s : Cnf} {α : K}, GS s → ChainSorted s → (∀ o f t, s = (o, f) :: t → eo o f < α) → ph s < ω ^ α
  | [], α, _, _, _ => opow_pos _ omega0_pos
  | [(o, f)], α, _, _, h => by simpa [ph] using (opow_lt_opow_iff_right one_lt_omega0).mpr (h o f [] rfl)
  | (o, f) :: (o', f') :: t, α, g, c, h => by
    rw [ph]
    refine isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (h o f _ rfl)) (ph_lt g.tail c.tail ?_)
    rintro o₁ f₁ t₁ e
    cases e
    exact (eo_le g.tail.head g.head c.1).trans_lt (h o f _ rfl)
theorem ph_add {x y : Cnf} (gx : GS x) (gy : GS y) (cx : ChainSorted x) : ph (cnfAdd x y) = ph x + ph y := by
  cases y with
  | nil => simp [cnfAdd, ph]
  | cons z t =>
    obtain ⟨o', f'⟩ := z
    rw [cnfAdd]
    induction x with
    | nil => simp [cnfAddOnto, ph]
    | cons z x ih =>
      obtain ⟨o, f⟩ := z
      rw [cnfAddOnto]
      cases c : cmpOptExp o f o' f' with
      | lt =>
        have := ph_lt (α := eo o' f') gx cx (by rintro _ _ _ e; cases e; exact (eo_cmp gx.head gy.head).1 c)
        simp only
        rw [ph.eq_2 o' f' t, ← add_assoc, add_of_omega0_opow_le this le_rfl]
      | eq => simp only [ph, ih gx.tail cx.tail, add_assoc]
      | gt => simp only [ph, ih gx.tail cx.tail, add_assoc]
theorem ph_mul {x : Cnf} (gx : GS x) (cx : ChainSorted x) (f : NONote) : ph (cnfMulPow x f) = ph x * ω ^ f.repr := by
  cases x with
  | nil => simp [cnfMulPow, ph]
  | cons z t =>
    obtain ⟨o, e⟩ := z
    rw [cnfMulPow]
    split_ifs with h
    · have h : (0 : K) < f.repr := h
      rw [ph, ph, eo_add, add_zero, ph, opow_add]
      refine le_antisymm (mul_le_mul' le_self_add le_rfl) ?_
      -- ph t ≤ ω^E·n
      have : ∀ {s : Cnf}, GS s → ChainSorted s → (∀ o' f' t, s = (o', f') :: t → eo o' f' ≤ eo o e) → ∃ n : ℕ, ph s ≤ ω ^ eo o e * n := by
        intro s
        induction s with
        | nil => exact fun _ _ _ => ⟨0, by simp [ph]⟩
        | cons z s ih =>
          obtain ⟨o', f'⟩ := z
          intro g c q
          have q₀ := q o' f' s rfl
          obtain ⟨n, hn⟩ := ih g.tail c.tail (by rintro o₁ f₁ t₁ rfl; exact (eo_le g.tail.head g.head c.1).trans q₀)
          refine ⟨n + 1, ?_⟩
          rw [ph, Nat.cast_add, Nat.cast_one, ← Nat.cast_one (R := K), ← Nat.cast_add, Nat.add_comm n 1, Nat.cast_add, mul_add, Nat.cast_one, mul_one]
          exact add_le_add (opow_le_opow_right omega0_pos q₀) hn
      obtain ⟨n, hn⟩ := this (s := (o, e) :: t) gx cx (by rintro _ _ _ q; cases q; exact le_rfl)
      rw [ph] at hn
      refine (mul_le_mul' hn le_rfl).trans ?_
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨γ, e⟩ : ∃ γ, f.repr = 1 + γ := ⟨_, (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr h)).symm⟩
        rw [e, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 hn]
    · rw [nonote_eq_zero_of_not_pos h]; simp
theorem ph_cmp : ∀ {x y : Cnf}, GS x → GS y → ChainSorted x → ChainSorted y → (cmpCnf x y = .lt → ph x < ph y) ∧ (cmpCnf x y = .eq → ph x = ph y)
  | [], [], _, _, _, _ => ⟨fun h => by simp at h, fun _ => rfl⟩
  | [], (o, f) :: t, _, _, _, _ => ⟨fun _ => (opow_pos _ omega0_pos).trans_le le_self_add, fun h => by simp at h⟩
  | _ :: _, [], _, _, _, _ => ⟨fun h => by simp at h, fun h => by simp at h⟩
  | (o, e) :: x, (o', f) :: y, gx, gy, cx, cy => by
    rw [cmpCnf_cons_cons]
    have E := eo_cmp (e := e) (f := f) gx.head gy.head
    cases c : cmpOptExp o e o' f with
    | lt =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      exact (ph_lt gx cx (by rintro _ _ _ q; cases q; exact E.1 c)).trans_le le_self_add
    | gt => exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    | eq =>
      have i := ph_cmp gx.tail gy.tail cx.tail cy.tail
      simp only [ph, E.2 c]
      exact ⟨fun h => add_lt_add_right (i.1 h) _, fun h => by rw [i.2 h]⟩
theorem ph_le {x y : Cnf} (gx : GS x) (gy : GS y) (cx : ChainSorted x) (cy : ChainSorted y) : cmpCnf x y ≠ .gt ↔ ph x ≤ ph y := by
  have a := ph_cmp gx gy cx cy
  cases c : cmpCnf x y with
  | lt => simpa using (a.1 c).le
  | eq => simpa using (a.2 c).le
  | gt =>
    have : cmpCnf y x = .lt := by rw [L1.cmpCnf_skew, c]; rfl
    simpa using (ph_cmp gy gx cy cx).1 this

/-! ### The sum of a word -/

/-- The values of the letters. -/
noncomputable def rh (d : ℕ) (K' : Fin d → Expr) (p : ℕ) : K := if h : p < d then kp (K' ⟨p, h⟩) else 1
theorem gs_script {d : ℕ} {K' : Fin d → Expr} (g : ∀ i, G (K' i)) : ∀ s : Script, GS (scriptToCnf d K' s) := by
  have add {x y : Cnf} (a : GS x) (b : GS y) : GS (cnfAdd x y) := by
    cases y with
    | nil => exact a
    | cons z t =>
      obtain ⟨o', f'⟩ := z
      rw [cnfAdd]
      induction x with
      | nil => exact b
      | cons z x ih =>
        obtain ⟨o, f⟩ := z
        rw [cnfAddOnto]
        have : GS ((o, f) :: cnfAddOnto o' f' ((o', f') :: t) x) := by
          intro u e m
          rcases List.mem_cons.mp m with m | m
          · cases m; exact a u f List.mem_cons_self
          · exact ih a.tail u e m
        split
        · exact b
        · exact this
  intro s
  induction s with
  | nil => exact fun u f m => by simp [scriptToCnf] at m
  | say p =>
    intro u f m
    rw [scriptToCnf] at m
    split_ifs at m
    · simp at m; rw [m.1]; exact g _
    · simp at m
  | seq s t i j => exact add i j
  | loop s a i _ =>
    rw [scriptToCnf]
    cases c : scriptToCnf d K' s with
    | nil => exact fun u f m => by simp [cnfMulPow] at m
    | cons z t =>
      obtain ⟨o, f⟩ := z
      rw [c] at i
      rw [cnfMulPow]
      split_ifs
      · intro u e m
        simp at m
        exact i.head u m.1.symm
      · exact i
theorem ph_script {d : ℕ} {K' : Fin d → Expr} (g : ∀ i, G (K' i)) : ∀ s : Script, ph (scriptToCnf d K' s) = ov (rh d K') s := by
  intro s
  induction s with
  | nil => rfl
  | say p =>
    rw [scriptToCnf, ov, rh]
    split_ifs
    · simp [ph, eo, kp, repr_nil]
    · simp [ph, eo, repr_nil]
  | seq s t i j => rw [scriptToCnf, ov, ph_add (gs_script g s) (gs_script g t) (GeminiFiniteProofL2.scriptToCnf_sorted L1 _ _ _), i, j]
  | loop s a i _ => rw [scriptToCnf, ov, ph_mul (gs_script g s) (GeminiFiniteProofL2.scriptToCnf_sorted L1 _ _ _), i, cnf_exact]
/-- The ordinal of the sum of a word, from the term in which each event occurs once. -/
theorem ph_read {d : ℕ} {K' : Fin d → Expr} (g : ∀ i, G (K' i)) (w : List ℕ) : ph (scriptToCnf d K' (Script.read d w)) = dv (rh d K') (.tm d 0 w) := by
  rw [ph_script g, dv_read, Nat.add_zero]
#print axioms ph_read
end LogicUnity.CrossRepo.MixedRecog
