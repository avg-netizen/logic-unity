import LogicUnity.CrossRepo.RoadFootRankZero
import LogicUnity.CrossRepo.RoadFootRankLow

/-!
# Bound 1: the word 0 3 has at most the size Γ₀

A leaf of kind 1 passes at most one point of kind 1. Each word gets three values: `gv`, its value on the ground, and `av`, `bv` for the word as
contents of a point of kind 1, to be read as Ω · av + bv. A point of kind 1 with contents X behind P gives φ_(1 + av X) at the place
(index of P) + ω^(bv X). In contents of kind 1 a point of kind 1 adds ω to the power of its value *on the ground, with all that stands before it*;
this is needed since its last leaf may pass it.
-/

namespace LogicUnity.CrossRepo.RoadFootBoundOne
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal
open RoadFootRankZero (idx le_idx idx_le idx_veblen)
open RoadFootRankLow (uniq)
open RoadFootTwoAll (start)

theorem op (x : Ordinal.{0}) : 0 < ω ^ x := opow_pos _ omega0_pos
/-- The next value of φ_a after p, and ω^b more. -/
noncomputable def nx (a p b : Ordinal.{0}) : Ordinal.{0} := veblen a (idx a p + ω ^ b)
theorem lt_nx (a p b) : p < nx a p b := (le_idx a p).trans_lt (veblen_lt_veblen_iff_right.2 (lt_add_of_pos_right _ (op b)))
theorem nx_mono {a p b b'} (h : b < b') : nx a p b < nx a p b' :=
  veblen_lt_veblen_iff_right.2 ((add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 h))
theorem nx_fix {a p b} (h : 0 < a) : ω ^ nx a p b = nx a p b := by rw [← veblen_zero_apply]; exact veblen_veblen_of_lt h _
theorem le_nx (a p b) : b ≤ nx a p b := ((right_le_opow b one_lt_omega0).trans le_add_self).trans (right_le_veblen _ _)
theorem lt_nx' (a p b) : a < nx (1 + a) p b := by
  refine (le_add_self.trans (left_le_veblen (1 + a) 0)).trans_lt (veblen_lt_veblen_iff_right.2 ((op b).trans_le le_add_self))
theorem add_lt {q x y : Ordinal.{0}} (h : ω ^ q = q) (hx : x < q) (hy : y < q) : x + y < q := by
  rw [← h] at *; exact isPrincipal_add_omega0_opow _ hx hy
theorem pow_lt {q x : Ordinal.{0}} (h : ω ^ q = q) (hx : x < q) : ω ^ x < q := by
  conv_rhs => rw [← h]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 hx
theorem nx_lt {a a' p b p' b'} (h : a' < a) (hp : p' < nx a p b) (hb : b' < nx a p b) : nx a' p' b' < nx a p b := by
  have fx := nx_fix (a := a) (p := p) (b := b) (zero_le.trans_lt h)
  have e : veblen a' (nx a p b) = nx a p b := veblen_veblen_of_lt h _
  rw [← e]
  exact veblen_lt_veblen_iff_right.2 (add_lt fx ((idx_le _ _).trans_lt hp) (pow_lt fx hb))

noncomputable def v3 : F → Ordinal.{0} × Ordinal.{0} × Ordinal.{0}
  | nil => (0, 0, 0)
  | pt S k X =>
    if k = 0 then ((v3 S).1 + ω ^ (v3 X).1, (v3 S).2.1, (v3 S).2.2 + ω ^ (v3 X).1)
    else (nx (1 + (v3 X).2.1) (v3 S).1 (v3 X).2.2, (v3 S).2.1 + ω ^ nx (1 + (v3 X).2.1) (v3 S).1 (v3 X).2.2, 0)
noncomputable def gv (X : F) := (v3 X).1
noncomputable def av (X : F) := (v3 X).2.1
noncomputable def bv (X : F) := (v3 X).2.2
theorem gv0 (S X) : gv (pt S 0 X) = gv S + ω ^ gv X := by simp [gv, v3]
theorem av0 (S X) : av (pt S 0 X) = av S := by simp [av, v3]
theorem bv0 (S X) : bv (pt S 0 X) = bv S + ω ^ gv X := by simp [bv, gv, v3]
theorem gv1 (S X k) : gv (pt S (k + 1) X) = nx (1 + av X) (gv S) (bv X) := by simp [gv, av, bv, v3]
theorem av1 (S X k) : av (pt S (k + 1) X) = av S + ω ^ gv (pt S (k + 1) X) := by simp [gv, av, v3]
theorem bv1 (S X k) : bv (pt S (k + 1) X) = 0 := by simp [bv, v3]
theorem gn : gv nil = 0 := rfl
theorem an : av nil = 0 := rfl
theorem bn : bv nil = 0 := rfl
theorem bv_le : ∀ X, bv X ≤ gv X
  | nil => le_rfl
  | pt S 0 X => by rw [gv0, bv0]; exact add_le_add_left (bv_le S) _
  | pt S (k + 1) X => by rw [bv1]; exact zero_le
theorem clo {q : Ordinal.{0}} (hq : ω ^ q = q) : ∀ X, av X < q → (bv X < q → gv X < q) ∧ (bv X ≤ q → gv X ≤ q)
  | nil => fun _ => ⟨fun h => h, fun _ => zero_le⟩
  | pt S 0 X => by
    rw [av0, bv0, gv0]
    intro h
    have ih := clo hq S h
    refine ⟨fun h => add_lt hq (ih.1 (le_self_add.trans_lt h)) (le_add_self.trans_lt h), fun h => ?_⟩
    have hs : gv S < q := ih.1 ((lt_add_of_pos_right _ (op _)).trans_le h)
    rcases (le_add_self.trans h).lt_or_eq with l | l
    · exact (add_lt hq hs l).le
    · rw [l]; conv_lhs => rw [← hq]
      rw [add_of_omega0_opow_le (by rwa [hq]) le_rfl, hq]
  | pt S (k + 1) X => by
    rw [av1]
    intro h
    have l : gv (pt S (k + 1) X) < q := by
      have := le_add_self.trans_lt h
      conv_rhs at this => rw [← hq]
      exact (opow_lt_opow_iff_right one_lt_omega0).1 this
    exact ⟨fun _ => l, fun _ => l.le⟩
/-- X' is lower than X, on the ground and as contents. -/
def Lo (X' X : F) : Prop := gv X' < gv X ∧ (av X' < av X ∨ av X' = av X ∧ bv X' < bv X)
theorem gv1_lt {X' X} (h : Lo X' X) (P) : gv (pt P 1 X') < gv (pt P 1 X) := by
  rw [gv1, gv1]
  rcases h.2 with q | ⟨q, q'⟩
  · have : gv X ≤ nx (1 + av X) (gv P) (bv X) := (clo (nx_fix (zero_lt_one.trans_le le_self_add)) X (lt_nx' _ _ _)).2 (le_nx _ _ _)
    exact nx_lt ((add_lt_add_iff_left _).2 q) (lt_nx _ _ _) (((bv_le X').trans_lt h.1).trans_le this)
  · rw [q]; exact nx_mono q'
theorem Lo.pt {X' X k} (h : Lo X' X) (P) (hk : k ≤ 1) : Lo (pt P k X') (pt P k X) := by
  have pw : ∀ {x y : Ordinal.{0}}, x < y → ∀ z : Ordinal.{0}, z + ω ^ x < z + ω ^ y := fun h z => (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 h)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨by rw [gv0, gv0]; exact pw h.1 _, .inr ⟨by rw [av0, av0], by rw [bv0, bv0]; exact pw h.1 _⟩⟩
  · have := gv1_lt h P
    exact ⟨this, .inl (by rw [av1, av1]; exact pw this _)⟩
theorem Lo.plug {X' X} (h : Lo X' X) : ∀ C : Ctx, (∀ f ∈ C, f.2 ≤ 1) → Lo (plug C X') (plug C X)
  | [], _ => h
  | f :: C, hC => (h.pt f.1 (hC f List.mem_cons_self)).plug C fun g hg => hC g (List.mem_cons_of_mem _ hg)
theorem lo_leaf (S k X) : Lo S (pt S k X) := by
  cases k with
  | zero => exact ⟨by rw [gv0]; exact lt_add_of_pos_right _ (op _), .inr ⟨(av0 _ _).symm, by rw [bv0]; exact lt_add_of_pos_right _ (op _)⟩⟩
  | succ k => exact ⟨by rw [gv1]; exact lt_nx _ _ _, .inl (by rw [av1]; exact lt_add_of_pos_right _ (op _))⟩
theorem lo_rep (P S n) {j} (hj : j ≤ 1) : Lo (rep P j S n) (pt P j (pt S 0 nil)) := by
  have ab : ∀ {x y z : Ordinal.{0}}, y < z → ∀ δ < ω ^ z, x + δ + ω ^ y < x + ω ^ z := fun {x y z} h δ hδ => by
    rw [add_assoc]; exact (add_lt_add_iff_left _).2 (isPrincipal_add_omega0_opow _ hδ ((opow_lt_opow_iff_right one_lt_omega0).2 h))
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have l : gv S < gv (pt S 0 nil) := (lo_leaf S 0 nil).1
    suffices ∃ δ < ω ^ gv (pt S 0 nil), gv (rep P 0 S n) = gv P + δ ∧ bv (rep P 0 S n) = bv P + δ ∧ av (rep P 0 S n) = av P by
      obtain ⟨δ, h1, h2, h3, h4⟩ := this
      exact ⟨by rw [h2, gv0 P]; exact (add_lt_add_iff_left _).2 h1, .inr ⟨by rw [h4, av0], by rw [h3, bv0 P]; exact (add_lt_add_iff_left _).2 h1⟩⟩
    induction n with
    | zero => exact ⟨_, (opow_lt_opow_iff_right one_lt_omega0).2 l, gv0 _ _, bv0 _ _, av0 _ _⟩
    | succ n ih =>
      obtain ⟨δ, h1, h2, h3, h4⟩ := ih
      exact ⟨δ + ω ^ gv S, isPrincipal_add_omega0_opow _ h1 ((opow_lt_opow_iff_right one_lt_omega0).2 l),
        by rw [rep, gv0, h2, add_assoc], by rw [rep, bv0, h3, add_assoc], by rw [rep, av0, h4]⟩
  · have e : bv (pt S 0 nil) = bv S + 1 := by rw [bv0, gn, opow_zero]
    have l : bv S < bv (pt S 0 nil) := by rw [e]; exact lt_add_one _
    have e' : gv (pt P 1 (pt S 0 nil)) = nx (1 + av S) (gv P) (bv S + 1) := by rw [gv1, av0, e]
    suffices (∃ y < idx (1 + av S) (gv P) + ω ^ (bv S + 1), gv (rep P 1 S n) = veblen (1 + av S) y) ∧ ∃ δ < ω ^ gv (pt P 1 (pt S 0 nil)), av (rep P 1 S n) = av P + δ by
      obtain ⟨⟨y, h1, h2⟩, δ, h3, h4⟩ := this
      exact ⟨by rw [h2, e']; exact veblen_lt_veblen_iff_right.2 h1, .inl (by rw [h4, av1 P (pt S 0 nil)]; exact (add_lt_add_iff_left _).2 h3)⟩
    have big : ∀ y < idx (1 + av S) (gv P) + ω ^ (bv S + 1), veblen (1 + av S) y < gv (pt P 1 (pt S 0 nil)) := fun y h => by rw [e']; exact veblen_lt_veblen_iff_right.2 h
    have h0 : idx (1 + av S) (gv P) + ω ^ bv S < idx (1 + av S) (gv P) + ω ^ (bv S + 1) :=
      (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _))
    induction n with
    | zero => exact ⟨⟨_, h0, gv1 _ _ _⟩, _, (opow_lt_opow_iff_right one_lt_omega0).2 (by have := big _ h0; rwa [show veblen (1 + av S) (idx (1 + av S) (gv P) + ω ^ bv S) = gv (pt P 1 S) from (gv1 _ _ _).symm] at this), av1 _ _ _⟩
    | succ n ih =>
      obtain ⟨⟨y, h1, h2⟩, δ, h3, h4⟩ := ih
      have hy : y + ω ^ bv S < idx (1 + av S) (gv P) + ω ^ (bv S + 1) := by
        rcases lt_or_ge y (idx (1 + av S) (gv P)) with q | q
        · exact (add_le_add_left q.le _).trans_lt h0
        · obtain ⟨d, rfl⟩ := exists_add_of_le q
          exact ab (lt_add_one _) d (lt_of_add_lt_add_left h1)
      have hg : gv (rep P 1 S (n + 1)) = veblen (1 + av S) (y + ω ^ bv S) := by rw [rep, gv1, h2, nx, idx_veblen]
      refine ⟨⟨_, hy, hg⟩, δ + ω ^ gv (rep P 1 S (n + 1)), isPrincipal_add_omega0_opow _ h3 ((opow_lt_opow_iff_right one_lt_omega0).2 (by rw [hg]; exact big _ hy)), ?_⟩
      rw [rep, av1, h4, add_assoc]
theorem lo_it (S n) : Lo (it S 0 [] n) (pt S 1 nil) := by
  have fx : ω ^ gv (pt S 1 nil) = gv (pt S 1 nil) := by rw [gv1]; exact nx_fix (zero_lt_one.trans_le le_self_add)
  suffices gv (it S 0 [] n) < gv (pt S 1 nil) ∧ av (it S 0 [] n) = av S from ⟨this.1, .inl (by rw [this.2, av1]; exact lt_add_of_pos_right _ (op _))⟩
  induction n with
  | zero => exact ⟨(lo_leaf S 1 nil).1, rfl⟩
  | succ n ih =>
    change gv (pt S 0 (it S 0 [] n)) < _ ∧ av (pt S 0 (it S 0 [] n)) = _
    rw [gv0, av0]; exact ⟨add_lt fx (lo_leaf S 1 nil).1 (pow_lt fx ih.1), rfl⟩
theorem lo_pass (P S n) : Lo (pt P 1 (it S 0 [(P, 1)] n)) (pt P 1 (pt S 1 nil)) := by
  set v := gv (pt P 1 (pt S 1 nil)) with hv
  have ev : v = nx (1 + av (pt S 1 nil)) (gv P) 0 := by rw [hv, gv1, bv1]
  have fx : ω ^ v = v := by rw [ev]; exact nx_fix (zero_lt_one.trans_le le_self_add)
  have aS : av S < av (pt S 1 nil) := by rw [av1]; exact lt_add_of_pos_right _ (op _)
  have bS : bv S < v := by
    refine (bv_le S).trans_lt ((lo_leaf S 1 nil).1.trans ?_)
    refine lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans ?_) (ev ▸ lt_nx' (av (pt S 1 nil)) (gv P) 0)
    rw [av1]; exact le_add_self
  have key : ∀ n, gv (pt P 1 (it S 0 [(P, 1)] n)) < v := fun n => by
    have go : ∀ X, av X = av S → bv X < v → gv (pt P 1 X) < v := fun X h1 h2 => by
      rw [gv1, h1, ev]
      exact nx_lt ((add_lt_add_iff_left _).2 aS) (lt_nx _ _ _) (ev ▸ h2)
    induction n with
    | zero => exact go _ rfl bS
    | succ n ih =>
      refine go (pt S 0 (pt P 1 (it S 0 [(P, 1)] n))) (av0 _ _) ?_
      rw [bv0]; exact add_lt fx bS (pow_lt fx ih)
  exact ⟨key n, .inl (by rw [av1, av1]; exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (key n)))⟩

variable {m : ℕ → ℕ∞} (h1 : m 1 = 1)
include h1
theorem lo_step {w v} (h : Step (Bd m) w v) (hw : Kd 1 w) : Lo v w ∧ Kd 1 v := by
  cases h with
  | top S => exact ⟨lo_leaf _ _ _, hw.1⟩
  | zero P j B S n =>
    obtain ⟨hC, kS⟩ := RoadFootRankNest.kd_plug.1 hw
    obtain ⟨kP, kj⟩ := hC _ List.mem_cons_self
    refine ⟨(lo_rep P S n kj).plug B fun f hf => (hC f (List.mem_cons_of_mem _ hf)).2, RoadFootRankNest.kd_step (.zero P j B S n) hw⟩
  | go A B S i n h =>
    obtain ⟨hC, kS, ki, _⟩ := RoadFootRankNest.kd_plug.1 hw
    obtain rfl : i = 0 := by omega
    obtain ⟨g1, g2, g3⟩ := h
    rw [zero_add] at g1 g2 g3
    rw [h1] at g2 g3
    have kv : Kd 1 (plug (A ++ B) (it S 0 A n)) := by
      refine RoadFootRankNest.kd_plug.2 ⟨hC, ?_⟩
      induction n with
      | zero => exact kS
      | succ n ih => exact ⟨kS, Nat.zero_le _, RoadFootRankNest.kd_plug.2 ⟨fun f hf => hC f (List.mem_append_left _ hf), ih⟩⟩
    refine ⟨?_, kv⟩
    match A, g1, g2, g3, hC with
    | [], _, _, _, hC => exact (lo_it S n).plug B fun f hf => (hC f hf).2
    | [(P, k)], g1, _, _, hC =>
      have k1 : k = 1 := le_antisymm (hC (P, k) (by simp)).2 (g1 (P, k) (by simp))
      subst k1
      exact (lo_pass P S n).plug B fun f hf => (hC f (by simp [hf])).2
    | f :: f' :: A, _, g2, _, _ => 
      exfalso
      have : (((f :: f' :: A).length : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by simpa using g2
      have := Nat.cast_le.1 this
      simp at this
theorem rank_le {w} (a : Acc (Dn (Bd m)) w) (hw : Kd 1 w) : a.rank ≤ gv w := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (lo_step h1 s hw).2).trans_lt (lo_step h1 s hw).1.1)
omit h1 in
theorem lt_gamma : ∀ X, gv X < Γ₀ ∧ av X < Γ₀ ∧ bv X < Γ₀ := by
  have fx : ω ^ Γ₀ = Γ₀ := by
    have := veblen_veblen_of_lt (gamma_pos (o := 0)) 0
    rwa [veblen_gamma_zero, veblen_zero_apply] at this
  have vb : ∀ {a x : Ordinal.{0}}, a < Γ₀ → x < Γ₀ → veblen a x < Γ₀ := fun {a x} ha hx => by
    have : veblen a Γ₀ = Γ₀ := by conv_lhs => rw [← veblen_gamma_zero 0]
                                  rw [veblen_veblen_of_lt ha, veblen_gamma_zero]
    rw [← this]; exact veblen_lt_veblen_iff_right.2 hx
  have one : (1 : Ordinal.{0}) < Γ₀ := by exact_mod_cast natCast_lt_gamma (o := 0) 1
  intro X
  induction X with
  | nil => exact ⟨gamma_pos, gamma_pos, gamma_pos⟩
  | pt S k X i1 i2 =>
    cases k with
    | zero => rw [gv0, av0, bv0]; exact ⟨add_lt fx i1.1 (pow_lt fx i2.1), i1.2.1, add_lt fx i1.2.2 (pow_lt fx i2.1)⟩
    | succ k =>
      have : gv (pt S (k + 1) X) < Γ₀ := by
        rw [gv1]; exact vb (add_lt fx one i2.2.1) (add_lt fx ((idx_le _ _).trans_lt i1.1) (pow_lt fx i2.2.2))
      rw [av1, bv1]; exact ⟨this, add_lt fx i1.2.1 (pow_lt fx this), gamma_pos⟩
omit h1 in
theorem start_step1 {v} (h : Step (Bd m) (start 1) v) : ∃ k, v = pt nil 0 (it nil 1 [] k) := by
  generalize e : start 1 = Y at h
  change plug [(nil, 0)] (pt nil 2 nil) = Y at e
  cases h with
  | top S => have := (uniq (D' := []) e).1; cases this
  | zero P j B S n => have := (uniq e).2.2; omega
  | go A B S i n h =>
    obtain ⟨e1, rfl, e2⟩ := uniq e
    obtain rfl : i = 1 := by omega
    cases A with
    | nil => cases e1; exact ⟨n, rfl⟩
    | cons f A =>
      obtain ⟨rfl, _⟩ := List.cons.inj e1
      have := h.1 (nil, 0) (by simp); simp at this
omit h1 in
theorem start_go (k : ℕ) : Step (Bd m) (start 1) (pt nil 0 (it nil 1 [] k)) :=
  .go [] [(nil, 0)] nil 1 k ⟨by simp, by simp, fun f B' e h => by cases e; simp at h⟩
/-- **The bound 1 on the kind 1, whatever the others are: the word 0 3 has at most the size Γ₀.** -/
theorem start_le : (ends_bd m (start 1)).rank ≤ Γ₀ := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_step1 s
  have hk : ∀ k, Kd 1 (it nil 1 [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  exact Order.succ_le_of_lt ((rank_le h1 (w := pt nil 0 (it nil 1 [] k)) _ ⟨trivial, Nat.zero_le _, hk k⟩).trans_lt (lt_gamma _).1)
end LogicUnity.CrossRepo.RoadFootBoundOne
