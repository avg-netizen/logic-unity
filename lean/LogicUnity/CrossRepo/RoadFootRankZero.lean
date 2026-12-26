import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal
import LogicUnity.CrossRepo.RoadFootTwoAll

/-!
# Bound 0: the rank of the word 0 N is exactly φ_{N-1}(0)

A general system, one row of letters, changed at the end only, as in `RoadFootReachMono`. Here every leaf stops at its parent.

* `val`: a value for every forest, with Veblen's functions: a point of kind 0 adds ω^x, a point of kind `k ≥ 1` goes ω^x critical
  numbers of φ_k further on, x the value of the contents. `val_lt`: it falls along every call.
* `more`: what a point adds to the rank of all that stands before it, from below.
* `rank_start`: **the word 0 N, N = n + 2, has rank φ_{n+1}(0)**: ε₀ for 0 2, φ₂(0) for 0 3, and so on.
-/

namespace LogicUnity.CrossRepo.RoadFootRankZero
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds Relation Ordinal

/-- Every leaf stops at its parent. -/
abbrev Z : ℕ → Ctx → Ctx → Prop := Bd fun _ => 0
theorem z_iff {i A B} : Z i A B ↔ A = [] := by
  constructor
  · intro h; simpa using h.2.1
  · rintro rfl; exact ⟨by simp, by simp, by simp⟩
theorem z_max : Z = Max ∅ := by
  ext i A B; exact bd_max (fun _ _ => rfl) (fun i h => absurd h (Set.notMem_empty i)) i A B

/-! ## Values -/
section up
/-- The number of the first critical number from `a` on. -/
noncomputable def idx (k a : Ordinal.{0}) : Ordinal.{0} := sInf {i | a ≤ veblen k i}
theorem le_idx (k a) : a ≤ veblen k (idx k a) := csInf_mem (s := {i | a ≤ veblen k i}) ⟨a, right_le_veblen k a⟩
theorem idx_le (k a) : idx k a ≤ a := csInf_le' (right_le_veblen k a)
theorem idx_veblen (k i) : idx k (veblen k i) = i :=
  le_antisymm (csInf_le' (show veblen k i ≤ veblen k i from le_rfl)) (veblen_le_veblen_iff_right.1 (le_idx k _))
/-- What a point of kind `k` with contents of value `x` makes of `a`. -/
noncomputable def g (k : ℕ) (a x : Ordinal.{0}) : Ordinal.{0} := if k = 0 then a + ω ^ x else veblen k (idx k a + ω ^ x)
theorem op (x : Ordinal.{0}) : 0 < ω ^ x := opow_pos _ omega0_pos
theorem g_mono {k a x y} (h : x < y) : g k a x < g k a y := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h
  unfold g; split_ifs
  · gcongr
  · exact veblen_lt_veblen_iff_right.2 (by gcongr)
theorem g_gt (k a x) : a < g k a x := by
  unfold g; split_ifs
  · exact lt_add_of_pos_right _ (op x)
  · exact (le_idx k a).trans_lt (veblen_lt_veblen_iff_right.2 (lt_add_of_pos_right _ (op x)))
noncomputable def val : F → Ordinal.{0} | nil => 0 | pt P k X => g k (val P) (val X)
theorem val_plug {X Y} (h : val X < val Y) (C : Ctx) : val (plug C X) < val (plug C Y) := by
  induction C generalizing X Y with
  | nil => exact h
  | cons f C ih => exact ih (g_mono h)
theorem val_leaf (S) : val (pt S 0 nil) = val S + 1 := by simp [val, g]
theorem val_rep (P k S n) : val (rep P k S n) < g k (val P) (val S + 1) := by
  have l : ∀ n : ℕ, ω ^ val S * ((n + 1 : ℕ) : Ordinal.{0}) < ω ^ (val S + 1) := fun n => by
    rw [opow_add_one]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (op _)
  have s : ∀ (a : Ordinal.{0}) (n : ℕ), a + ω ^ val S * ((n + 1 : ℕ) : Ordinal.{0}) + ω ^ val S = a + ω ^ val S * ((n + 1 + 1 : ℕ) : Ordinal.{0}) :=
    fun a n => by rw [add_assoc, Nat.cast_succ (n + 1), mul_add_one]
  by_cases hk : k = 0
  · subst hk
    have : ∀ n, val (rep P 0 S n) = val P + ω ^ val S * ((n + 1 : ℕ) : Ordinal.{0}) := fun n => by
      induction n with
      | zero => simp [rep, val, g]
      | succ n ih => rw [← s, ← ih]; simp [rep, val, g]
    rw [this, g, if_pos rfl]; have := l n; gcongr
  · have : ∀ n, val (rep P k S n) = veblen k (idx k (val P) + ω ^ val S * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simp [rep, val, g, hk]
      | succ n ih => rw [← s, rep, val, ih, g, if_neg hk, idx_veblen]
    rw [this, g, if_neg hk]; exact veblen_lt_veblen_iff_right.2 (by have := l n; gcongr)
/-- A critical number of φ_i is closed under points of kind `i`. -/
theorem g_closed {i : ℕ} {G a x : Ordinal.{0}} (hG : veblen i G = G) (ha : a < G) (hx : x < G) : g i a x < G := by
  have h0 : ω ^ G = G := by have := veblen_eq_self_of_le (zero_le (a := (i : Ordinal.{0}))) hG; rwa [veblen_zero_apply] at this
  have h1 : ∀ b < G, b + ω ^ x < G := fun b hb => by
    have := isPrincipal_add_omega0_opow G
    rw [h0] at this
    exact this hb (by rw [← h0]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx)
  unfold g; split_ifs
  · exact h1 a ha
  · rw [← hG]; exact veblen_lt_veblen_iff_right.2 (h1 _ ((idx_le _ _).trans_lt ha))
theorem val_it {i : ℕ} {G : Ordinal.{0}} (hG : veblen i G = G) {S} (h : val S < G) (n) : val (it S i [] n) < G := by
  induction n with
  | zero => exact h
  | succ n ih => exact g_closed hG h ih
theorem crit (i : ℕ) (a) : veblen i (veblen (i + 1 : ℕ) a) = veblen (i + 1 : ℕ) a :=
  veblen_veblen_of_lt (by exact_mod_cast Nat.lt_succ_self i) a
/-- **The value falls along every call.** -/
theorem val_lt {w v} (h : Step Z w v) : val v < val w := by
  cases h with
  | top => rw [val_leaf]; exact lt_add_one _
  | zero P j B S k => exact val_plug (X := rep P j S k) (Y := pt P j (pt S 0 nil)) (by rw [val, val_leaf]; exact val_rep P j S k) B
  | go A B S i k h =>
    obtain rfl := z_iff.1 h
    refine val_plug ?_ _
    have e : val (pt S (i + 1) nil) = veblen (i + 1 : ℕ) (idx (i + 1 : ℕ) (val S) + 1) := by simp [val, g]
    exact val_it (by change veblen i (val (pt S (i + 1) nil)) = val (pt S (i + 1) nil); rw [e]; exact crit i _) (g_gt _ _ _) k
end up

noncomputable def R (w : F) : Ordinal.{0} := (ends_bd (fun _ => 0) w).rank
theorem R_lt {w v} (h : Step Z w v) : R v < R w := Acc.rank_lt_of_rel (ends_bd _ w) (r := Dn Z) h
theorem R_le {w a} (h : ∀ v, Step Z w v → R v < a) : R w ≤ a := by
  unfold R; rw [Acc.rank_eq]
  exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (h v s)
theorem lt_R {w a} (h : a < R w) : ∃ v, Step Z w v ∧ a ≤ R v := by
  by_contra c; push Not at c
  exact absurd (R_le c) (not_le.2 h)
theorem ind {p : F → Prop} (h : ∀ w, (∀ v, R v < R w → p v) → p w) (w) : p w := (InvImage.wf R wellFounded_lt).induction w h
theorem R_val (w) : R w ≤ val w := by
  induction w using ind with
  | h w ih => exact R_le fun v s => (ih v (R_lt s)).trans_lt (val_lt s)

/-! ## From below -/
section low
theorem R_trans {w v} (h : TransGen (Step Z) w v) : R v < R w := by
  induction h with
  | single h => exact R_lt h
  | tail _ h ih => exact (R_lt h).trans ih
theorem R_era (C S k X) : R (plug C S) < R (plug C (pt S k X)) := by
  have h : TransGen (Step (Max ∅)) (plug C (pt S k X)) (plug C S) := TransGen.tail' (era' C S k X) (rem C S k)
  rw [← z_max] at h; exact R_trans h
theorem lift {X X'} (h : Step Z X X') (P k) : Step Z (pt P k X) (pt P k X') := by
  cases h with
  | top => exact .zero P k [] X' 0
  | zero P' j B S n => simpa [plug_app, plug] using Step.zero (Ok := Z) P' j (B ++ [(P, k)]) S n
  | go A B S i n h =>
    obtain rfl := z_iff.1 h
    simpa [plug_app, plug] using Step.go (Ok := Z) [] (B ++ [(P, k)]) S i n (z_iff.2 rfl)
theorem R_nil : R nil = 0 := by
  refine le_antisymm (R_le fun v s => ?_) zero_le
  generalize e : F.nil = X at s
  cases s with
  | top => cases e
  | zero P j B S k => exact absurd e nil_ne
  | go A B S i k h => exact absurd e nil_ne
theorem it_lt (S i k) : ∀ C, R (plug C (it S i [] k)) < R (plug C (it S i [] (k + 1))) := by
  induction k with
  | zero => exact fun C => R_era C S i S
  | succ k ih => exact fun C => ih ((S, i) :: C)
/-- Every forest is empty, ends with a leaf of kind 0 at the bottom, or has a limit as its rank. -/
theorem three (X) : X = nil ∨ (∃ S, X = pt S 0 nil) ∨ (0 < R X ∧ ∀ i < R X, ∃ X', Step Z X X' ∧ i < R X') := by
  cases X with
  | nil => exact .inl rfl
  | pt S0 k0 X0 =>
  have pos : 0 < R (pt S0 k0 X0) := zero_le.trans_lt (R_era [] S0 k0 X0)
  generalize pt S0 k0 X0 = X at pos ⊢
  by_cases h : ∃ S, X = pt S 0 nil
  · exact .inr (.inl h)
  refine .inr (.inr ⟨pos, fun i hi => ?_⟩)
  obtain ⟨X', s, l⟩ := lt_R hi
  suffices ∃ X'', Step Z X X'' ∧ R X' < R X'' from this.imp fun _ h => ⟨h.1, l.trans_lt h.2⟩
  cases s with
  | top S => exact absurd ⟨_, rfl⟩ h
  | zero P j B S k => exact ⟨_, .zero P j B S (k + 1), R_era B (rep P j S k) j S⟩
  | go A B S i k q =>
    refine ⟨_, .go A B S i (k + 1) q, ?_⟩
    obtain rfl := z_iff.1 q
    exact it_lt S i k _
/-- **What a point adds.** `f` counts along what stands before the point; one leaf goes one step further. -/
theorem more {k : ℕ} {f : Ordinal.{0} → Ordinal.{0}} {a} (h0 : ∀ P j, a ≤ R P → (∀ i < j, f i ≤ R P) → f j ≤ R (pt P k nil)) (X) :
    ∀ P j, a ≤ R P → (∀ i < j, f i ≤ R P) → ∀ i < j + ω ^ R X, f i ≤ R (pt P k X) := by
  induction X using ind with
  | h X ih =>
    intro P j ha hj i hi
    rcases lt_or_ge i j with l | l
    · exact (hj i l).trans (R_era [] P k X).le
    obtain ⟨d, rfl⟩ := exists_add_of_le l
    have hd : d < ω ^ R X := lt_of_add_lt_add_left hi
    rcases three X with rfl | ⟨S, rfl⟩ | h
    · rw [R_nil, opow_zero, Order.lt_one_iff] at hd
      rw [hd, add_zero]; exact h0 P j ha hj
    · have s : Step Z (pt S 0 nil) S := .top S
      have e : R (pt S 0 nil) ≤ R S + 1 := R_le fun v h => by
        have : v = S := by
          generalize e : pt S 0 nil = Y at h
          cases h with
          | top => cases e; rfl
          | zero P j B S' k =>
            rcases plug_split e with ⟨h, _⟩ | ⟨C', h, e'⟩
            · cases h
            · cases C' with
              | nil => cases e'
              | cons f C' => exact absurd e' nil_ne
          | go A B S' i k h' =>
            obtain rfl := z_iff.1 h'
            rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', _, e'⟩
            · cases e'
            · exact absurd e' nil_ne
        rw [this]; exact lt_add_one _
      have hd := hd.trans_le (opow_le_opow_right omega0_pos e)
      rw [opow_add_one] at hd
      obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hd
      obtain ⟨n, rfl⟩ := lt_omega0.1 hn
      have up : ∀ n, R P ≤ R (rep P k S n) := fun n => by
        induction n with
        | zero => exact (R_era [] P k S).le
        | succ n ihn => exact ihn.trans (R_era [] _ k S).le
      have run : ∀ n : ℕ, ∀ i < j + ω ^ R S * ((n + 1 : ℕ) : Ordinal.{0}), f i ≤ R (rep P k S n) := fun n => by
        induction n with
        | zero => simpa [rep] using ih S (R_lt s) P j ha hj
        | succ n ihn =>
          rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]
          exact ih S (R_lt s) _ _ (ha.trans (up n)) ihn
      refine (run n _ ?_).trans (R_lt (.zero P k [] S n)).le
      refine add_lt_add_right (hd.trans_le ?_) _
      gcongr; exact Nat.le_succ n
    · obtain ⟨l0, h⟩ := h
      have lim : Order.IsSuccLimit (R X) := by
        rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨l0.ne', fun i hi => ?_⟩
        obtain ⟨X', s, l⟩ := h i hi
        exact (Order.succ_le_of_lt l).trans_lt (R_lt s)
      obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 hd
      obtain ⟨X', s, l⟩ := h c hc
      refine (ih X' (R_lt s) P j ha hj _ (add_lt_add_right (hd.trans_le (opow_le_opow_right omega0_pos l.le)) _)).trans (R_lt (lift s P k)).le

theorem add_le' {a b c : Ordinal.{0}} (h0 : a ≤ c) (h : ∀ i < b, a + i + 1 ≤ c) : a + b ≤ c := by
  by_contra q
  obtain ⟨d, rfl⟩ := exists_add_of_le h0
  have := h d (lt_of_add_lt_add_left (not_le.1 q))
  exact absurd (lt_add_one (a + d)) (not_lt.2 this)
/-- A point of kind 0 adds at least ω^x. -/
theorem more0 (P X) : R P + ω ^ R X ≤ R (pt P 0 X) :=
  add_le' (R_era [] P 0 X).le fun i hi => more (a := R P) (f := fun i => R P + i + 1)
    (fun Q _ h h' => Order.add_one_le_of_lt ((add_le' h h').trans_lt (R_era [] Q 0 nil))) X P 0 le_rfl
    (fun i hi => absurd hi (by simp)) i (by simpa using hi)
/-- A leaf of kind `k + 1` reaches the next critical number of φ_k. -/
theorem nil_succ {k : ℕ} (h : ∀ P X, veblen k (R X) ≤ R (pt P k X)) (P j) (hj : ∀ i < j, veblen (k + 1 : ℕ) i ≤ R P) :
    veblen (k + 1 : ℕ) j ≤ R (pt P (k + 1) nil) := by
  set r := R (pt P (k + 1) nil) with hr
  have st : ∀ n, Step Z (pt P (k + 1) nil) (it P k [] n) := fun n => .go [] [] P k n (z_iff.2 rfl)
  have cl : ∀ y < r, ∃ n, y ≤ R (it P k [] n) := fun y hy => by
    obtain ⟨v, s, l⟩ := lt_R hy
    suffices ∃ n, v = it P k [] n by obtain ⟨n, rfl⟩ := this; exact ⟨n, l⟩
    generalize e : pt P (k + 1) nil = Y at s
    cases s with
    | top => cases e
    | zero P' j B S' n =>
      rcases plug_split e with ⟨h, _⟩ | ⟨C', h, e'⟩
      · cases h
      · cases C' with
        | nil => cases e'
        | cons f C' => exact absurd e' nil_ne
    | go A B S' i n h' =>
      obtain rfl := z_iff.1 h'
      rcases plug_split e with ⟨h1, e'⟩ | ⟨C', _, e'⟩
      · cases e'
        obtain rfl : B = [] := by simpa using h1
        exact ⟨n, rfl⟩
      · exact absurd e' nil_ne
  have big : ∀ y < r, veblen k y < r := fun y hy => by
    obtain ⟨n, l⟩ := cl y hy
    exact ((veblen_le_veblen_iff_right.2 l).trans (h P (it P k [] n))).trans_lt (R_lt (st (n + 1)))
  have r0 : 0 < r := zero_le.trans_lt (R_era [] P (k + 1) nil)
  have rP : R P < r := R_era [] P (k + 1) nil
  have lim : Order.IsSuccLimit r := by
    rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨r0.ne', fun y hy => ?_⟩
    obtain ⟨n, l⟩ := cl y hy
    exact (Order.succ_le_of_lt (l.trans_lt (it_lt P k n []))).trans_lt (R_lt (st (n + 1)))
  have fix : veblen k r = r := le_antisymm
    (((isNormal_veblen k).le_iff_forall_le lim).2 fun y hy => (big y hy).le) (right_le_veblen _ _)
  have mem : r ∈ Set.range (veblen (k + 1 : ℕ)) := (mem_range_veblen (by exact_mod_cast Nat.succ_ne_zero k)).2 fun b hb =>
    veblen_eq_self_of_le (Order.lt_add_one_iff.1 (by exact_mod_cast hb)) fix
  obtain ⟨x, hx⟩ := mem
  rw [← hx]
  refine veblen_le_veblen_iff_right.2 (not_lt.1 fun c => ?_)
  exact absurd (hj x c) (not_le.2 (by rw [hx]; exact rP))
theorem crit_le (k : ℕ) : ∀ P X, veblen k (R X) ≤ R (pt P k X) := by
  induction k with
  | zero => intro P X; rw [Nat.cast_zero, veblen_zero_apply]; exact le_add_self.trans (more0 P X)
  | succ k ih =>
    intro P X
    have h := more (k := k + 1) (f := veblen (k + 1 : ℕ)) (a := 0) (fun P j _ hj => nil_succ ih P j hj) X P 0 zero_le
      fun i hi => absurd hi (by simp)
    rw [zero_add] at h
    rcases (right_le_opow (R X) one_lt_omega0).lt_or_eq with l | e
    · exact h _ l
    · have lim : Order.IsSuccLimit (R X) := by
        rw [e]; exact isSuccLimit_opow_left isSuccLimit_omega0 fun q => absurd (e.trans (by rw [q, opow_zero])) (by rw [q]; exact zero_ne_one)
      exact ((isNormal_veblen _).le_iff_forall_le lim).2 fun y hy => h y (hy.trans_eq e)
end low

open RoadFootTwoAll (start start_step)
/-- **Every leaf stops at its parent: the word 0 N, N = n + 2, has rank φ_{n+1}(0).** -/
theorem rank_start (n : ℕ) : (ends_bd (fun _ => 0) (start n)).rank = veblen (n + 1 : ℕ) 0 := by
  have fx : ω ^ veblen (n + 1 : ℕ) (0 : Ordinal.{0}) = veblen (n + 1 : ℕ) 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) 0
  refine le_antisymm (R_le fun v s => ?_) ?_
  · suffices ∃ k, v = pt nil 0 (it nil n [] k) by
      obtain ⟨k, rfl⟩ := this
      refine (R_val _).trans_lt ?_
      have := val_it (S := nil) (crit n 0) veblen_pos k
      rw [val, g, if_pos rfl, ← fx]
      simpa [val] using this
    exact start_step (I := ∅) (z_max ▸ s) rfl
  · have h := nil_succ (crit_le n) nil 0 fun i hi => absurd hi (by simp)
    have := more0 nil (pt nil (n + 1) nil)
    rw [R_nil, zero_add] at this
    exact (h.trans (right_le_opow _ one_lt_omega0)).trans this
end LogicUnity.CrossRepo.RoadFootRankZero
