import LogicUnity.CrossRepo.RoadFootBoundOneUp

/-!
# Bound 1: the word 0 3 has exactly the size Γ₀

A general system, one row of letters, changed at the end only. **`start_eq`: if the kind 1 has the bound 1, the rank of 0 3 is Γ₀, whatever the
other bounds are.** The upper half is `RoadFootBoundOneUp`. The lower half:
* `Lv a b S`: a point of kind 1 with contents S goes ω^b places further among the values of φ_a, wherever it stands.
* `lv0`: a point of kind 0 with contents V in S adds ω^(rank of V) to b. `lv1`: a last leaf of kind 1 in S raises a by 1.
* `It t T`: a point of kind 1 with contents T, itself in a point of kind 1, raises a by ω^t. `it0`: a point of kind 0 in T adds to t.
* `pass`: a last leaf of kind 1 in T passes its point and stops at the outer one; if T without it has level a, the whole has level φ_(a+1)(0).
* `Uk`: so the words `Uk k` have levels e_0, e_1, …, e_(k+1) ≥ φ_(e_k)(0), and 0 3 goes down to all of them.
-/

namespace LogicUnity.CrossRepo.RoadFootBoundOne
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal
open RoadFootRankLow (uniq lim_of)
open RoadFootTwoAll (start)

/-! ### Critical numbers -/
theorem crit {c r j : Ordinal.{0}} (hc : c ≠ 0) (r0 : 0 < r) (hs : ∀ y < r, ∃ z < r, y < z) (h : ∀ a < c, ∀ y < r, veblen a y < r)
    (hj : ∀ i < j, veblen c i < r) : veblen c j ≤ r := by
  have lim := lim_of r0 hs
  obtain ⟨x, hx⟩ : r ∈ Set.range (veblen c) := (mem_range_veblen hc).2 fun a ha =>
    le_antisymm (((isNormal_veblen a).le_iff_forall_le lim).2 fun y hy => (h a ha y hy).le) (right_le_veblen _ _)
  rw [← hx]
  refine veblen_le_veblen_iff_right.2 (not_lt.1 fun q => ?_)
  exact absurd (hj x q) (by rw [hx]; exact lt_irrefl _)

theorem succ_lt_v {a x y : Ordinal.{0}} (ha : 0 < a) (h : y < veblen a x) : y + 1 < veblen a x := by
  have e : ω ^ veblen a x = veblen a x := by rw [← veblen_zero_apply]; exact veblen_veblen_of_lt ha x
  refine add_lt e h ?_
  have := pow_lt e (veblen_pos (o := a) (a := x))
  rwa [opow_zero] at this

/-! ### Ranks -/
section rank
variable (m : ℕ → ℕ∞)
abbrev T : F → F → Prop := Step (Bd m)
noncomputable def R (w : F) : Ordinal.{0} := (ends_bd m w).rank
variable {m}
theorem R_lt {w v} (h : T m w v) : R m v < R m w := Acc.rank_lt_of_rel (ends_bd m w) (r := Dn (Bd m)) h
theorem R_le {w a} (h : ∀ v, T m w v → R m v < a) : R m w ≤ a := by
  unfold R; rw [Acc.rank_eq]; exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (h v s)
theorem lt_R {w a} (h : a < R m w) : ∃ v, T m w v ∧ a ≤ R m v := by
  by_contra c; push Not at c; exact absurd (R_le c) (not_le.2 h)
theorem ind {p : F → Prop} (h : ∀ w, (∀ v, R m v < R m w → p v) → p w) (w) : p w := (InvImage.wf (R m) wellFounded_lt).induction w h
theorem R_refl {w v} (h : ReflTransGen (T m) w v) : R m v ≤ R m w := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (R_lt h).le.trans ih
theorem R_era (C S k X) : R m (plug C S) < R m (plug C (pt S k X)) :=
  (R_lt (rem' (ex_bd m) C S k)).trans_le (R_refl (erase' (ex_bd m) C S k X))
theorem R_it (S i A n) : ∀ C, R m (plug C (it S i A n)) < R m (plug C (it S i A (n + 1))) := by
  induction n with
  | zero => exact fun C => R_era C S i _
  | succ n ih =>
    intro C
    have := ih (A ++ (S, i) :: C)
    simpa [plug_app, plug, it] using this
theorem lift0 {V V'} (h : T m V V') (P C) : T m (plug C (pt P 0 V)) (plug C (pt P 0 V')) := by
  have e : ∀ Z, plug C (pt P 0 Z) = plug ((P, 0) :: C) Z := fun _ => rfl
  rw [e, e]
  cases h with
  | top => exact .zero P 0 C V' 0
  | zero Q j B S k => rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ (P, 0) :: C) S k
  | go A B S i k h =>
    rw [← plug_app, ← plug_app, List.append_assoc]
    refine .go A (B ++ (P, 0) :: C) S i k ⟨h.1, h.2.1, fun f B' e hf => ?_⟩
    cases B with
    | nil => cases e; simp at hf
    | cons g B => cases e; exact h.2.2 _ _ rfl hf
theorem three (X) : X = nil ∨ (∃ S, X = pt S 0 nil) ∨ (0 < R m X ∧ ∀ i < R m X, ∃ X', T m X X' ∧ i < R m X') := by
  cases X with
  | nil => exact .inl rfl
  | pt S0 k0 X0 =>
  have pos : 0 < R m (pt S0 k0 X0) := zero_le.trans_lt (R_era [] S0 k0 X0)
  generalize pt S0 k0 X0 = X at pos ⊢
  by_cases h : ∃ S, X = pt S 0 nil
  · exact .inr (.inl h)
  refine .inr (.inr ⟨pos, fun i hi => ?_⟩)
  obtain ⟨X', s, l⟩ := lt_R hi
  suffices ∃ X'', T m X X'' ∧ R m X' < R m X'' from this.imp fun _ h => ⟨h.1, l.trans_lt h.2⟩
  cases s with
  | top S => exact absurd ⟨_, rfl⟩ h
  | zero P j B S k => exact ⟨_, .zero P j B S (k + 1), R_era B (rep P j S k) j S⟩
  | go A B S i k q => exact ⟨_, .go A B S i (k + 1) q, R_it S i A k _⟩
theorem R_leaf (S) : R m (pt S 0 nil) ≤ R m S + 1 := R_le fun v s => by
  suffices v = S by rw [this]; exact lt_add_one _
  generalize e : pt S 0 nil = Y at s
  change plug [] (pt S 0 nil) = Y at e
  cases s with
  | top => exact (uniq (D' := []) e).2.1.symm
  | zero P j B S' k => have := (uniq e).1; cases this
  | go A B S' i k h' => have := (uniq e).2.2; omega
theorem R_nil : R m nil = 0 := by
  refine le_antisymm (R_le fun v s => ?_) zero_le
  exfalso
  generalize e : F.nil = Y at s
  cases s with
  | top => cases e
  | zero P j B S k => exact RoadFootReachEnds.nil_ne e
  | go A B S i k h => exact RoadFootReachEnds.nil_ne e
theorem R_in (P V) : R m V ≤ R m (pt P 0 V) := by
  induction V using ind (m := m) with
  | h V ih => exact R_le fun V' s => (ih V' (R_lt s)).trans_lt (R_lt (lift0 s P []))
/-- A point of kind 0 adds at least ω^x. -/
theorem add0 (V) : ∀ P, R m P + ω ^ R m V ≤ R m (pt P 0 V) := by
  induction V using ind (m := m) with
  | h V ih =>
    intro P
    have key : ∀ i < ω ^ R m V, R m P + i < R m (pt P 0 V) := by
      intro i hi
      rcases three (m := m) V with rfl | ⟨S, rfl⟩ | ⟨h0, h⟩
      · rw [R_nil, opow_zero, Order.lt_one_iff] at hi
        rw [hi, add_zero]; exact R_era [] P 0 nil
      · have hi := hi.trans_le (opow_le_opow_right omega0_pos (R_leaf S))
        rw [opow_add_one] at hi
        obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hi
        obtain ⟨n, rfl⟩ := lt_omega0.1 hn
        have run : ∀ n : ℕ, R m P + ω ^ R m S * ((n + 1 : ℕ) : Ordinal.{0}) ≤ R m (rep P 0 S n) := fun n => by
          induction n with
          | zero => simpa [rep] using ih S (R_era [] S 0 nil) P
          | succ n ihn =>
            rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]
            exact (add_le_add_left ihn _).trans (ih S (R_era [] S 0 nil) _)
        refine lt_of_lt_of_le ?_ ((run n).trans (R_lt (.zero P 0 [] S n)).le)
        refine add_lt_add_right (hd.trans_le ?_) _
        gcongr; exact Nat.le_succ n
      · have lim : Order.IsSuccLimit (R m V) := lim_of h0 fun i hi => by
          obtain ⟨V', s, l⟩ := h i hi; exact ⟨_, R_lt s, l⟩
        obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 hi
        obtain ⟨V', s, l⟩ := h c hc
        refine lt_of_lt_of_le ?_ ((ih V' (R_lt s) P).trans (R_lt (lift0 s P [])).le)
        exact add_lt_add_right (hd.trans_le (opow_le_opow_right omega0_pos l.le)) _
    by_contra q
    obtain ⟨d, e⟩ := exists_add_of_le (R_era (m := m) [] P 0 V).le
    change R m (pt P 0 V) = R m P + d at e
    have := key d (lt_of_add_lt_add_left (e ▸ not_le.1 q))
    exact absurd this (by rw [e]; exact lt_irrefl _)

/-! ### Levels -/
variable (m) in
def Lv (a b : Ordinal.{0}) (S : F) : Prop := ∀ P j, (∀ i < j, veblen a i ≤ R m P) → ∀ i < j + ω ^ b, veblen a i ≤ R m (pt P 1 S)
theorem Lv.mono {a b b' S S'} (h : Lv m a b S) (hb : b' ≤ b) (hS : ∀ P, R m (pt P 1 S) ≤ R m (pt P 1 S')) : Lv m a b' S' :=
  fun P j hj i hi => (h P j hj i (hi.trans_le (add_le_add_right (opow_le_opow_right omega0_pos hb) j))).trans (hS P)
theorem Lv.lim {a b X} (lb : Order.IsSuccLimit b) (h : ∀ b' < b, ∃ X', Lv m a b' X' ∧ ∀ P, R m (pt P 1 X') ≤ R m (pt P 1 X)) : Lv m a b X := by
  intro P j hj i hi
  rcases lt_or_ge i j with q | q
  · exact (hj i q).trans (R_era [] P 1 X).le
  · obtain ⟨d, rfl⟩ := exists_add_of_le q
    obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lb).1 (lt_of_add_lt_add_left hi)
    obtain ⟨X', h1, h2⟩ := h c hc
    exact (h1 P j hj _ (add_lt_add_right hd j)).trans (h2 P)
theorem lim_pow (b r : Ordinal.{0}) (h : Order.IsSuccLimit r) : Order.IsSuccLimit (b + ω ^ r) :=
  isSuccLimit_add b (isSuccLimit_opow one_lt_omega0 h)
theorem lim_pow' (b r : Ordinal.{0}) : Order.IsSuccLimit (b + ω ^ (r + 1)) := by
  refine isSuccLimit_add b ?_
  rw [opow_add_one]; exact isSuccLimit_mul_right (op r) isSuccLimit_omega0
/-- Below b + ω^(r + 1). -/
theorem below' {b r c : Ordinal.{0}} (h : c < b + ω ^ (r + 1)) : ∃ n : ℕ, c ≤ b + ω ^ r * ((n + 1 : ℕ) : Ordinal.{0}) := by
  rcases lt_or_ge c b with q | q
  · exact ⟨0, q.le.trans le_self_add⟩
  · obtain ⟨d, rfl⟩ := exists_add_of_le q
    have h := lt_of_add_lt_add_left h
    rw [opow_add_one] at h
    obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 h
    obtain ⟨n, rfl⟩ := lt_omega0.1 hn
    refine ⟨n, add_le_add_right (hd.le.trans ?_) b⟩
    gcongr; exact Nat.le_succ n
/-- Below b + ω^r, r a limit. -/
theorem below {b r c : Ordinal.{0}} (hr : Order.IsSuccLimit r) (h : c < b + ω ^ r) : ∃ r' < r, c ≤ b + ω ^ r' := by
  rcases lt_or_ge c b with q | q
  · exact ⟨0, hr.bot_lt, q.le.trans le_self_add⟩
  · obtain ⟨d, rfl⟩ := exists_add_of_le q
    obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hr).1 (lt_of_add_lt_add_left h)
    exact ⟨c, hc, add_le_add_right hd.le b⟩
theorem lim3 {V} (h0 : 0 < R m V) (h : ∀ i < R m V, ∃ X', T m V X' ∧ i < R m X') : Order.IsSuccLimit (R m V) :=
  lim_of h0 fun i hi => by obtain ⟨V', s, l⟩ := h i hi; exact ⟨_, R_lt s, l⟩

/-- A family closed under three rules: what a point of kind 0 with contents V adds to it. -/
theorem add_item {Q : Ordinal.{0} → F → Prop} {st : F → F → Prop} 
    (hst : ∀ X X', (∀ C, T m (plug C X) (plug C X')) → st X X')
    (lim : ∀ b X, Order.IsSuccLimit b → (∀ b' < b, ∃ b'' ≥ b', ∃ X', st X X' ∧ Q b'' X') → Q b X)
    (nl : ∀ b S, Q b S → Q (b + 1) (pt S 0 nil)) (dn : ∀ b b' X, b' ≤ b → Q b X → Q b' X) (V) : ∀ b S, Q b S → Q (b + ω ^ R m V) (pt S 0 V) := by
  induction V using ind (m := m) with
  | h V ih =>
    intro b S hS
    rcases three (m := m) V with rfl | ⟨V1, rfl⟩ | ⟨h0, h⟩
    · rw [R_nil, opow_zero]; exact nl b S hS
    · refine dn (b + ω ^ (R m V1 + 1)) _ _ (add_le_add_right (opow_le_opow_right omega0_pos (R_leaf V1)) b) ?_
      have run : ∀ n : ℕ, Q (b + ω ^ R m V1 * ((n + 1 : ℕ) : Ordinal.{0})) (rep S 0 V1 n) := fun n => by
        induction n with
        | zero => simpa [rep] using ih V1 (R_era [] V1 0 nil) b S hS
        | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact ih V1 (R_era [] V1 0 nil) _ _ ihn
      refine lim _ _ (lim_pow' b _) fun b' hb => ?_
      obtain ⟨n, hn⟩ := below' hb
      exact ⟨_, hn, _, hst _ _ (fun C => .zero S 0 C V1 n), run n⟩
    · refine lim _ _ (lim_pow b _ (lim3 h0 h)) fun b' hb => ?_
      obtain ⟨r, hr, hn⟩ := below (lim3 h0 h) hb
      obtain ⟨V', s, l⟩ := h r hr
      exact ⟨_, hn.trans (add_le_add_right (opow_le_opow_right omega0_pos l.le) b), _, hst _ _ (lift0 s S), ih V' (R_lt s) b S hS⟩

/-- **A point of kind 0 in the contents.** -/
theorem lv0 {a b S} (h : Lv m a b S) (V) : Lv m a (b + ω ^ R m V) (pt S 0 V) := by
  refine add_item (Q := fun b X => Lv m a b X) (st := fun X X' => ∀ P, R m (pt P 1 X') ≤ R m (pt P 1 X))
    (fun X X' h P => (R_lt (h [(P, 1)])).le) (fun b X lb h => .lim lb fun b' hb => ?_) (fun b S h P j hj i hi => ?_) (fun b b' X hb h => h.mono hb fun _ => le_rfl) V b S h
  · obtain ⟨b'', h1, X', h2, h3⟩ := h b' hb
    exact ⟨X', h3.mono h1 fun _ => le_rfl, h2⟩
  · have run : ∀ n : ℕ, ∀ i < j + ω ^ b * ((n + 1 : ℕ) : Ordinal.{0}), veblen a i ≤ R m (rep P 1 S n) := fun n => by
      induction n with
      | zero => simpa [rep] using h P j hj
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact h _ _ ihn
    obtain ⟨n, hn⟩ := below' hi
    refine (run (n + 1) i (hn.trans_lt (add_lt_add_right ?_ j))).trans (R_lt (.zero P 1 [] S (n + 1))).le
    rw [Nat.cast_succ (n + 1), mul_add_one]; exact lt_add_of_pos_right _ (op b)
/-- Lower levels. -/
theorem Lv.anti {c c' b X} (h : Lv m c b X) (hc : c' ≤ c) : Lv m c' 0 X := by
  rcases hc.lt_or_eq with hc | rfl
  swap
  · exact h.mono zero_le fun _ => le_rfl
  intro P j hj i hi
  rw [opow_zero, Order.lt_add_one_iff] at hi
  have ne : {k | R m P < veblen c k}.Nonempty := ⟨R m P + 1, (lt_add_one _).trans_le (right_le_veblen _ _)⟩
  set k := sInf {k | R m P < veblen c k} with hk
  have h1 : R m P < veblen c k := csInf_mem ne
  have h2 := h P k (fun i hi => not_lt.1 fun q => absurd (csInf_le' q : k ≤ i) (not_le.2 hi)) k (lt_add_of_pos_right _ (op b))
  refine le_trans ?_ h2
  have e : veblen c' (veblen c k) = veblen c k := veblen_veblen_of_lt hc k
  rw [← e]
  refine veblen_le_veblen_iff_right.2 (hi.trans (not_lt.1 fun q => ?_))
  have := (hj _ q).trans_lt h1
  rw [e] at this; exact lt_irrefl _ this
theorem Lv.alim {c X} (lc : Order.IsSuccLimit c) (h : ∀ c' < c, ∃ X', Lv m c' 0 X' ∧ ∀ P, R m (pt P 1 X') ≤ R m (pt P 1 X)) : Lv m c 0 X := by
  intro P j hj i hi
  rw [opow_zero, Order.lt_add_one_iff] at hi
  refine (veblen_le_veblen_iff_right.2 hi).trans ?_
  have ne : {q | ∀ i < j, veblen c i < q}.Nonempty := ⟨veblen c j, fun i hi => veblen_lt_veblen_iff_right.2 hi⟩
  set q := sInf {q | ∀ i < j, veblen c i < q} with hq
  have q1 : ∀ i < j, veblen c i < q := csInf_mem ne
  have q2 : ∀ c' < c, veblen c' q ≤ R m (pt P 1 X) := fun c' hc => by
    obtain ⟨X', h1, h2⟩ := h c' hc
    refine (h1 P q (fun y hy => ?_) q (lt_add_of_pos_right _ (op 0))).trans (h2 P)
    have : ¬ ∀ i < j, veblen c i < y := fun k => absurd (csInf_le' k : q ≤ y) (not_le.2 hy)
    push Not at this
    obtain ⟨i, hi, k⟩ := this
    refine (veblen_le_veblen_iff_right.2 k).trans ?_
    rw [veblen_veblen_of_lt hc]; exact hj i hi
  set z := ⨆ c' : Set.Iio c, veblen c'.1 q with hz
  have z1 : ∀ c' < c, veblen c' q ≤ z := fun c' hc => Ordinal.le_iSup (fun c' : Set.Iio c => veblen c'.1 q) ⟨c', hc⟩
  have z2 : ∀ y < z, ∃ c' < c, y < veblen c' q := fun y hy => by
    obtain ⟨⟨c', hc⟩, h⟩ := Ordinal.lt_iSup_iff.1 hy; exact ⟨c', hc, h⟩
  have c0 : 0 < c := lc.bot_lt
  have cl : ∀ a < c, ∀ y < z, veblen a y < z := fun a ha y hy => by
    obtain ⟨c1, h1, l⟩ := z2 y hy
    have h2 : max c1 a + 1 < c := lc.succ_lt (max_lt h1 ha)
    refine lt_of_lt_of_le ?_ (z1 _ h2)
    have e : veblen a (veblen (max c1 a + 1) q) = veblen (max c1 a + 1) q := veblen_veblen_of_lt (Order.lt_add_one_iff.2 (le_max_right _ _)) q
    rw [← e]
    exact veblen_lt_veblen_iff_right.2 (l.trans_le (veblen_left_monotone q ((le_max_left _ _).trans le_self_add)))
  have qz : q ≤ z := (right_le_veblen 0 q).trans (z1 0 c0)
  have z0 : 0 < z := veblen_pos.trans_le (z1 0 c0)
  refine le_trans (crit c0.ne' z0 (fun y hy => ?_) cl fun i hi => (q1 i hi).trans_le qz) (Ordinal.iSup_le fun c' => q2 c'.1 c'.2)
  obtain ⟨c1, h1, l⟩ := z2 y hy
  have one : 1 < c := by simpa using lc.succ_lt c0
  exact ⟨y + 1, (succ_lt_v (zero_lt_one.trans_le (le_max_right c1 1)) (l.trans_le (veblen_left_monotone q (le_max_left c1 1)))).trans_le (z1 _ (max_lt h1 one)), lt_add_one _⟩

variable (m) in
/-- What a point of kind 1 in the contents does, if its own contents are T. -/
def It (t : Ordinal.{0}) (T : F) : Prop := ∀ S a b, Lv m a b S → Lv m (a + ω ^ t) 0 (pt S 1 T)
theorem It.dn {t t' T} (h : It m t T) (ht : t' ≤ t) : It m t' T := fun S a b hS =>
  (h S a b hS).anti (add_le_add_right (opow_le_opow_right omega0_pos ht) a)
theorem in1 (P S C) {X X'} (h : ReflTransGen (T m) (plug ((S, 1) :: (P, 1) :: C) X) (plug ((S, 1) :: (P, 1) :: C) X')) :
    R m (plug C (pt P 1 (pt S 1 X'))) ≤ R m (plug C (pt P 1 (pt S 1 X))) := R_refl h
theorem it0 {t T'} (h : It m t T') (V) : It m (t + ω ^ R m V) (pt T' 0 V) := by
  refine add_item (Q := fun t X => It m t X) (st := fun X X' => ∀ P S, R m (pt P 1 (pt S 1 X')) ≤ R m (pt P 1 (pt S 1 X)))
    (fun X X' h P S => (R_lt (h [(S, 1), (P, 1)])).le) (fun t X lt h S a b hS => ?_) (fun t T h S a b hS => ?_) (fun t t' X ht h => h.dn ht) V t T' h
  · refine .alim (lim_pow a t lt) fun c' hc => ?_
    obtain ⟨t', ht, l⟩ := below lt hc
    obtain ⟨t'', h1, X', h2, h3⟩ := h t' ht
    exact ⟨pt S 1 X', (h3 S a b hS).anti (l.trans (add_le_add_right (opow_le_opow_right omega0_pos h1) a)), fun P => h2 P S⟩
  · have run : ∀ n : ℕ, Lv m (a + ω ^ t * ((n + 1 : ℕ) : Ordinal.{0})) 0 (rep S 1 T n) := fun n => by
      induction n with
      | zero => simpa [rep] using h S a b hS
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact h _ _ _ ihn
    refine .alim (lim_pow' a t) fun c' hc => ?_
    obtain ⟨n, hn⟩ := below' hc
    exact ⟨_, (run n).anti hn, fun P => (R_lt (.zero S 1 [(P, 1)] T n)).le⟩

/-! ### Last leaves of kind 1 -/
theorem lv_nil : Lv m 1 0 nil := by
  intro P j hj i hi
  rw [opow_zero, Order.lt_add_one_iff] at hi
  refine (veblen_le_veblen_iff_right.2 hi).trans ?_
  have rP : R m P < R m (pt P 1 nil) := R_era [] P 1 nil
  have st : ∀ n, T m (pt P 1 nil) (it P 0 [] n) := fun n => .go [] [] P 0 n ⟨by simp, by simp, fun f B' e => by cases e⟩
  have cl : ∀ y < R m (pt P 1 nil), ∃ n, y ≤ R m (it P 0 [] n) := fun y hy => by
    obtain ⟨v, s, l⟩ := lt_R hy
    suffices ∃ n, v = it P 0 [] n by obtain ⟨n, rfl⟩ := this; exact ⟨n, l⟩
    generalize e : pt P 1 nil = Y at s
    change plug [] (pt P 1 nil) = Y at e
    cases s with
    | top => have := (uniq (D' := []) e).2.2; omega
    | zero P' j B S' n => have := (uniq e).2.2; omega
    | go A B S' i n h' =>
      obtain ⟨e1, rfl, e2⟩ := uniq e
      obtain rfl : i = 0 := by omega
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e1.symm
      exact ⟨n, rfl⟩
  refine crit one_ne_zero (zero_le.trans_lt rP) (fun y hy => ?_) (fun a ha y hy => ?_) fun i hi => (hj i hi).trans_lt rP
  · obtain ⟨n, l⟩ := cl y hy
    exact ⟨_, R_lt (st (n + 1)), l.trans_lt (R_it P 0 [] n [])⟩
  · obtain rfl : a = 0 := Order.lt_one_iff.1 ha
    obtain ⟨n, l⟩ := cl y hy
    rw [veblen_zero_apply]
    exact (((opow_le_opow_right omega0_pos l).trans le_add_self).trans (add0 (it P 0 [] n) P)).trans_lt (R_lt (st (n + 1)))
section one
variable (h1 : m 1 = 1)
include h1
theorem bd1 (S C) : Bd m 1 [(S, 1)] C := ⟨by simp, by rw [h1]; simp, fun _ _ _ _ => by rw [h1]; simp⟩
/-- **A last leaf of kind 1 passes the point and raises the level.** -/
theorem lv1 {a b S} (h : Lv m a b S) : Lv m (a + 1) 0 (pt S 1 nil) := by
  intro P j hj i hi
  rw [opow_zero, Order.lt_add_one_iff] at hi
  refine (veblen_le_veblen_iff_right.2 hi).trans ?_
  have rP : R m P < R m (pt P 1 (pt S 1 nil)) := R_era [] P 1 _
  have st : ∀ n, T m (pt P 1 (pt S 1 nil)) (pt P 1 (it S 0 [(P, 1)] n)) := fun n => .go [(P, 1)] [] S 0 n (bd1 h1 P [])
  have cl : ∀ y < R m (pt P 1 (pt S 1 nil)), ∃ n, y ≤ R m (pt P 1 (it S 0 [(P, 1)] n)) := fun y hy => by
    obtain ⟨v, s, l⟩ := lt_R hy
    suffices ∃ n, v = pt P 1 (it S 0 [(P, 1)] n) by obtain ⟨n, rfl⟩ := this; exact ⟨n, l⟩
    generalize e : pt P 1 (pt S 1 nil) = Y at s
    change plug [(P, 1)] (pt S 1 nil) = Y at e
    cases s with
    | top => have := (uniq (D' := []) e).2.2; omega
    | zero P' j B S' n => have := (uniq e).2.2; omega
    | go A B S' i n h' =>
      obtain ⟨e1, rfl, e2⟩ := uniq e
      obtain rfl : i = 0 := by omega
      cases A with
      | nil =>
        have := h'.2.2 (P, 1) [] e1.symm (by simp)
        rw [zero_add, h1] at this; simp at this
      | cons f A =>
        obtain ⟨rfl, e3⟩ := List.cons.inj e1
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e3.symm
        exact ⟨n, rfl⟩
  have up : ∀ n, R m (pt P 1 (it S 0 [(P, 1)] n)) < R m (pt P 1 (it S 0 [(P, 1)] (n + 1))) := fun n => R_it S 0 [(P, 1)] n [(P, 1)]
  refine crit (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' (zero_le.trans_lt rP) (fun y hy => ?_) (fun a' ha y hy => ?_) fun i hi => (hj i hi).trans_lt rP
  · obtain ⟨n, l⟩ := cl y hy
    exact ⟨_, R_lt (st (n + 1)), l.trans_lt (up n)⟩
  · obtain ⟨n, l⟩ := cl y hy
    refine lt_of_le_of_lt ((veblen_left_monotone y (Order.lt_add_one_iff.1 ha)).trans ?_) (R_lt (st (n + 2)))
    refine lv0 h (pt P 1 (it S 0 [(P, 1)] (n + 1))) P 0 (fun i hi => absurd hi (by simp)) y ?_
    rw [zero_add]
    exact ((l.trans_lt (up n)).trans_le (right_le_opow _ one_lt_omega0)).trans_le (opow_le_opow_right omega0_pos ((right_le_opow _ one_lt_omega0).trans le_add_self))
/-- Each point of kind 1 counts. -/
theorem it_all (T') : It m 0 T' := fun S a b hS => by
  rw [opow_zero]
  exact (lv1 h1 hS).mono le_rfl fun P => R_refl (erase' (ex_bd m) [(P, 1)] S 1 T')
/-- **A last leaf of kind 1 in the contents T of a point of kind 1 in a point of kind 1.** -/
theorem pass {a b S a' b' T'} (hS : Lv m a b S) (hT : Lv m a' b' T') : Lv m (veblen (a' + 1) 0) 0 (pt S 1 (pt T' 1 nil)) := by
  let Y : ℕ → F := fun n => pt S 1 (it T' 0 [(S, 1)] n)
  have up : ∀ n, R m (Y n) < R m (Y (n + 1)) := fun n => R_it T' 0 [(S, 1)] n [(S, 1)]
  have big : ∀ n, ∀ y ≤ R m (Y n), veblen a' y ≤ R m (Y (n + 2)) := fun n y hy => by
    refine lv0 hT (Y (n + 1)) S 0 (fun i hi => absurd hi (by simp)) y ?_
    rw [zero_add]
    exact ((hy.trans_lt (up n)).trans_le (right_le_opow _ one_lt_omega0)).trans_le (opow_le_opow_right omega0_pos ((right_le_opow _ one_lt_omega0).trans le_add_self))
  have le : ∀ n, R m (Y n) ≤ ⨆ n, R m (Y n) := fun n => Ordinal.le_iSup (fun n => R m (Y n)) n
  have ne : ∀ {y}, y < ⨆ n, R m (Y n) → ∃ n, y < R m (Y n) := fun h => Ordinal.lt_iSup_iff.1 h
  have key : veblen (a' + 1) 0 ≤ ⨆ n, R m (Y n) := by
    refine crit (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' ((zero_le.trans_lt (up 0)).trans_le (le 1)) (fun y hy => ?_) (fun a'' ha y hy => ?_) fun i hi => absurd hi (by simp)
    · obtain ⟨n, l⟩ := ne hy
      exact ⟨_, (up n).trans_le (le _), l⟩
    · obtain ⟨n, l⟩ := ne hy
      exact ((veblen_left_monotone y (Order.lt_add_one_iff.1 ha)).trans (big n y l.le)).trans_lt ((up _).trans_le (le _))
  refine .alim (lim_of veblen_pos fun y hy => ⟨y + 1, succ_lt_v (add_pos_of_nonneg_of_pos zero_le zero_lt_one) hy, lt_add_one _⟩) fun c' hc => ?_
  obtain ⟨n, l⟩ := ne (hc.trans_le key)
  refine ⟨Y (n + 1), (it0 (it_all h1 T') (Y n) S a b hS).anti ?_, fun P => (R_lt (.go [(S, 1)] [(P, 1)] T' 0 (n + 1) (bd1 h1 S _))).le⟩
  rw [zero_add]
  exact ((l.le.trans (right_le_opow _ one_lt_omega0)).trans (right_le_opow _ one_lt_omega0)).trans le_add_self

/-! ### The words -/
def Uk : ℕ → F | 0 => nil | k + 1 => pt (pt nil 1 (Uk k)) 1 (Uk k)
noncomputable def Ek (k : ℕ) : Ordinal.{0} := (fun a ↦ veblen a 0)^[k] 0
omit h1 in
theorem Ek_succ (k) : Ek (k + 1) = veblen (Ek k) 0 := Function.iterate_succ_apply' _ _ _
theorem lv_uk (k : ℕ) : Lv m (Ek k) 0 (pt nil 1 (Uk k)) := by
  induction k with
  | zero => exact (lv1 h1 lv_nil).anti zero_le
  | succ k ih =>
    have := pass h1 lv_nil ih
    rw [Ek_succ]
    refine (this.mono le_rfl fun P => ?_).anti (veblen_left_monotone 0 le_self_add)
    exact R_refl (erase' (ex_bd m) [(nil, 1), (P, 1)] (pt nil 1 (Uk k)) 1 (Uk k))
theorem uk_big (k : ℕ) : Ek (k + 1) ≤ R m (Uk (k + 2)) := by
  have a := lv_uk h1 k nil 0 (fun i hi => absurd hi (by simp)) 0 (by rw [opow_zero, zero_add]; exact zero_lt_one)
  rw [Ek_succ]
  exact (a.trans (R_era [(nil, 1)] (pt nil 1 (Uk k)) 1 (Uk k)).le).trans (R_era [] (pt nil 1 (Uk (k + 1))) 1 (Uk (k + 1))).le
omit h1 in
theorem tower (k) : ∀ C, ReflTransGen (T m) (plug C (it nil 1 [] (k + 1))) (plug C (pt (Uk k) 0 nil)) := by
  induction k with
  | zero => exact fun C => RoadFootReachMono.lower (ex_bd m) C nil zero_le_one
  | succ k ih =>
    intro C
    refine (ih ((nil, 1) :: C)).trans ((ReflTransGen.single (.zero nil 1 C (Uk k) 2)).trans ?_)
    exact (erase' (ex_bd m) C (Uk (k + 1)) 1 (Uk k)).trans (RoadFootReachMono.lower (ex_bd m) C _ zero_le_one)
/-- **The bound 1 on the kind 1, whatever the others are: the word 0 3 has exactly the size Γ₀.** -/
theorem start_eq : (ends_bd m (start 1)).rank = Γ₀ := by
  refine le_antisymm (start_le h1) (not_lt.1 fun c => ?_)
  obtain ⟨k, hk⟩ := lt_gamma_zero.1 c
  change _ < Ek k at hk
  cases k with
  | zero => exact absurd hk (not_lt.2 zero_le)
  | succ k =>
    have l1 := (hk.trans_le (uk_big h1 k)).trans_le (R_in nil _)
    have l2 := l1.trans (R_era [(nil, 0)] (Uk (k + 2)) 0 nil)
    have l3 := (l2.trans_le (R_refl (tower (k + 2) [(nil, 0)]))).trans (R_lt (start_go (k + 2 + 1)))
    exact lt_irrefl _ l3
end one
end rank
end LogicUnity.CrossRepo.RoadFootBoundOne
