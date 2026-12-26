import LogicUnity.CrossRepo.RoadFootRankNest

/-!
# No bound, jumps at most 2: the rank is exactly the size of the nested collapse

A general system, one row of letters, changed at the end only, as in `RoadFootReachMono`; no bound on the reach. `RoadFootRankNest` gives
the upper bound; here is the lower one, and with it `start_eq`: **the word 0 3 has exactly the size of F nested twice**, F the system with
one constructor of two arguments that compares the smaller one first.

* `add0`: a point of kind 0 adds at least ω^x to the rank, at every place.
* `K`: ordinals built from ordinals below σ with + and ω^(Λ + ·), Λ an ε-number above all sizes in question. `K.inv`: the leading term
  of every end piece is of the same kind.
* `Real X a`: the contents `X` go at least up to `a`, if a free leaf of kind 1 may be replaced by a point of kind 0 with any contents
  that are large enough for the parts of the ordinal asked for. `Real.add1`: a point of kind 1 adds ω^(Λ + x). `real_of_K`: all these
  ordinals have realizers.
* `main`: **the collapse.** Let `X` realize more than the value of the term q of level 1. Then `P 1(X)` has a rank above ϑ(q), as soon
  as it is above all points that occur in q. For then the call itself brings up contents that are large enough.
* `below_start`: the word 0 3 is above all words with jumps at most 2.
-/

namespace LogicUnity.CrossRepo.RoadFootRankLow
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount RoadFootRankNest Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)

/-! ## Ranks -/
abbrev St : F → F → Prop := Step (Max Set.univ)
noncomputable def R (w : F) : Ordinal.{0} := (ends w).rank
theorem R_lt {w v} (h : St w v) : R v < R w := Acc.rank_lt_of_rel (ends w) (r := Dn (Max Set.univ)) h
theorem R_le {w a} (h : ∀ v, St w v → R v < a) : R w ≤ a := by
  unfold R; rw [Acc.rank_eq]; exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (h v s)
theorem lt_R {w a} (h : a < R w) : ∃ v, St w v ∧ a ≤ R v := by
  by_contra c; push Not at c; exact absurd (R_le c) (not_le.2 h)
theorem ind {p : F → Prop} (h : ∀ w, (∀ v, R v < R w → p v) → p w) (w) : p w := (InvImage.wf R wellFounded_lt).induction w h
theorem R_trans {w v} (h : TransGen St w v) : R v < R w := by
  induction h with
  | single h => exact R_lt h
  | tail _ h ih => exact (R_lt h).trans ih
theorem R_refl {w v} (h : ReflTransGen St w v) : R v ≤ R w := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact le_rfl
  · exact (R_trans h).le
theorem R_era (C S k X) : R (plug C S) < R (plug C (pt S k X)) := R_trans (TransGen.tail' (era' C S k X) (rem C S k))
theorem R_emb {w w'} (e : Emb (some 0) w w') : R w ≤ R w' := (rank_mono (Ok := Max Set.univ) (fun _ _ _ h => max_free h) (ends w') e).2

theorem in_plug {X X'} (h : In X X') (C) : In (plug C X) (plug C X') := by
  cases h with
  | rm D S i => rw [← plug_app, ← plug_app]; exact .rm _ S i
  | zero P j B S k => rw [← plug_app, ← plug_app]; exact .zero P j (B ++ C) S k
  | go A f B S i k h h' =>
    rw [← plug_app, ← plug_app, List.append_assoc]; exact .go A f (B ++ C) S i k h h'
theorem st_of_in {X X'} (h : In X X') : St X X' := by
  cases h with
  | rm D S i => exact rem D S i
  | zero P j B S k => exact .zero P j B S k
  | go A f B S i k h h' =>
    exact .go A (f :: B) S i k ⟨fun h => absurd trivial h, fun _ => ⟨h, fun g B' e => by cases e; exact h'⟩⟩
/-- In a point of kind 0 every call stays inside. -/
theorem lift0 {V V'} (h : St V V') (P) : In (pt P 0 V) (pt P 0 V') := by
  cases h with
  | top => exact .zero P 0 [] V' 0
  | zero Q j B S k =>
    change In (plug [(P, 0)] (plug ((Q, j) :: B) _)) (plug [(P, 0)] (plug B _))
    rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ [(P, 0)]) S k
  | go A B S i k h =>
    obtain ⟨h1, h2⟩ := h.2 trivial
    cases B with
    | nil => simpa [plug_app, plug] using In.go A (P, 0) [] S i k h1 (Nat.succ_pos i)
    | cons f B =>
      change In (plug [(P, 0)] (plug (A ++ f :: B) _)) (plug [(P, 0)] (plug (A ++ f :: B) _))
      rw [← plug_app, ← plug_app, List.append_assoc]; exact .go A f (B ++ [(P, 0)]) S i k h1 (h2 f B rfl)
theorem in_era (X) : ∀ C, ReflTransGen In (plug C X) (plug C nil) := by
  induction X with
  | nil => exact fun _ => .refl
  | pt S k X ih1 ih2 => exact fun C => ((ih2 ((S, k) :: C)).tail (.rm C S k)).trans (ih1 C)
theorem in_eraS (C S k X) : TransGen In (plug C (pt S k X)) (plug C S) := TransGen.tail' (in_era X ((S, k) :: C)) (.rm C S k)
theorem in_it (S i A k) : ∀ C, TransGen In (plug C (it S i A (k + 1))) (plug C (it S i A k)) := by
  induction k with
  | zero => exact fun C => in_eraS C S i _
  | succ k ih =>
    intro C
    have := ih (A ++ (S, i) :: C)
    simpa [plug_app, plug, it] using this
theorem in_st {X X'} (h : TransGen In X X') : TransGen St X X' := TransGen.mono (fun _ _ => st_of_in) h

theorem three (X) : X = nil ∨ (∃ S, X = pt S 0 nil) ∨ (0 < R X ∧ ∀ i < R X, ∃ X', St X X' ∧ i < R X') := by
  cases X with
  | nil => exact .inl rfl
  | pt S0 k0 X0 =>
  have pos : 0 < R (pt S0 k0 X0) := zero_le.trans_lt (R_era [] S0 k0 X0)
  generalize pt S0 k0 X0 = X at pos ⊢
  by_cases h : ∃ S, X = pt S 0 nil
  · exact .inr (.inl h)
  refine .inr (.inr ⟨pos, fun i hi => ?_⟩)
  obtain ⟨X', s, l⟩ := lt_R hi
  suffices ∃ X'', St X X'' ∧ R X' < R X'' from this.imp fun _ h => ⟨h.1, l.trans_lt h.2⟩
  cases s with
  | top S => exact absurd ⟨_, rfl⟩ h
  | zero P j B S k => exact ⟨_, .zero P j B S (k + 1), R_era B (rep P j S k) j S⟩
  | go A B S i k q => exact ⟨_, .go A B S i (k + 1) q, R_trans (in_st (in_it S i A k _))⟩

/-- The last leaf: what is below, what stands before, its kind. -/
def last : F → Ctx → Ctx × F × ℕ
  | nil, C => (C, nil, 0)
  | pt P k nil, C => (C, P, k)
  | pt P k (pt Q j Y), C => last (pt Q j Y) ((P, k) :: C)
theorem last_pt {P k X C} (h : X ≠ nil) : last (pt P k X) C = last X ((P, k) :: C) := by
  cases X with
  | nil => exact absurd rfl h
  | pt => rfl
theorem last_plug (D S k) : ∀ C, last (plug D (pt S k nil)) C = (D ++ C, S, k) := by
  induction D using List.reverseRecOn with
  | nil => intro C; rfl
  | append_singleton D f ih =>
    intro C
    rw [plug_app, plug, plug, last_pt (nil_ne (C := D)).symm, ih]; simp
theorem uniq {D S k D' S' k'} (h : plug D (pt S k nil) = plug D' (pt S' k' nil)) : D = D' ∧ S = S' ∧ k = k' := by
  have := (last_plug D S k []).symm.trans ((congrArg (fun X => last X []) h).trans (last_plug D' S' k' []))
  simpa using this
theorem ex_last (X) (h : X ≠ nil) : ∃ D S k, X = plug D (pt S k nil) := by
  induction X with
  | nil => exact absurd rfl h
  | pt P k X _ ih =>
    by_cases hX : X = nil
    · subst hX; exact ⟨[], P, k, rfl⟩
    · obtain ⟨D, S, i, rfl⟩ := ih hX
      exact ⟨D ++ [(P, k)], S, i, by rw [plug_app]; rfl⟩

theorem lim_of {a : Ordinal.{0}} (h0 : 0 < a) (h : ∀ i < a, ∃ b < a, i < b) : Order.IsSuccLimit a := by
  rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  exact ⟨h0.ne', fun i hi => by obtain ⟨b, h1, h2⟩ := h i hi; exact (Order.succ_le_of_lt h2).trans_lt h1⟩
theorem R_nil : R nil = 0 := by
  refine le_antisymm (R_le fun v s => ?_) zero_le
  generalize e : F.nil = X at s
  cases s with
  | top => cases e
  | zero P j B S k => exact absurd e nil_ne
  | go A B S i k h => exact absurd e nil_ne
theorem R_leaf (S) : R (pt S 0 nil) = R S + 1 := by
  refine le_antisymm (R_le fun v h => ?_) (Order.add_one_le_of_lt (R_era [] S 0 nil))
  have : v = S := by
    generalize e : pt S 0 nil = Y at h
    cases h with
    | top => cases e; rfl
    | zero P j B S' k => have := (uniq (D := []) e).1; cases this
    | go A B S' i k h' => have := (uniq (D := []) e).2.2; omega
  rw [this]; exact lt_add_one _
/-- **A point of kind 0 adds at least ω^x**, at every place. -/
theorem add0 (V) : ∀ C P, R (plug C P) + ω ^ R V ≤ R (plug C (pt P 0 V)) := by
  induction V using ind with
  | h V ih =>
    intro C P
    have key : ∀ i < ω ^ R V, R (plug C P) + i < R (plug C (pt P 0 V)) := by
      intro i hi
      rcases three V with rfl | ⟨S, rfl⟩ | ⟨h0, h⟩
      · rw [R_nil, opow_zero, Order.lt_one_iff] at hi
        rw [hi, add_zero]; exact R_era C P 0 nil
      · rw [R_leaf, opow_add_one] at hi
        obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hi
        obtain ⟨n, rfl⟩ := lt_omega0.1 hn
        have run : ∀ n : ℕ, R (plug C P) + ω ^ R S * ((n + 1 : ℕ) : Ordinal.{0}) ≤ R (plug C (rep P 0 S n)) := fun n => by
          induction n with
          | zero => simpa [rep] using ih S (R_era [] S 0 nil) C P
          | succ n ihn =>
            rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]
            exact (add_le_add_left ihn _).trans (ih S (R_era [] S 0 nil) C _)
        refine lt_of_lt_of_le ?_ ((run n).trans (R_lt (.zero P 0 C S n)).le)
        refine add_lt_add_right (hd.trans_le ?_) _
        gcongr; exact Nat.le_succ n
      · have lim : Order.IsSuccLimit (R V) := lim_of h0 fun i hi => by
          obtain ⟨V', s, l⟩ := h i hi; exact ⟨_, R_lt s, l⟩
        obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 hi
        obtain ⟨V', s, l⟩ := h c hc
        refine lt_of_lt_of_le ?_ ((ih V' (R_lt s) C P).trans (R_lt (st_of_in (in_plug (lift0 s P) C))).le)
        exact add_lt_add_right (hd.trans_le (opow_le_opow_right omega0_pos l.le)) _
    by_contra q
    obtain ⟨d, e⟩ := exists_add_of_le (R_era C P 0 V).le
    have := key d (lt_of_add_lt_add_left (e ▸ not_le.1 q))
    exact absurd this (by rw [e]; exact lt_irrefl _)
theorem opow_le_R (C P V) : ω ^ R V ≤ R (plug C (pt P 0 V)) := le_add_self.trans (add0 V C P)

/-! ## Countable parts of ordinals -/
section ord
variable {Λ σ : Ordinal.{0}}
/-- Ordinals built with 0, + and ω^(Λ + ·) from ordinals below σ. -/
inductive K (Λ σ : Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : K Λ σ 0
  | big {a b} : K Λ σ a → K Λ σ b → K Λ σ (a + ω ^ (Λ + b))
  | tail {a t} : K Λ σ a → t < σ → K Λ σ (a + t)
theorem K.add {a b} (ha : K Λ σ a) (hb : K Λ σ b) : K Λ σ (a + b) := by
  induction hb with
  | zero => simpa using ha
  | big _ h2 ih _ => rw [← add_assoc]; exact ih.big h2
  | tail _ h2 ih => rw [← add_assoc]; exact ih.tail h2
theorem K.small {t} (h : t < σ) : K Λ σ t := by simpa using (K.zero (Λ := Λ)).tail h

theorem rest {i d e : Ordinal.{0}} (h : i + d = ω ^ e) : d = 0 ∨ d = ω ^ e := by
  rcases eq_or_ne d 0 with h0 | h0
  · exact .inl h0
  · have hi : i < ω ^ e := by rw [← h]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 h0)
    refine .inr (le_antisymm (h ▸ le_add_self) (not_lt.1 fun c => ?_))
    exact absurd (isPrincipal_add_omega0_opow e hi c) (by simp only [h]; exact lt_irrefl _)
/-- The leading term of any end piece is of the same kind. -/
theorem K.inv (hΛ : ω ^ Λ = Λ) (hσ : IsPrincipal (· + ·) σ) (s0 : 0 < σ) (l : σ ≤ Λ) {i} (h : K Λ σ i) :
    ∀ j d, i = j + d → d < σ ∨ ∃ x, K Λ σ x ∧ ω ^ (Λ + x) ≤ d ∧ d < ω ^ (Λ + x + 1) := by
  have big : ∀ b, Λ ≤ ω ^ (Λ + b) := fun b => by
    conv_lhs => rw [← hΛ]
    exact opow_le_opow_right omega0_pos le_self_add
  have one : ∀ b, ω ^ (Λ + b) < ω ^ (Λ + b + 1) := fun b => (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  induction h with
  | zero =>
    intro j d e
    have : d = 0 := by
      by_contra c; exact absurd e.symm (add_pos_of_nonneg_of_pos zero_le (pos_iff_ne_zero.2 c)).ne'
    exact .inl (this ▸ s0)
  | @big a b ha hb iha _ =>
    intro j d e
    rcases le_total j a with q | q
    · obtain ⟨d', rfl⟩ := exists_add_of_le q
      rw [add_assoc] at e
      have e := (add_left_cancel e).symm
      rcases iha j d' rfl with h | ⟨x, hx, h1, h2⟩
      · refine .inr ⟨b, hb, ?_⟩
        rw [e, add_omega0_opow (h.trans_le (l.trans (big b)) |> fun h => h)]
        exact ⟨le_rfl, one b⟩
      · rcases le_or_gt b x with q | q
        · refine .inr ⟨x, hx, h1.trans (e ▸ le_self_add), e ▸ ?_⟩
          exact isPrincipal_add_omega0_opow _ h2 ((opow_le_opow_right omega0_pos (by gcongr)).trans_lt (one x))
        · refine .inr ⟨b, hb, ?_⟩
          rw [e, add_omega0_opow (h2.trans_le (opow_le_opow_right omega0_pos (by rw [add_assoc]; gcongr; exact Order.add_one_le_of_lt q)))]
          exact ⟨le_rfl, one b⟩
    · obtain ⟨j', rfl⟩ := exists_add_of_le q
      rw [add_assoc] at e
      rcases rest (add_left_cancel e).symm with h | h
      · exact .inl (h ▸ s0)
      · exact .inr ⟨b, hb, h.ge, h ▸ one b⟩
  | @tail a t ha ht iha =>
    intro j d e
    rcases le_total j a with q | q
    · obtain ⟨d', rfl⟩ := exists_add_of_le q
      rw [add_assoc] at e
      have e := (add_left_cancel e).symm
      rcases iha j d' rfl with h | ⟨x, hx, h1, h2⟩
      · exact .inl (e ▸ hσ h ht)
      · exact .inr ⟨x, hx, h1.trans (e ▸ le_self_add), e ▸ isPrincipal_add_omega0_opow _ h2 ((ht.trans_le (l.trans (big x))).trans (one x))⟩
    · obtain ⟨j', rfl⟩ := exists_add_of_le q
      rw [add_assoc] at e
      exact .inl ((add_left_cancel e) ▸ ht |> fun h => lt_of_le_of_lt le_add_self h)
/-- Closed under the values of the constructor F. -/
theorem K.mul (hΛ : ω ^ Λ = Λ) (s1 : 1 < σ) {a b} (ha : K Λ σ a) (hb : K Λ σ b) : K Λ σ (ω ^ ω ^ (Λ + 1 + a) * b) := by
  set E := ω ^ (Λ + 1 + a) with hE
  have kE : K Λ σ E := by
    have := (K.zero (Λ := Λ) (σ := σ)).big ((K.small s1).add ha)
    rwa [zero_add, ← add_assoc] at this
  have kL : K Λ σ Λ := by have := (K.zero (Λ := Λ) (σ := σ)).big .zero; rwa [zero_add, add_zero, hΛ] at this
  have LE : Λ + E = E := by
    refine add_omega0_opow ?_
    conv_lhs => rw [← hΛ]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ((lt_add_one Λ).trans_le le_self_add)
  have pw : ∀ {t}, K Λ σ t → K Λ σ (ω ^ (E + t)) := fun {t} ht => by
    have := (K.zero (Λ := Λ) (σ := σ)).big (kE.add ht)
    rwa [zero_add, ← add_assoc, LE] at this
  have tl : ∀ t < σ, K Λ σ (ω ^ E * t) := fun t => by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      intro ht
      rcases eq_or_ne t 0 with rfl | h0
      · rw [mul_zero]; exact .zero
      · set e := log ω t with he
        have h1 : ω ^ e ≤ t := opow_log_le_self ω h0
        have h2 : t < ω ^ (e + 1) := lt_opow_succ_log_self one_lt_omega0 t
        have h3 : ω ^ e + (t - ω ^ e) = t := Ordinal.add_sub_cancel_of_le h1
        have h4 : t - ω ^ e < t := lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun c => by
          rw [c, add_eq_right_iff_mul_omega0_le, ← opow_add_one] at h3; exact h3.not_gt h2
        rw [← h3, mul_add, ← opow_add]
        exact (pw (K.small (((right_le_opow e one_lt_omega0).trans h1).trans_lt ht))).add (ih _ h4 (h4.trans ht))
  induction hb with
  | zero => rw [mul_zero]; exact .zero
  | @big a' b' _ hb ih _ =>
    rw [mul_add, ← opow_add]; exact ih.add (pw (kL.add hb))
  | tail _ ht ih => rw [mul_add]; exact ih.add (tl _ ht)
end ord

/-! ## Realizers -/
section real
/-- A call that stays inside, or: a leaf of kind 1 that nothing stops is replaced by a point of kind 0 with contents `V`. -/
def TS (V X X' : F) : Prop := In X X' ∨ ∃ C S, X = plug C (pt S 1 nil) ∧ (∀ f ∈ C, 1 ≤ f.2) ∧ X' = plug C (pt S 0 V)
/-- The contents `X` go at least up to the ordinal, if points of kind 0 may be put in for the free leaves of kind 1. -/
inductive Real (Λ : Ordinal.{0}) : F → Ordinal.{0} → Prop
  | zero (X) : Real Λ X 0
  | top {S a} : Real Λ S a → Real Λ (pt S 0 nil) (a + 1)
  | le {X a b} : Real Λ X a → b ≤ a → Real Λ X b
  | lim {X a} (f : ∀ i < a, ∀ (s : Ordinal.{0}) V, K Λ (ω ^ (s + 1)) i → ω ^ (s + 1) ≤ R V → ω ^ (s + 1) ≤ Λ → F)
      (h : ∀ i hi s V h1 h2 h3, TS V X (f i hi s V h1 h2 h3)) (h' : ∀ i hi s V h1 h2 h3, Real Λ (f i hi s V h1 h2 h3) (i + 1)) : Real Λ X a
variable {Λ : Ordinal.{0}}
theorem Real.lim' {X a} (h : ∀ i < a, ∀ (s : Ordinal.{0}) V, K Λ (ω ^ (s + 1)) i → ω ^ (s + 1) ≤ R V → ω ^ (s + 1) ≤ Λ → ∃ X', TS V X X' ∧ Real Λ X' (i + 1)) : Real Λ X a := by
  choose f h1 h2 using h
  exact .lim f h1 h2
theorem Real.up {X X' a} (h : In X X') (r : Real Λ X' a) : Real Λ X a := .lim' fun _ hi _ _ _ _ _ => ⟨X', .inl h, r.le (Order.add_one_le_of_lt hi)⟩
theorem Real.ups {X X' a} (h : TransGen In X X') (r : Real Λ X' a) : Real Λ X a := by
  induction h with
  | single h => exact r.up h
  | tail _ h ih => exact ih (r.up h)
theorem Real.after {P j} (r : Real Λ P j) (k X) : Real Λ (pt P k X) j := r.ups (in_eraS [] P k X)
/-- What a point of kind 0 adds. -/
theorem Real.add0 (V) : ∀ {P j}, Real Λ P j → Real Λ (pt P 0 V) (j + ω ^ R V) := by
  induction V using ind with
  | h V ih =>
    intro P j r
    rcases three V with rfl | ⟨S, rfl⟩ | ⟨h0, h⟩
    · rw [R_nil, opow_zero]; exact r.top
    · refine .lim' fun i hi _ _ _ _ _ => ?_
      rw [R_leaf, opow_add_one] at hi
      have run : ∀ n : ℕ, Real Λ (rep P 0 S n) (j + ω ^ R S * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
        induction n with
        | zero => simpa [rep] using ih S (R_era [] S 0 nil) r
        | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact ih S (R_era [] S 0 nil) ihn
      obtain ⟨n, hn⟩ : ∃ n : ℕ, i < j + ω ^ R S * (n : Ordinal.{0}) := by
        rcases lt_or_ge i j with q | q
        · exact ⟨0, by simpa using q⟩
        · obtain ⟨d, rfl⟩ := exists_add_of_le q
          obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 (lt_of_add_lt_add_left hi)
          obtain ⟨n, rfl⟩ := lt_omega0.1 hn
          exact ⟨n, by gcongr⟩
      refine ⟨_, .inl (.zero P 0 [] S n), (run n).le (Order.add_one_le_of_lt (hn.trans_le ?_))⟩
      gcongr; exact Nat.le_succ n
    · refine .lim' fun i hi _ _ _ _ _ => ?_
      have lim : Order.IsSuccLimit (R V) := lim_of h0 fun i hi => by
        obtain ⟨V', s, l⟩ := h i hi; exact ⟨_, R_lt s, l⟩
      obtain ⟨c, hc, hd⟩ : ∃ c < R V, i < j + ω ^ c := by
        rcases lt_or_ge i j with q | q
        · exact ⟨0, h0, q.trans_le le_self_add⟩
        · obtain ⟨d, rfl⟩ := exists_add_of_le q
          obtain ⟨c, hc, hd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 (lt_of_add_lt_add_left hi)
          exact ⟨c, hc, by gcongr⟩
      obtain ⟨V', s, l⟩ := h c hc
      refine ⟨_, .inl (lift0 s P), (ih V' (R_lt s) r).le (Order.add_one_le_of_lt (hd.trans_le ?_))⟩
      gcongr; exact omega0_pos
theorem ts_pt {V X X'} (h : TS V X X') (P) : TS V (pt P 1 X) (pt P 1 X') := by
  rcases h with h | ⟨C, S, rfl, hC, rfl⟩
  · exact .inl (in_plug h [(P, 1)])
  · refine .inr ⟨C ++ [(P, 1)], S, by rw [plug_app]; rfl, fun f hf => ?_, by rw [plug_app]; rfl⟩
    rcases List.mem_append.1 hf with h | h
    · exact hC f h
    · rw [List.mem_singleton.1 h]
theorem pr1 (s : Ordinal.{0}) : IsPrincipal (· + ·) (ω ^ (s + 1)) ∧ 0 < ω ^ (s + 1) ∧ 1 < ω ^ (s + 1) :=
  ⟨isPrincipal_add_omega0_opow _, opow_pos _ omega0_pos, one_lt_opow.2 ⟨one_lt_omega0, (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'⟩⟩
/-- A point of kind 1 adds at least Ω. -/
theorem Real.base (hΛ : ω ^ Λ = Λ) (X) {P j} (r : Real Λ P j) : Real Λ (pt P 1 X) (j + Λ) := by
  have h0 : Real Λ (pt P 1 nil) (j + Λ) := by
    refine .lim' fun i hi s V h1 h2 h3 => ⟨pt P 0 V, .inr ⟨[], P, rfl, by simp, rfl⟩, ?_⟩
    refine (Real.add0 V r).le (Order.add_one_le_of_lt ?_)
    rcases lt_or_ge i j with q | q
    · exact q.trans_le le_self_add
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hd : d < Λ := lt_of_add_lt_add_left hi
      rcases h1.inv hΛ (pr1 s).1 (pr1 s).2.1 h3 j d rfl with h | ⟨x, _, h, _⟩
      · have := (h.trans_le h2).trans_le (right_le_opow (R V) one_lt_omega0); gcongr
      · refine absurd (h.trans_lt hd) (not_lt.2 ?_)
        conv_lhs => rw [← hΛ]
        exact opow_le_opow_right omega0_pos le_self_add
  rcases reflTransGen_iff_eq_or_transGen.1 (in_era X [(P, 1)]) with h | h
  · have h : pt P 1 nil = pt P 1 X := h
    rw [← h]; exact h0
  · exact h0.ups h
/-- **What a point of kind 1 adds: Ω·ω^x.** -/
theorem Real.add1 (hΛ : ω ^ Λ = Λ) {X x} (h : Real Λ X x) : ∀ {P j}, Real Λ P j → Real Λ (pt P 1 X) (j + ω ^ (Λ + x)) := by
  induction h with
  | zero X => intro P j r; rw [add_zero, hΛ]; exact r.base hΛ X
  | le _ hb ih => intro P j r; exact (ih r).le (by gcongr; exact omega0_pos)
  | @top S a _ ih =>
    intro P j r
    refine .lim' fun i hi _ _ _ _ _ => ?_
    rw [← add_assoc, opow_add_one] at hi
    have run : ∀ n : ℕ, Real Λ (rep P 1 S n) (j + ω ^ (Λ + a) * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simpa [rep] using ih r
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact ih ihn
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i < j + ω ^ (Λ + a) * (n : Ordinal.{0}) := by
      rcases lt_or_ge i j with q | q
      · exact ⟨0, by simpa using q⟩
      · obtain ⟨d, rfl⟩ := exists_add_of_le q
        obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 (lt_of_add_lt_add_left hi)
        obtain ⟨n, rfl⟩ := lt_omega0.1 hn
        exact ⟨n, by gcongr⟩
    refine ⟨_, .inl (.zero P 1 [] S n), (run n).le (Order.add_one_le_of_lt (hn.trans_le ?_))⟩
    gcongr; exact Nat.le_succ n
  | @lim X x f h h' ih =>
    intro P j r
    rcases eq_or_ne x 0 with rfl | x0
    · rw [add_zero, hΛ]; exact r.base hΛ X
    have x0 := pos_iff_ne_zero.2 x0
    refine .lim' fun i hi s V h1 h2 h3 => ?_
    have go : ∀ y (hy : y < x) (ky : K Λ (ω ^ (s + 1)) y), i < j + ω ^ (Λ + (y + 1)) → ∃ X', TS V (pt P 1 X) X' ∧ Real Λ X' (i + 1) :=
      fun y hy ky l => ⟨_, ts_pt (h y hy s V ky h2 h3) P, (ih y hy s V ky h2 h3 r).le (Order.add_one_le_of_lt l)⟩
    rcases lt_or_ge i j with q | q
    · exact go 0 x0 .zero (q.trans_le le_self_add)
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      rcases h1.inv hΛ (pr1 s).1 (pr1 s).2.1 h3 j d rfl with h | ⟨y, ky, l1, l2⟩
      · refine go 0 x0 .zero (add_lt_add_right ((h.trans_le h3).trans_le ?_) _)
        conv_lhs => rw [← hΛ]
        exact opow_le_opow_right omega0_pos le_self_add
      · have : y < x := by
          have := l1.trans_lt (lt_of_add_lt_add_left hi)
          exact lt_of_add_lt_add_left ((opow_lt_opow_iff_right one_lt_omega0).1 this)
        exact go y this ky (by rw [← add_assoc]; gcongr)
/-- Every such ordinal has a realizer. -/
theorem real_of_K (hΛ : ω ^ Λ = Λ) {σ i V} (h : K Λ σ i) (hV : Kd 1 V) (hs : σ ≤ R V) : ∃ X, Kd 1 X ∧ Real Λ X i := by
  induction h with
  | zero => exact ⟨nil, trivial, .zero _⟩
  | big _ _ iha ihb =>
    obtain ⟨P, k1, r1⟩ := iha; obtain ⟨X, k2, r2⟩ := ihb
    exact ⟨pt P 1 X, ⟨k1, le_rfl, k2⟩, r2.add1 hΛ r1⟩
  | tail _ ht ih =>
    obtain ⟨P, k1, r1⟩ := ih
    exact ⟨pt P 0 V, ⟨k1, by omega, hV⟩, (Real.add0 V r1).le (add_le_add_right ((ht.le.trans hs).trans (right_le_opow _ one_lt_omega0)) _)⟩
theorem Real.inv {X a} (r : Real Λ X a) : ∀ i < a, ∀ (s : Ordinal.{0}) V, K Λ (ω ^ (s + 1)) i → ω ^ (s + 1) ≤ R V → ω ^ (s + 1) ≤ Λ →
    (∃ S, X = pt S 0 nil ∧ Real Λ S i) ∨ ∃ X', TS V X X' ∧ Real Λ X' (i + 1) := by
  induction r with
  | zero => intro i hi; exact absurd hi (by simp)
  | top r _ => intro i hi _ _ _ _ _; exact .inl ⟨_, rfl, r.le (Order.lt_add_one_iff.1 hi)⟩
  | le _ hb ih => intro i hi; exact ih i (hi.trans_le hb)
  | lim f h h' _ => intro i hi s V h1 h2 h3; exact .inr ⟨_, h i hi s V h1 h2 h3, h' i hi s V h1 h2 h3⟩
end real

/-! ## The collapse -/
theorem split_uniq {A A' : Ctx} {f f' B B'} (h : ∀ g ∈ A, 1 ≤ g.2) (h1 : f.2 < 1) (h' : ∀ g ∈ A', 1 ≤ g.2) (h1' : f'.2 < 1) (e : A ++ f :: B = A' ++ f' :: B') : A = A' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => rfl
    | cons g A' => obtain ⟨rfl, _⟩ := List.cons.inj e; have := h' f (by simp); omega
  | cons g A ih =>
    cases A' with
    | nil => obtain ⟨rfl, _⟩ := List.cons.inj e; have := h g (by simp); omega
    | cons g' A' =>
      obtain ⟨rfl, e2⟩ := List.cons.inj e
      rw [ih (A' := A') (fun g hg => h g (List.mem_cons_of_mem _ hg)) (fun g hg => h' g (List.mem_cons_of_mem _ hg)) e2]
theorem pick {α : Type} {S : Set α} (hS : S.Finite) {p : α → ℕ → Prop} (h : ∀ e ∈ S, ∃ n, p e n) (m : ∀ e n, p e n → p e (n + 1)) : ∃ n, ∀ e ∈ S, p e n := by
  choose! f hf using h
  refine ⟨hS.toFinset.sup f, fun e he => ?_⟩
  exact Nat.le_induction (hf e he) (fun n _ => m e n) _ (Finset.le_sup (f := f) (hS.mem_toFinset.2 he))

section col
variable {E₀ E₁ : Type} [LinearOrder E₀] [LinearOrder E₁] [WellFoundedLT E₀] (N : Nested First.D (Fin 2) E₀ E₁) (Λ : Ordinal.{0})
noncomputable def rk (e : E₀) : Ordinal.{0} := typein (α := E₀) (· < ·) e
omit [LinearOrder E₁] in
theorem rk_lt {a b : E₀} : rk a < rk b ↔ a < b := typein_lt_typein _
theorem rk_le_of {e : E₀} {o : Ordinal.{0}} (h : ∀ e' < e, rk e' < o) : rk e ≤ o := by
  by_contra c
  obtain ⟨e', h'⟩ := typein_surj (α := E₀) (· < ·) ((not_le.1 c).trans (typein_lt_type _ e))
  have h' : rk e' = o := h'
  exact lt_irrefl _ (h' ▸ h e' (rk_lt.1 (h' ▸ not_le.1 c)))
/-- Values of the terms of level 1. -/
inductive Val : E₁ → Ordinal.{0} → Prop
  | pt (e) : Val (N.C.at' e) (rk e)
  | c {x z a b} (h : x < z) : Val x a → Val z b → Val (c N x z h) (First.F (Λ + 1 + a) b)
omit [WellFoundedLT E₀] in
theorem th_c (p : Tm First.ar E₁) : N.C.th p = c N (p.v 0) (p.v 1) (p.sm (show (0 : Fin 2) < 1 by decide)) := by
  obtain ⟨⟨⟩, v, hv⟩ := p
  unfold c; congr 2; funext i; fin_cases i <;> rfl
omit [WellFoundedLT E₀] in
theorem c_inj {x z y w : E₁} {h : x < z} {g : y < w} (e : c N x z h = c N y w g) : x = y ∧ z = w := by
  have := N.C.th_inj e
  simp only [Tm.mk.injEq, heq_eq_eq, true_and] at this
  exact ⟨congrFun this 0, congrFun this 1⟩
variable {N Λ}
theorem val_ex : ∀ q, ∃ a, Val N Λ q a := N.C.gen {q | ∃ a, Val N Λ q a} (fun e => ⟨_, .pt e⟩) fun p hp => by
  obtain ⟨a, ha⟩ := hp (0 : Fin 2); obtain ⟨b, hb⟩ := hp (1 : Fin 2)
  exact ⟨First.F (Λ + 1 + a) b, by rw [th_c]; exact .c _ ha hb⟩
theorem val_uniq {q a} (h : Val N Λ q a) : ∀ {b}, Val N Λ q b → a = b := by
  induction h with
  | pt e =>
    intro b g
    generalize e1 : N.C.at' e = q at g
    cases g with
    | pt e' => rw [N.C.at_lt.injective e1]
    | c h => exact absurd e1 N.C.at_ne
  | c h _ _ ih1 ih2 =>
    intro b' g
    generalize e1 : c N _ _ h = q at g
    cases g with
    | pt e' => exact absurd e1.symm N.C.at_ne
    | c h' g1 g2 => obtain ⟨rfl, rfl⟩ := c_inj N e1; rw [ih1 g1, ih2 g2]
theorem val_lt (hr : ∀ e : E₀, rk e < Λ) : ∀ q' q a a', Val N Λ q a → Val N Λ q' a' → q < q' → a < a' := by
  haveI : WellFoundedLT E₁ := N.C.wf first_wf
  intro q'
  induction q' using WellFoundedLT.induction with
  | ind q' ihq' =>
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ihq =>
  intro a a' h h' l
  cases h with
  | pt e =>
    cases h' with
    | pt e' => exact rk_lt.2 (N.C.at_lt.lt_iff_lt.1 l)
    | @c x z a b g h1 h2 =>
      refine (hr e).trans_le ((le_self_add.trans le_self_add).trans ((right_le_opow _ one_lt_omega0).trans ((right_le_opow (ω ^ (Λ + 1 + a)) one_lt_omega0).trans ?_)))
      exact le_mul_of_one_le_right zero_le (by simp)
  | @c x z a b g h1 h2 =>
    cases h' with
    | pt e' => exact absurd l (N.C.at_th _ _).asymm
    | @c y w a' b' g' h1' h2' =>
      have xy : a' < b' := ihq' w (lt_c N g') y _ _ h1' h2' g'
      rcases N.C.lt_iff.1 l with ⟨h3, h4⟩ | ⟨i, hi⟩
      · have zl : b < First.F (Λ + 1 + a') b' := ihq z (lt_c N g) _ _ h2 (.c g' h1' h2') (h4 (1 : Fin 2))
        rcases h3 with h3 | ⟨h3, h3'⟩
        · exact First.F_lt (add_lt_add_right (ihq' y (g'.trans (lt_c N g')) x _ _ h1 h1' h3) _) zl
        · have h3 : x = y := h3
          subst h3
          obtain rfl := val_uniq h1 h1'
          have := ihq' w (lt_c N g') z _ _ h2 h2' h3'
          unfold First.F
          refine mul_lt_mul_of_pos_left ?_ (opow_pos _ omega0_pos)
          rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ this
      · have big := First.F_big (Λ + 1 + a') b'
        have : ∀ u o, u < c N y w g' → Val N Λ u o → o ≤ b' → c N x z g ≤ u → First.F (Λ + 1 + a) b < First.F (Λ + 1 + a') b' := fun u o hu hv ho hle => by
          refine lt_of_le_of_lt ?_ big
          rcases hle.lt_or_eq with k | k
          · exact (ihq' u hu _ _ _ (.c g h1 h2) hv k).le.trans ho
          · subst k; rw [val_uniq (.c g h1 h2) hv]; exact ho
        fin_cases i
        · exact this y a' (g'.trans (lt_c N g')) h1' xy.le hi
        · exact this w b' (lt_c N g') h2' le_rfl hi
omit [WellFoundedLT E₀] in
theorem th_lt_cases {q q'} (h : N.th q' < N.th q) : (q' < q ∧ ∀ e, N.C.Par e q' → e < N.th q') ∨ ∃ e, N.C.Par e q ∧ N.th q' ≤ e := by
  rcases lt_trichotomy q' q with l | rfl | l
  · exact .inl ⟨l, N.arg q'⟩
  · exact absurd h (lt_irrefl _)
  · by_contra c; push Not at c
    exact absurd (N.th_lt _ _ l c.2) h.asymm
omit [WellFoundedLT E₀] in
theorem cases₀ (e : E₀) : (∃ x, e = N.pt x) ∨ ∃ q, e = N.th q :=
  N.gen {e | (∃ x, e = N.pt x) ∨ ∃ q, e = N.th q} (fun x => .inl ⟨x, rfl⟩) (fun q _ => .inr ⟨q, rfl⟩) e
theorem rk_pt (x) : rk (N.pt x) < 2 := by
  have h0 : rk (N.pt 0) ≤ 0 := rk_le_of fun e l => by
    rcases cases₀ (N := N) e with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · exact absurd (N.pt_lt.lt_iff_lt.1 l) (by simp)
    · exact absurd l (N.pt_th _ _).asymm
  have h1 : rk (N.pt 1) ≤ 1 := rk_le_of fun e l => by
    rcases cases₀ (N := N) e with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · have : y = 0 := by have := N.pt_lt.lt_iff_lt.1 l; omega
      subst this; exact h0.trans_lt zero_lt_one
    · exact absurd l (N.pt_th _ _).asymm
  have t : (1 : Ordinal.{0}) < 2 := by rw [← one_add_one_eq_two]; exact lt_add_one 1
  fin_cases x
  · exact h0.trans_lt (zero_lt_one.trans t)
  · exact h1.trans_lt t
theorem val_K (hΛ : ω ^ Λ = Λ) {σ : Ordinal.{0}} (s1 : 1 < σ) {q a} (h : Val N Λ q a) : (∀ e, N.C.Par e q → rk e < σ) → K Λ σ a := by
  induction h with
  | pt e => exact fun h => .small (h e .pt)
  | c h _ _ ih1 ih2 =>
    intro g
    exact K.mul hΛ s1 (ih1 fun e he => g e ((par_c N h).2 (.inl he))) ((ih2 fun e he => g e ((par_c N h).2 (.inr he))).add (.small s1))
/-- One value more is allowed as a limit. -/
theorem wrap (hr : ∀ e : E₀, rk e < Λ) {ρ : Ordinal.{0}} (h2 : 2 ≤ ρ) {i} (H : ∀ q a, Val N Λ q a → a < i → (∀ e, N.C.Par e q → rk e < ρ) → rk (N.th q) < ρ)
    {q} (hq : Val N Λ q i) (hp : ∀ e, N.C.Par e q → rk e < ρ) : rk (N.th q) ≤ ρ := by
  refine rk_le_of fun e => ?_
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro l
    rcases cases₀ (N := N) e with ⟨y, rfl⟩ | ⟨q', rfl⟩
    · exact (rk_pt y).trans_le h2
    · rcases th_lt_cases l with ⟨l1, l2⟩ | ⟨e, he, l1⟩
      · obtain ⟨a, ha⟩ := val_ex (N := N) (Λ := Λ) q'
        exact H q' a ha (val_lt hr _ _ _ _ ha hq l1) fun e he => ih e (l2 e he) ((l2 e he).trans l)
      · exact lt_of_le_of_lt (not_lt.1 fun c => absurd (rk_lt.1 c) (not_lt.2 l1)) (hp e he)
theorem two_le (P X) : 2 ≤ R (pt P 1 X) := by
  have s : St (pt P 1 nil) (it P 0 [] 1) := .go [] [] P 0 1 ⟨fun h => absurd trivial h, fun _ => ⟨by simp, by simp⟩⟩
  have h1 : 1 ≤ R (it P 0 [] 1) := Order.one_le_iff_pos.2 (zero_le.trans_lt (R_era [] P 0 P))
  rw [← one_add_one_eq_two]
  exact (Order.add_one_le_of_lt (h1.trans_lt (R_lt s))).trans (R_refl (era' [] P 1 X))

/-- **Collapse.** What stands in a point of kind 1 and realizes more than the value of q brings the rank above ϑ(q), as soon as it is above all points in q. -/
theorem main (hΛ : ω ^ Λ = Λ) (hr : ∀ e : E₀, rk e < Λ) (hR : ∀ V, R V < Λ) : ∀ ρ P X α, R (pt P 1 X) = ρ → Kd 1 (pt P 1 X) → Real Λ X α →
    ∀ q i, Val N Λ q i → i < α → (∀ e, N.C.Par e q → rk e < ρ) → rk (N.th q) < ρ := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ IH =>
  intro P X α hρ kd hX q i hq hi hp
  have fin : {e | N.C.Par e q}.Finite := N.C.par_fin q
  have t0 : ∀ s : Ordinal.{0}, s < ω ^ (s + 1) := fun s => (lt_add_one s).trans_le (right_le_opow _ one_lt_omega0)
  -- with a large V
  have some_V : (∃ S, X = pt S 0 nil ∧ Real Λ S i) ∨ ∃ V X', TS V X X' ∧ Real Λ X' (i + 1) := by
    have hV : ω ^ (ρ + 1) ≤ R (pt nil 0 (pt (pt P 1 X) 0 nil)) := by
      have := opow_le_R [] nil (pt (pt P 1 X) 0 nil)
      rwa [R_leaf, hρ] at this
    exact (hX.inv i hi ρ _ (val_K hΛ (pr1 ρ).2.2 hq fun e he => (hp e he).trans (t0 ρ)) hV (hV.trans (hR _).le)).imp_right fun h => ⟨_, h⟩
  have closed : ∀ g : ℕ → F, (∀ n, In X (g n)) → (∀ n, TransGen In (g (n + 1)) (g n)) → (∀ X', In X X' → ∃ n, X' = g n) → (∀ v, St (pt P 1 X) v → ∃ n, v = pt P 1 (g n)) →
      (∀ S, X ≠ pt S 0 nil) → (∀ C S, X = plug C (pt S 1 nil) → (∀ f ∈ C, 1 ≤ f.2) → False) → rk (N.th q) < ρ := by
    intro g g1 g2 g3 g4 g5 g6
    have up : ∀ n, R (pt P 1 (g n)) < R (pt P 1 (g (n + 1))) := fun n =>
      R_trans (in_st (TransGen.lift (fun X => pt P 1 X) (fun _ _ h => in_plug h [(P, 1)]) (g2 n)))
    obtain ⟨V, X', h1, h2⟩ := some_V.resolve_left fun ⟨S, h, _⟩ => g5 S h
    obtain ⟨n0, rfl⟩ := g3 X' (h1.resolve_right fun ⟨C, S, h, h', _⟩ => g6 C S h h')
    obtain ⟨n1, hn⟩ := pick fin (p := fun e n => rk e < R (pt P 1 (g n))) (fun e he => by
      obtain ⟨v, s, l⟩ := lt_R (hρ ▸ hp e he)
      obtain ⟨n, rfl⟩ := g4 v s
      exact ⟨n + 1, l.trans_lt (up n)⟩) fun e n h => h.trans (up n)
    have r : ∀ k, Real Λ (g (n0 + k)) (i + 1) := fun k => by
      induction k with
      | zero => exact h2
      | succ k ih => exact ih.ups (g2 _)
    have p : ∀ k, ∀ e, N.C.Par e q → rk e < R (pt P 1 (g (n1 + k))) := fun k => by
      induction k with
      | zero => exact hn
      | succ k ih => exact fun e he => (ih e he).trans (up _)
    have s : St (pt P 1 X) (pt P 1 (g (n0 + n1))) := st_of_in (in_plug (g1 _) [(P, 1)])
    have l := hρ ▸ R_lt s
    refine (IH _ l P _ _ rfl (kd_step s kd) (r n1) q i hq (lt_add_one i) ?_).trans l
    rw [add_comm]; exact p n0
  by_cases hn : X = nil
  · subst hn
    rcases some_V with ⟨S, h, _⟩ | ⟨V, X', h | ⟨C, S, h, _⟩, _⟩
    · cases h
    · generalize e : F.nil = Y at h
      cases h <;> exact absurd e nil_ne
    · exact absurd h nil_ne
  obtain ⟨D, S, k, rfl⟩ := ex_last X hn
  have pp : ∀ Z, pt P 1 (plug D Z) = plug (D ++ [(P, 1)]) Z := fun Z => by rw [plug_app]; rfl
  have k1 : k ≤ 1 := (kd_plug.1 kd.2.2).2.2.1
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · cases D with
    | nil =>
      have hS : Real Λ S i := by
        rcases some_V with ⟨S', h, r⟩ | ⟨V, X', h | ⟨C, S', h, _⟩, r⟩
        · cases h; exact r
        · have r := r.le (b := i) le_self_add
          generalize e : plug [] (pt S 0 nil) = Y at h
          cases h with
          | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact r
          | zero P' j B S' n => have := (uniq e).1; cases this
          | go A f B S' i' n => have := (uniq e).2.2; omega
        · have := (uniq h).2.2; omega
      have st : ∀ n, St (pt P 1 (pt S 0 nil)) (rep P 1 S n) := fun n => .zero P 1 [] S n
      have up : ∀ n, R (rep P 1 S n) < R (rep P 1 S (n + 1)) := fun n => R_era [] _ 1 S
      obtain ⟨n, hn⟩ := pick fin (p := fun e n => rk e < R (rep P 1 S n)) (fun e he => by
        obtain ⟨v, s, l⟩ := lt_R (hρ ▸ hp e he)
        suffices ∃ n, v = rep P 1 S n by obtain ⟨n, rfl⟩ := this; exact ⟨n + 1, l.trans_lt (up n)⟩
        generalize e : pt P 1 (plug [] (pt S 0 nil)) = Y at s
        rw [pp] at e
        cases s with
        | top => have := (uniq (D' := []) e).1; cases this
        | zero P' j B S' n =>
          obtain ⟨e1, rfl, _⟩ := uniq e
          cases e1; exact ⟨n, rfl⟩
        | go A B S' i' n => have := (uniq e).2.2; omega) fun e n h => h.trans (up n)
      obtain ⟨P', hP'⟩ : ∃ P', rep P 1 S n = pt P' 1 S := by cases n with | zero => exact ⟨_, rfl⟩ | succ n => exact ⟨_, rfl⟩
      have l : R (pt P' 1 S) < ρ := by rw [← hP', ← hρ]; exact R_lt (st n)
      have kd' : Kd 1 (pt P' 1 S) := hP' ▸ kd_step (st n) kd
      rw [hP'] at hn
      exact (wrap hr (two_le P' S) (fun q' a ha hai hp' => IH _ l P' S i rfl kd' hS q' a ha hai hp') hq hn).trans_lt l
    | cons f B =>
      obtain ⟨Q, j⟩ := f
      refine closed (fun n => plug B (rep Q j S n)) (fun n => .zero Q j B S n) (fun n => in_eraS B _ j S) (fun X' h => ?_) (fun v s => ?_)
        (fun S' h => by have := (uniq (D' := []) h).1; cases this) (fun C S' h _ => by have := (uniq h).2.2; omega)
      · generalize e : plug ((Q, j) :: B) (pt S 0 nil) = Y at h
        cases h with
        | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact ⟨0, rfl⟩
        | zero P' j' B' S' n => obtain ⟨e1, rfl, _⟩ := uniq e; cases e1; exact ⟨n, rfl⟩
        | go A f B S' i' n => have := (uniq e).2.2; omega
      · rw [pp] at s
        generalize e : plug ((Q, j) :: B ++ [(P, 1)]) (pt S 0 nil) = Y at s
        cases s with
        | top => have := (uniq (D' := []) e).1; cases this
        | zero P' j' B' S' n => obtain ⟨e1, rfl, _⟩ := uniq e; cases e1; exact ⟨n, plug_app B [(P, 1)] _⟩
        | go A B S' i' n => have := (uniq e).2.2; omega
  · obtain ⟨A, B, rfl, hm⟩ := ex_max Set.univ 1 D
    obtain ⟨hA, hB⟩ := hm.2 trivial
    cases B with
    | cons f B =>
      have hf : f.2 < 1 := hB f B rfl
      refine closed (fun n => plug (A ++ f :: B) (it S 0 A n)) (fun n => .go A f B S 0 n hA hf) (fun n => in_it S 0 A n _) (fun X' h => ?_) (fun v s => ?_)
        (fun S' h => by have := (uniq (D' := []) h).2.2; omega) (fun C S' h h' => by
          obtain ⟨rfl, _⟩ := uniq h; have := h' f (by simp); omega)
      · generalize e : plug (A ++ f :: B) (pt S 1 nil) = Y at h
        cases h with
        | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact ⟨0, rfl⟩
        | zero P' j' B' S' n => have := (uniq e).2.2; omega
        | go A' f' B' S' i' n h1 h2 =>
          obtain ⟨e1, rfl, e2⟩ := uniq e
          obtain rfl : i' = 0 := by omega
          obtain rfl := split_uniq hA hf (by simpa using h1) (by simpa using h2) e1
          exact ⟨n, by rw [e1]⟩
      · rw [pp] at s
        generalize e : plug (A ++ f :: B ++ [(P, 1)]) (pt S 1 nil) = Y at s
        cases s with
        | top => have := (uniq (D' := []) e).2.2; omega
        | zero P' j' B' S' n => have := (uniq e).2.2; omega
        | go A' B' S' i' n h =>
          obtain ⟨e1, rfl, e2⟩ := uniq e
          obtain rfl : i' = 0 := by omega
          obtain ⟨h1, h2⟩ := h.2 trivial
          cases B' with
          | nil => have := h1 f (by rw [List.append_nil] at e1; rw [← e1]; simp); omega
          | cons f' B' =>
            rw [List.append_assoc, List.cons_append] at e1
            obtain rfl := split_uniq hA hf (by simpa using h1) (by simpa using h2 f' B' rfl) e1
            exact ⟨n, by rw [pp, ← e1, List.append_assoc, List.cons_append]⟩
    | nil =>
      rw [List.append_nil] at *
      set D := A ++ [(P, 1)] with hD
      have hD1 : ∀ f ∈ D, 1 ≤ f.2 := fun f hf => by
        rcases List.mem_append.1 hf with h | h
        · exact hA f h
        · rw [List.mem_singleton.1 h]
      let Y : ℕ → F := fun k => plug D (it S 0 D k)
      have ye : ∀ k, Y (k + 1) = pt P 1 (plug A (pt S 0 (Y k))) := fun k => (pp _).symm
      have st : ∀ k, St (pt P 1 (plug A (pt S 1 nil))) (Y k) := fun k => by
        rw [pp]; have := Step.go (Ok := Max Set.univ) D [] S 0 k ⟨fun h => absurd trivial h, fun _ => ⟨hD1, by simp⟩⟩
        simpa using this
      have up : ∀ k, R (Y k) < R (Y (k + 1)) := fun k => R_trans (in_st (in_it S 0 D k _))
      have grow : ∀ k, ω ^ R (Y k) ≤ R (Y (k + 1)) := fun k => opow_le_R D S (Y k)
      obtain ⟨k0, hk⟩ := pick fin (p := fun e n => rk e < R (Y n)) (fun e he => by
        obtain ⟨v, s, l⟩ := lt_R (hρ ▸ hp e he)
        suffices ∃ n, v = Y n by obtain ⟨n, rfl⟩ := this; exact ⟨n + 1, l.trans_lt (up n)⟩
        rw [pp] at s
        generalize e : plug D (pt S 1 nil) = Z at s
        cases s with
        | top => have := (uniq (D' := []) e).2.2; omega
        | zero P' j' B' S' n => have := (uniq e).2.2; omega
        | go A' B' S' i' n h =>
          obtain ⟨e1, rfl, e2⟩ := uniq e
          obtain rfl : i' = 0 := by omega
          cases B' with
          | nil => rw [List.append_nil] at e1; subst e1; exact ⟨n, by rw [List.append_nil]⟩
          | cons f' B' =>
            have h1 := (h.2 trivial).2 f' B' rfl
            have := hD1 f' (by rw [e1]; simp); omega) fun e n h => h.trans (up n)
      have hV : ω ^ (R (Y k0) + 1) ≤ R (Y (k0 + 2)) := (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt (up k0))).trans (grow _)
      have r : Real Λ (plug A (pt S 0 (Y (k0 + 2)))) (i + 1) := by
        rcases hX.inv i hi (R (Y k0)) (Y (k0 + 2)) (val_K hΛ (pr1 _).2.2 hq fun e he => (hk e he).trans (t0 _)) hV (hV.trans (hR _).le) with ⟨S', h, _⟩ | ⟨X', h | ⟨C, S', h, _, rfl⟩, r⟩
        · have := (uniq (D' := []) h).2.2; omega
        · suffices X' = plug A S by subst this; exact r.ups (in_eraS A S 0 _)
          generalize e : plug A (pt S 1 nil) = Z at h
          cases h with
          | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; rfl
          | zero P' j' B' S' n => have := (uniq e).2.2; omega
          | go A' f' B' S' i' n h1 h2 =>
            obtain ⟨e1, rfl, e2⟩ := uniq e
            have := hA f' (by rw [e1]; simp); omega
        · obtain ⟨rfl, rfl, _⟩ := uniq h; exact r
      have l : R (Y (k0 + 3)) < ρ := hρ ▸ R_lt (st _)
      have kd' := kd_step (st (k0 + 3)) kd
      rw [ye (k0 + 2)] at l kd'
      refine (IH _ l P _ _ rfl kd' r q i hq (lt_add_one i) fun e he => ?_).trans l
      rw [← ye]
      exact (((hk e he).trans (up _)).trans (up _)).trans (up _)

variable (N) in
include N in
/-- Every element of the nested collapse lies below the rank of a word. -/
theorem all_below (hΛ : ω ^ Λ = Λ) (hr : ∀ e : E₀, rk e < Λ) (hR : ∀ V, R V < Λ) : ∀ e : E₀, ∃ V, Kd 1 V ∧ rk e < R V := by
  refine N.gen {e | ∃ V, Kd 1 V ∧ rk e < R V} (fun x => ⟨pt nil 1 nil, ⟨trivial, le_rfl, trivial⟩, (rk_pt x).trans_le (two_le _ _)⟩) fun q hq => ?_
  obtain ⟨V, kV, hV⟩ : ∃ V, Kd 1 V ∧ ∀ e, N.C.Par e q → rk e < R V := by
    rcases Set.eq_empty_or_nonempty {e | N.C.Par e q} with h | h
    · exact ⟨nil, trivial, fun e he => absurd (show e ∈ {e | N.C.Par e q} from he) (by rw [h]; simp)⟩
    · obtain ⟨m, hm, hm'⟩ := Set.exists_max_image _ id (N.C.par_fin q) h
      obtain ⟨V, k, l⟩ := hq m hm
      exact ⟨V, k, fun e he => lt_of_le_of_lt (not_lt.1 fun c => absurd (rk_lt.1 c) (not_lt.2 (hm' e he))) l⟩
  obtain ⟨i, hi⟩ := val_ex (N := N) (Λ := Λ) q
  have hV' : ω ^ (R V + 1) ≤ R (pt nil 0 (pt V 0 nil)) := by have := opow_le_R [] nil (pt V 0 nil); rwa [R_leaf] at this
  have k1 := (val_K hΛ (pr1 (R V)).2.2 hi fun e he => (hV e he).trans ((lt_add_one _).trans_le (right_le_opow _ one_lt_omega0))).add (.small (pr1 (R V)).2.2)
  obtain ⟨X, kX, hX⟩ := real_of_K hΛ (V := pt nil 0 (pt V 0 nil)) k1 ⟨trivial, by omega, kV, by omega, trivial⟩ hV'
  exact ⟨pt V 1 X, ⟨kV, le_rfl, kX⟩, main hΛ hr hR _ V X _ rfl ⟨kV, le_rfl, kX⟩ hX q i hi (lt_add_one i) fun e he => (hV e he).trans (R_era [] V 1 X)⟩
end col

/-! ## The word 0 3 is above all words with jumps at most 2 -/
def cp (Z : F) : ℕ → F | 0 => nil | a + 1 => pt (cp Z a) 1 Z
def U (m : ℕ) : ℕ → F | 0 => nil | n + 1 => cp (U m n) m
def sz : F → ℕ | nil => 0 | pt S _ X => sz S + sz X + 1
theorem emb_U : ∀ V, Kd 1 V → ∀ m n a, sz V ≤ m → sz V ≤ n → sz V ≤ a → Emb none V (cp (U m n) a) := by
  intro V
  induction V with
  | nil => exact fun _ _ _ _ _ _ _ => .bot _
  | pt S k X ihS ihX =>
    intro h m n a h1 h2 h3
    simp only [sz] at h1 h2 h3
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact .pt (ihS h.1 m (n + 1) a (by omega) (by omega) (by omega)) h.2.1 (.of _ (ihX h.2.2 m n m (by omega) (by omega) (by omega)))
theorem rep_cp (Z m) : rep nil 1 Z m = cp Z (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep, ih]; rfl
theorem tower (m n) : ∀ C, ReflTransGen St (plug C (it nil 1 [] (n + 1))) (plug C (pt (U m n) 0 nil)) := by
  induction n with
  | zero => exact fun C => low C nil (Nat.zero_le 1)
  | succ n ih =>
    intro C
    refine (ih ((nil, 1) :: C)).trans ((ReflTransGen.single (.zero nil 1 C (U m n) m)).trans ?_)
    rw [rep_cp]
    exact (era' C (cp (U m n) m) 1 (U m n)).trans (low C _ (Nat.zero_le 1))
theorem below_start {V} (h : Kd 1 V) : R V < R (start 1) := by
  have h1 : R V ≤ R (U (sz V) (sz V + 1)) := R_emb (.of _ (emb_U V h _ _ _ le_rfl le_rfl le_rfl))
  have h2 := h1.trans_lt (R_era [] (U (sz V) (sz V + 1)) 0 nil)
  have h3 := h2.trans_le (R_refl (tower (sz V) (sz V + 1) []))
  have h4 := h3.trans_le ((right_le_opow _ one_lt_omega0).trans (opow_le_R [] nil _))
  refine h4.trans (R_lt ?_)
  exact .go [] [(nil, 0)] nil 1 _ ⟨fun h => absurd trivial h, fun _ => ⟨by simp, fun f B e => by cases e; exact Nat.zero_lt_succ _⟩⟩

/-- **No bound: the word 0 3 has exactly the size of F nested twice**, over two points. -/
theorem start_eq {E : Type} [LinearOrder E] [WellFoundedLT E] (Q : Col FF (Fin 2) E) : (ends (start 1)).rank = typeLT E := by
  refine le_antisymm (start_le Q) (not_lt.1 fun c => ?_)
  obtain ⟨E₁, _, _, ⟨N⟩⟩ := Q.two
  obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
  set M := max (typeLT E) (⨆ V : F, R V)
  have hM : M < veblen 1 (M + 1) := (lt_add_one M).trans_le (right_le_veblen _ _)
  obtain ⟨V, k, l⟩ := all_below N (Λ := veblen 1 (M + 1)) (by rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one _)
    (fun e => ((typein_lt_type _ e).trans_le (le_max_left _ _)).trans hM) (fun V => ((Ordinal.le_iSup R V).trans (le_max_right _ _)).trans_lt hM) e
  exact absurd (l.trans (below_start k)) (by rw [show rk e = R (start 1) from he]; exact lt_irrefl _)
/-- The same for every bound of at least 2 on the kind 1, finite or not. -/
theorem start_bd {m : ℕ → ℕ∞} (hm : 2 ≤ m 1) {E : Type} [LinearOrder E] [WellFoundedLT E] (Q : Col FF (Fin 2) E) :
    (ends_bd m (start 1)).rank = typeLT E := by
  obtain ⟨b, h⟩ := (RoadFootTwoEnough.top_rank hm).1 (ends (start 1))
  rw [← start_eq Q]; exact h
/-- Such a collapse exists. -/
theorem exists_size : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col FF (Fin 2) E) ∧
    ∀ m : ℕ → ℕ∞, 2 ≤ m 1 → (ends_bd m (start 1)).rank = typeLT E := by
  obtain ⟨E, _, _, ⟨Q⟩, -⟩ := ex_size
  exact ⟨E, inferInstance, inferInstance, ⟨Q⟩, fun _ hm => start_bd hm Q⟩
end LogicUnity.CrossRepo.RoadFootRankLow
