import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdDbl
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdFour

/-!
# None of the four relations can be left out

`Kp r h g k`: the map g of an iterate of (order, +, ·) into itself keeps the facts of the kind k, true and false ones, for all points ("closed": for letters).
For each of the kinds +, ·, closed, powers there is a map that keeps the six other kinds and is no renaming of the seeds:
* `add_needed`: all coefficients except the first one are doubled. So x + y = z cannot be recovered from order, products, indecomposable and closed points and powers.
* `mul_needed`: ω^n ↦ ω^(n+1) for the finite n ≥ 2, extended to sums.
* `closed_needed` (if there is a seed): the letters κ·f are moved to κ·(1 + f), where κ is a seed; on names, a first exponent 0 is added after the seed.
* `power_needed`: all exponents j of the letters are raised by one.
`kp_copy`: such maps carry the copies of all patterns without facts of the kind k to copies. So **the level without one of these relations fails recovery**.
With `four_iff`: for recovery {+, ·, closed, powers} is a smallest set of relations.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasSum (Tm ev ex Fine Over supp over_supp ex_right val_append)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val val_norm norm norm_dec Nm nf nf_idem nf_iff nlt ren)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The fact of the kind k for three points. -/
def fc (k : ℕ) (p q t : (times r h).Iter I) : Prop :=
  if k = 0 then p < q else if k = 1 then Add r h p q t else if k = 2 then Mul r h p q t else if k = 3 then IndA r h p
    else if k = 4 then IndM r h p else if k = 5 then ClT r h p else PwT r h p q t

theorem yt_fc {n : ℕ} (x : Fin n → (times r h).Iter I) (c : Cd) (hc : In n c) :
    yt r h x c hc ↔ fc r h c.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) := Iff.rfl

/-- **The map keeps the facts of the kind k**, true and false ones. -/
def Kp (g : (times r h).Iter I → (times r h).Iter I) (k : ℕ) : Prop :=
  ∀ p q t, (k = 5 → IndA r h p ∧ IndM r h p) → (fc r h k (g p) (g q) (g t) ↔ fc r h k p q t)

/-- The map is a renaming of the seeds. -/
def Shift (g : (times r h).Iter I → (times r h).Iter I) : Prop := ∃ σ : I → I, StrictMono σ ∧ ∀ N, g (ptx r h N) = ptx r h (rnx σ N)

/-- **Such maps carry copies to copies**, if the pattern has no facts of the kind k. -/
theorem kp_copy {g : (times r h).Iter I → (times r h).Iter I} {k : ℕ} (H : ∀ i < 7, i ≠ k → Kp r h g i) {D : Dat} (G : Good D) (no : ∀ f ∈ D.2, f.1.1 ≠ k)
    {x : Fin D.1 → (times r h).Iter I} (hx : CopT r h D x) : CopT r h D (g ∘ x) := by
  intro f hf hc
  rw [← hx f hf hc, yt_fc, yt_fc]
  obtain ⟨k7, -, o5, -⟩ := G.2.2 f hf
  refine H _ k7 (no f hf) _ _ _ fun k => ?_
  have l := o5 k
  exact ⟨(hx _ l.1 ⟨hc.1, hc.1, hc.1⟩).mpr rfl, (hx _ l.2 ⟨hc.1, hc.1, hc.1⟩).mpr rfl⟩

/-! ### Maps from maps of names -/

theorem mk_map {f : Tx I → Tx I} (H : ∀ N N', ptx r h (f N) < ptx r h (f N') ↔ ptx r h N < ptx r h N') :
    ∃ g : (times r h).Iter I → (times r h).Iter I, StrictMono g ∧ ∀ N, g (ptx r h N) = ptx r h (f N) := by
  choose nm hnm using ptx_onto r h (I := I)
  have e (N : Tx I) : ptx r h (f (nm (ptx r h N))) = ptx r h (f N) := by
    refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_) <;> rw [H, hnm] at l <;> exact lt_irrefl _ l
  refine ⟨fun p => ptx r h (f (nm p)), fun p q l => ?_, e⟩
  rw [H, hnm, hnm]; exact l

/-- An increasing map that fixes 2 and the letters and keeps "indecomposable for sums" keeps all facts except, perhaps, sums and products. -/
theorem fix_keep {g : (times r h).Iter I → (times r h).Iter I} (mono : StrictMono g) (hl : ∀ t : Nm I, g (ptx r h [[t]]) = ptx r h [[t]])
    (h2 : g (ptx r h [[], []]) = ptx r h [[], []]) (hA : ∀ p, IndA r h (g p) ↔ IndA r h p) {k : ℕ} (k7 : k < 7) (k1 : k ≠ 1) (k2 : k ≠ 2) : Kp r h g k := by
  have im (p : (times r h).Iter I) : IndM r h p ↔ p = ptx r h [[], []] ∨ ∃ t : Nm I, p = ptx r h [[t]] := by
    obtain ⟨N, rfl⟩ := ptx_onto r h p
    constructor
    · intro m
      rcases (isM_iff r h N).mp ((indM_iff r h N).mp m) with e | ⟨-, -, t, -, e⟩
      exacts [.inl e, .inr ⟨t, e⟩]
    · rintro (e | ⟨t, e⟩) <;> rw [e]
      exacts [indM_two r h, indM_let r h t]
  have back {p : (times r h).Iter I} {t : Nm I} (e : g p = ptx r h [[t]]) : p = ptx r h [[t]] := mono.injective (e.trans (hl t).symm)
  intro p q t h5
  have cases : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact mono.lt_iff_lt
  · exact hA p
  · change IndM r h (g p) ↔ IndM r h p
    rw [im, im]
    constructor
    · rintro (e | ⟨t, e⟩)
      exacts [.inl (mono.injective (e.trans h2.symm)), .inr ⟨t, back e⟩]
    · rintro (e | ⟨t, e⟩)
      exacts [.inl (e ▸ h2), .inr ⟨t, by rw [e, hl]⟩]
  · obtain ⟨t, -, e⟩ := (letter_iff r h p).mp (h5 rfl)
    change ClT r h (g p) ↔ ClT r h p
    rw [e, hl]
  · change PwT r h (g p) (g q) (g t) ↔ PwT r h p q t
    constructor
    · rintro ⟨a, j, e1, e2, e3⟩; exact ⟨a, j, back e1, back e2, back e3⟩
    · rintro ⟨a, j, e1, e2, e3⟩; exact ⟨a, j, by rw [e1, hl], by rw [e2, hl], by rw [e3, hl]⟩

/-- A map of letters that keeps their order keeps the facts of the kinds 0 to 4. -/
theorem gx_keep {G : Nm I → Nm I} (hG : ∀ a b, nlt (G a) (G b) = true ↔ nlt a b = true) {g : (times r h).Iter I → (times r h).Iter I}
    (e : ∀ N, g (ptx r h N) = ptx r h (gx G N)) {k : ℕ} (k5 : k < 5) : Kp r h g k := by
  intro p q t _
  obtain ⟨A, rfl⟩ := ptx_onto r h p
  obtain ⟨B, rfl⟩ := ptx_onto r h q
  obtain ⟨C, rfl⟩ := ptx_onto r h t
  let N (i : ℕ) : Tx I := if i = 0 then A else if i = 1 then B else C
  have hc : In 3 (k, 0, 1, 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 := yt_tst r h (N := N) (x := fun a : Fin 3 => ptx r h (N a)) (fun _ => rfl) hc k5
  have h2 := yt_tst r h (N := fun i => gx G (N i)) (x := fun a : Fin 3 => ptx r h (gx G (N a))) (fun _ => rfl) hc k5
  rw [e, e, e]
  exact h2.trans ((tst_gx hG N _).trans h1.symm)

theorem gx_map {G : Nm I → Nm I} (hG : ∀ a b, nlt (G a) (G b) = true ↔ nlt a b = true) :
    ∃ g : (times r h).Iter I → (times r h).Iter I, ∀ N, g (ptx r h N) = ptx r h (gx G N) := by
  obtain ⟨g, -, e⟩ := mk_map r h (f := gx G) fun N N' => by
    rw [← cmpx_iff, ← cmpx_iff]
    exact tst_gx hG (fun i => if i = 0 then N else N') (0, 0, 1, 1)
  exact ⟨g, e⟩

/-! ### Without powers -/

theorem val_up : ∀ l : List ℕ, val.{0} (l.map (· + 1)) = ω * val l
  | [] => (mul_zero _).symm
  | k :: l => by
    rw [List.map_cons, val, val, val_up l, mul_add]
    congr 1
    exact pow_succ' _ _

/-- All exponents j are raised by one. -/
def upj (t : Nm I) : Nm I := (t.1, (norm t.2).map (· + 1))

omit [LinearOrder I] in
theorem upj_val (t : Nm I) : val.{0} (upj t).2 = ω * val t.2 := by rw [upj, val_up, val_norm]

theorem upj_nlt (a b : Nm I) : nlt (upj a) (upj b) = true ↔ nlt a b = true := by
  have m (x y : Ordinal.{0}) : ω * x < ω * y ↔ x < y := mul_lt_mul_iff_right₀ omega0_pos
  rw [nlt_iff, nlt_iff]
  have e1 := upj_val a
  have e2 := upj_val b
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp only [upj] at e1 e2 ⊢
  · rw [e1, e2, m]
  · rw [e1, e2, m]

/-- **Powers by marks cannot be left out.** -/
theorem power_needed : ∃ g : (times r h).Iter I → (times r h).Iter I, (∀ k < 7, k ≠ 6 → Kp r h g k) ∧ ¬ Shift r h g := by
  obtain ⟨g, e⟩ := gx_map r h (I := I) upj_nlt
  have n (t : Nm I) : nf (upj t) = upj t := (nf_iff _).mpr (List.pairwise_map.mpr ((norm_dec t.2).imp fun {a b} (l : a ≥ b) => Nat.succ_le_succ l))
  refine ⟨g, fun k k7 k6 => ?_, ?_⟩
  · by_cases c : k < 5
    · exact gx_keep r h upj_nlt e c
    obtain rfl : k = 5 := by omega
    intro p q t h5
    obtain ⟨a, na, rfl⟩ := (letter_iff r h p).mp (h5 rfl)
    change ClT r h (g _) ↔ ClT r h _
    rw [e, let_cl r h na]
    refine (let_cl r h (n a)).trans ?_
    have : norm a.2 = a.2 := congrArg Prod.snd na
    simp [upj, this]
  · rintro ⟨σ, -, s⟩
    have := (e [[fn 1]]).symm.trans (s [[fn 1]])
    have := (let_eq r h (n (fn 1)) (show nf (ren σ (fn 1)) = ren σ (fn 1) from congrArg (ren σ) (fn_nf 1))).mp this
    have : ([1] : List ℕ) = [0] := congrArg Prod.snd this
    simp at this

/-! ### Without closed points -/

/-- After a seed a first exponent 0 is added. -/
def sdj : Nm I → Nm I
  | (none, l) => (none, norm l)
  | (some i, l) => (some i, norm (0 :: l))

omit [LinearOrder I] in
theorem sdj_nf (t : Nm I) : nf (sdj t) = sdj t := by
  obtain ⟨_ | i, l⟩ := t
  exacts [nf_idem (none, l), nf_idem (some i, 0 :: l)]

omit [LinearOrder I] in
theorem sdj_some (i : I) (l : List ℕ) : val.{0} (sdj (some i, l)).2 = W 0 + val l := by rw [sdj, val_norm, val]

theorem sdj_nlt (a b : Nm I) : nlt (sdj a) (sdj b) = true ↔ nlt a b = true := by
  rw [nlt_iff, nlt_iff]
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b
  · simp only [sdj, val_norm]
  · exact Iff.rfl
  · exact Iff.rfl
  · have e1 := sdj_some i l
    have e2 := sdj_some j l'
    simp only [sdj] at e1 e2 ⊢
    rw [e1, e2, add_lt_add_iff_left]

omit [LinearOrder I] in
theorem sdj_fst (t : Nm I) : (sdj t).1 = t.1 := by obtain ⟨_ | i, l⟩ := t <;> rfl

theorem sdj_em {t m t' : Nm I} (nm : nf m = m) (n' : nf t' = t') : Em (sdj t) (sdj m) (sdj t') ↔ Em t m t' := by
  refine exists_congr fun j => and_congr ?_ ?_
  · have f : sdj (fn (I := I) j) = fn j := fn_nf j
    constructor
    · intro e
      obtain ⟨o, l⟩ := m
      have o0 : o = none := (sdj_fst (o, l)).symm.trans (congrArg Prod.fst e)
      subst o0
      exact nm.symm.trans e
    · rintro rfl; exact f
  · rw [mj_iff (sdj_nf t'), mj_iff n', sdj_fst, sdj_fst]
    refine and_congr_right fun e => ?_
    obtain ⟨o, l⟩ := t
    obtain ⟨o', l'⟩ := t'
    simp only at e
    subst e
    cases o' with
    | none => simp only [sdj, val_norm]
    | some i => rw [sdj_some, sdj_some, add_assoc, add_right_inj]

/-- **"Closed" cannot be left out**, if there is a seed. -/
theorem closed_needed (i : I) : ∃ g : (times r h).Iter I → (times r h).Iter I, (∀ k < 7, k ≠ 5 → Kp r h g k) ∧ ¬ Shift r h g := by
  obtain ⟨g, e⟩ := gx_map r h (I := I) sdj_nlt
  have eL (t : Nm I) : g (ptx r h [[t]]) = ptx r h [[sdj t]] := e _
  have low {k : ℕ} (c : k < 5) := gx_keep r h sdj_nlt e c
  refine ⟨g, fun k k7 k5 => ?_, ?_⟩
  · by_cases c : k < 5
    · exact low c
    obtain rfl : k = 6 := by omega
    intro p q t _
    change PwT r h (g p) (g q) (g t) ↔ PwT r h p q t
    -- the three points are letters
    have lt {p : (times r h).Iter I} (H : ∃ a, g p = ptx r h [[a]]) : ∃ a, nf a = a ∧ p = ptx r h [[a]] := by
      obtain ⟨a, ea⟩ := H
      refine (letter_iff r h p).mp ⟨(low (k := 3) (by norm_num) p p p (by norm_num)).mp ?_, (low (k := 4) (by norm_num) p p p (by norm_num)).mp ?_⟩
      · change IndA r h (g p); rw [ea]; exact indA_one r h _
      · change IndM r h (g p); rw [ea]; exact indM_let r h _
    constructor
    · intro H
      obtain ⟨x, j, e1, e2, e3⟩ := H
      obtain ⟨a, na, rfl⟩ := lt ⟨_, e1⟩
      obtain ⟨b, nb, rfl⟩ := lt ⟨_, e2⟩
      obtain ⟨c, nc, rfl⟩ := lt ⟨_, e3⟩
      have H : PwT r h (g (ptx r h [[a]])) (g (ptx r h [[b]])) (g (ptx r h [[c]])) := ⟨x, j, e1, e2, e3⟩
      rw [eL, eL, eL, let_pw r h (sdj_nf a) (sdj_nf b) (sdj_nf c), sdj_em nb nc] at H
      exact (let_pw r h na nb nc).mpr H
    · rintro ⟨x, j, rfl, rfl, rfl⟩
      rw [ptx_nf r h x, eL, eL, eL, let_pw r h (sdj_nf _) (sdj_nf _) (sdj_nf _), sdj_em (fn_nf j) (show nf (mj j x) = mj j x from nf_idem _)]
      refine ⟨j, rfl, (mj_iff (nf_idem _)).mpr ⟨rfl, ?_⟩⟩
      have := ((mj_iff (t := x) (t' := mj j x) (nf_idem _)).mp rfl).2
      refine Eq.trans ?_ this
      congr 1
      exact val_norm x.2
  · rintro ⟨σ, -, s⟩
    have := (e [[(some i, [])]]).symm.trans (s [[(some i, [])]])
    have := (let_eq r h (sdj_nf (some i, [])) (show nf (ren σ (some i, [])) = ren σ (some i, []) from rfl)).mp this
    have : ([0] : List ℕ) = [] := congrArg Prod.snd this
    simp at this

/-! ### Without products -/

/-- The exponents ω^n with finite n ≥ 2 get one more unit. -/
def ps1 (L : Tm I) : Tm I := if (∀ t ∈ L, nf t = fn 0) ∧ 2 ≤ L.length then fn 0 :: L else L

open Classical in
noncomputable def ps1o (e : Ordinal.{u}) : Ordinal.{u} := if 2 ≤ e ∧ e < ω then e + 1 else e

theorem ps1o_strict : StrictMono ps1o.{u} := by
  intro a b l
  have two : (2 : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) := rfl
  unfold ps1o
  by_cases hb : b < ω
  · obtain ⟨m, rfl⟩ := lt_omega0.mp hb
    obtain ⟨n, rfl⟩ := lt_omega0.mp (l.trans hb)
    have l : n < m := by exact_mod_cast l
    rw [two]
    simp only [Nat.cast_le, natCast_lt_omega0, and_true]
    split_ifs <;> norm_cast <;> omega
  · rw [if_neg (show ¬ (2 ≤ b ∧ b < ω) from fun c => hb c.2)]
    split_ifs with c
    · obtain ⟨n, rfl⟩ := lt_omega0.mp c.2
      exact lt_of_lt_of_le (by exact_mod_cast natCast_lt_omega0 (n+1)) (not_lt.mp hb)
    · exact l

variable {F : Finset I} {s : I → Pt θ}

omit [LinearOrder I] in
theorem ev_zero (L : Tm I) (H : ∀ t ∈ L, ω ^ ex s t = 1) (o : ∀ t ∈ L, ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i) : ev s L = (L.length : Ordinal.{u}) := by
  rw [ev_ex o]
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, H t List.mem_cons_self, ih (fun x hx => H x (List.mem_cons_of_mem _ hx)) fun x hx => o x (List.mem_cons_of_mem _ hx),
      List.length_cons, Nat.add_comm, Nat.cast_add, Nat.cast_one]

theorem ps1_ev (g : Fine h F s) {L : Tm I} (o : ∀ t ∈ L, Over F t) : ev s (ps1 L) = ps1o (ev s L) := by
  have o' : ∀ t ∈ L, ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i := fun t ht i hi => (g.1 i (o t ht i hi)).1
  have z0 : ex s (fn 0 : Nm I) = 0 := rfl
  by_cases c : ∀ t ∈ L, nf t = fn 0
  · have e : ev s L = (L.length : Ordinal.{u}) := ev_zero L (fun t ht => by rw [← MainMeasSum.ex_nf, c t ht, z0, opow_zero]) o'
    by_cases d : 2 ≤ L.length
    · rw [ps1, if_pos ⟨c, d⟩, ps1o, if_pos ⟨by rw [e]; exact_mod_cast d, by rw [e]; exact natCast_lt_omega0 _⟩, ev, e]
      have : MainMeasSum.term s (fn 0 : Nm I) = 1 := opow_zero _
      rw [this, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
    · rw [ps1, if_neg fun x => d x.2, ps1o, if_neg fun x => d ?_]
      have := x.1; rw [e] at this; exact_mod_cast this
  · rw [ps1, if_neg fun x => c x.1, ps1o, if_neg]
    push Not at c
    obtain ⟨t, ht, ne⟩ := c
    rintro ⟨-, l⟩
    refine absurd (MainMeasPat.term_le_ev s ht) (not_le.mpr (l.trans_le ?_))
    rw [term_ex (o' t ht)]
    conv_lhs => rw [← opow_one ω]
    refine opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr ?_)
    rcases nlt_tri (fn_nf (I := I) 0) (nf_idem t) with k | k | k
    · have := (ex_right h g (fn 0) (nf t) (fun i hi => absurd hi (by simp [fn])) (o t ht)).mp k
      rwa [z0, MainMeasSum.ex_nf] at this
    · exact absurd k.symm ne
    · obtain ⟨i, hi, -⟩ := below_fn (nf_idem t) k
      exact absurd hi (Nat.not_lt_zero _)

theorem supp_flat {f : Tm I → Tm I} (H : ∀ L, supp (f L) ⊆ supp L) (N : Tx I) : supp (N.map f).flatten ⊆ supp N.flatten := by
  intro i hi
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
  obtain ⟨t, ht, e⟩ := hi
  obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
  exact supp_mono (fun x hx => List.mem_flatten.mpr ⟨K, hK, hx⟩) (H K (over_supp _ ht i e))

theorem ps1_supp (L : Tm I) : supp (ps1 L) ⊆ supp L := by
  unfold ps1
  split_ifs
  · intro i hi
    rw [supp, List.mem_toFinset, List.mem_filterMap] at hi ⊢
    obtain ⟨t, ht, e⟩ := hi
    rcases List.mem_cons.mp ht with rfl | ht
    · exact absurd e (by simp [fn])
    · exact ⟨t, ht, e⟩
  · exact fun _ hi => hi

theorem ps1_lt (N N' : Tx I) : ptx r h (N.map ps1) < ptx r h (N'.map ps1) ↔ ptx r h N < ptx r h N' := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h N N' []
  rw [lt_fine r h g a b, lt_fine r h g ((supp_flat ps1_supp N).trans a) ((supp_flat ps1_supp N').trans b)]
  have o : Op {q : P2.{u} | ∃ e, q = (e, ps1o e)} := by
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
    exact ps1o_strict.lt_iff_lt.symm
  have m {N : Tx I} (a : supp N.flatten ⊆ F) : ((evx s N, evx s (N.map ps1)) : P2.{u}) ∈ Su {q : P2.{u} | ∃ e, q = (e, ps1o e)} := by
    have e : evx s (N.map ps1) = (N.map fun L => ω ^ ev s (ps1 L)).sum := by rw [evx, List.map_map]; rfl
    rw [e]
    exact Su.of_names fun L hL => ⟨_, Prod.ext rfl (ps1_ev h g (over_fl a L hL))⟩
  exact (Su.op o _ (m a) _ (m b)).symm

/-- **Products cannot be left out.** -/
theorem mul_needed : ∃ g : (times r h).Iter I → (times r h).Iter I, (∀ k < 7, k ≠ 2 → Kp r h g k) ∧ ¬ Shift r h g := by
  obtain ⟨g, mono, e⟩ := mk_map r h (f := List.map ps1) (ps1_lt r h (I := I))
  have one (t : Nm I) : ps1 [t] = [t] := if_neg fun c => absurd c.2 (by simp)
  have nil : ps1 ([] : Tm I) = [] := if_neg fun c => absurd c.2 (by simp)
  have inj {A B : Tx I} : ptx r h (A.map ps1) = ptx r h (B.map ps1) ↔ ptx r h A = ptx r h B := by rw [← e, ← e, mono.injective.eq_iff]
  refine ⟨g, fun k k7 k2 => ?_, ?_⟩
  · by_cases k1 : k = 1
    · subst k1
      intro p q t _
      obtain ⟨A, rfl⟩ := ptx_onto r h p
      obtain ⟨B, rfl⟩ := ptx_onto r h q
      obtain ⟨C, rfl⟩ := ptx_onto r h t
      change Add r h (g _) (g _) (g _) ↔ Add r h _ _ _
      rw [e, e, e, addx_iff, addx_iff, addx, addx, ← List.map_append, inj]
    · refine fix_keep r h mono (fun t => by rw [e, List.map_cons, one]; rfl) (by rw [e, List.map_cons, List.map_cons, nil]; rfl) (fun p => ?_) k7 k1 k2
      obtain ⟨N, rfl⟩ := ptx_onto r h p
      rw [e]
      constructor
      · intro H
        obtain ⟨L', hL, e1⟩ := (isA_iff r h _).mp ((indA_iff r h _).mp H)
        obtain ⟨L, -, rfl⟩ := List.mem_map.mp hL
        rw [inj.mp (show ptx r h (N.map ps1) = ptx r h ([L].map ps1) from e1)]
        exact indA_one r h L
      · intro H
        obtain ⟨L, -, e1⟩ := (isA_iff r h _).mp ((indA_iff r h _).mp H)
        rw [inj.mpr e1]
        exact indA_one r h (ps1 L)
  · rintro ⟨σ, -, s⟩
    have := (e [[fn 0, fn 0]]).symm.trans (s [[fn 0, fn 0]])
    have p : ps1 ([fn 0, fn 0] : Tm I) = [fn 0, fn 0, fn 0] := if_pos ⟨by simp [fn_nf], by simp⟩
    rw [List.map_cons, p] at this
    obtain ⟨F, s, f, a, b, -⟩ := three r h ([[fn 0, fn 0, fn 0]] : Tx I) [[fn 0, fn 0]] []
    have := (eq_fine r h f a b).mp this
    have t0 : MainMeasSum.term s (fn 0 : Nm I) = 1 := opow_zero _
    rw [evx_one, evx_one, opow_right_inj one_lt_omega0] at this
    simp only [ev, t0, add_zero] at this
    norm_num at this

/-! ### Without sums -/

/-- The name of `Dd`. -/
def dn : Tx I → Tx I
  | [] => []
  | L :: N => if cmpx N [L ++ [fn 0]] then L :: L :: dn N else dn N

/-- The name of `Ch`. -/
def cn : Tx I → Tx I
  | [] => []
  | L :: N => if cmpx N [L] then L :: dn N else if cmpx N [L ++ [fn 0]] then L :: cn N else cn N

theorem dn_sub (N : Tx I) : dn N ⊆ N := by
  induction N with
  | nil => exact fun _ hK => hK
  | cons L N ih =>
    unfold dn
    split_ifs
    · intro K hK
      rcases List.mem_cons.mp hK with rfl | hK
      · exact List.mem_cons_self
      rcases List.mem_cons.mp hK with rfl | hK
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hK)
    · exact fun K hK => List.mem_cons_of_mem _ (ih hK)

theorem cn_sub (N : Tx I) : cn N ⊆ N := by
  induction N with
  | nil => exact fun _ hK => hK
  | cons L N ih =>
    unfold cn
    split_ifs
    · exact fun K hK => (List.mem_cons.mp hK).elim (fun e => e ▸ List.mem_cons_self) fun hK => List.mem_cons_of_mem _ (dn_sub N hK)
    · exact fun K hK => (List.mem_cons.mp hK).elim (fun e => e ▸ List.mem_cons_self) fun hK => List.mem_cons_of_mem _ (ih hK)
    · exact fun K hK => List.mem_cons_of_mem _ (ih hK)

theorem flat_sub {A B : Tx I} (H : A ⊆ B) : supp A.flatten ⊆ supp B.flatten := supp_mono fun t ht => by
  obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
  exact List.mem_flatten.mpr ⟨L, H hL, ht⟩

include r in
/-- The two tests for the first summand. -/
theorem front (g : Fine h F s) {L : Tm I} {N : Tx I} (a : supp (L :: N).flatten ⊆ F) : (cmpx N [L ++ [fn 0]] = true ↔ evx s N < ω ^ (ev s L + 1)) ∧
    (cmpx N [L] = true ↔ evx s N < ω ^ ev s L) ∧ supp N.flatten ⊆ F := by
  have aN : supp N.flatten ⊆ F := (flat_sub (List.subset_cons_self L N)).trans a
  have aL : supp ([L] : Tx I).flatten ⊆ F := (flat_sub (by simp)).trans a
  have a1 : supp ([L ++ [fn 0]] : Tx I).flatten ⊆ F := by
    refine subset_trans ?_ aL
    intro i hi
    rw [supp, List.mem_toFinset, List.mem_filterMap] at hi ⊢
    obtain ⟨t, ht, e⟩ := hi
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton] at ht ⊢
    rcases ht with ht | rfl
    · exact ⟨t, ht, e⟩
    · exact absurd e (by simp [fn])
  have t0 : MainMeasSum.term s (fn 0 : Nm I) = 1 := opow_zero _
  refine ⟨?_, ?_, aN⟩
  · rw [cmpx_iff r h, lt_fine r h g aN a1, evx_one, MainMeasSum.ev_append, ev, ev, t0, add_zero]
  · rw [cmpx_iff r h, lt_fine r h g aN aL, evx_one]

include r in
theorem dn_ev (g : Fine h F s) : ∀ {N : Tx I}, supp N.flatten ⊆ F → evx s (dn N) = Dd (evx s N)
  | [], _ => Dd_zero.symm
  | L :: N, a => by
    obtain ⟨h1, -, aN⟩ := front r h g a
    have ih := dn_ev g aN
    rw [evx_cons, dn]
    split_ifs with c
    · rw [evx_cons, evx_cons, ih, Dd_front (h1.mp c)]
    · rw [ih, add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) (not_lt.mp (h1.not.mp c))]

include r in
theorem cn_ev (g : Fine h F s) : ∀ {N : Tx I}, supp N.flatten ⊆ F → evx s (cn N) = Ch (evx s N)
  | [], _ => Ch_zero.symm
  | L :: N, a => by
    obtain ⟨h1, h2, aN⟩ := front r h g a
    have ih := cn_ev g aN
    rw [evx_cons, cn]
    split_ifs with c d
    · rw [evx_cons, dn_ev r h g aN, Ch_front (h2.mp c)]
    · rw [evx_cons, ih, Ch_front' (not_lt.mp (h2.not.mp c)) (h1.mp d)]
    · rw [ih, add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) (not_lt.mp (h1.not.mp d))]

theorem cn_lt (N N' : Tx I) : ptx r h (cn N) < ptx r h (cn N') ↔ ptx r h N < ptx r h N' := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h N N' []
  rw [lt_fine r h g a b, lt_fine r h g ((flat_sub (cn_sub N)).trans a) ((flat_sub (cn_sub N')).trans b), cn_ev r h g a, cn_ev r h g b, Ch_strict.lt_iff_lt]

/-- **Sums cannot be left out**, although order and products are kept. -/
theorem add_needed : ∃ g : (times r h).Iter I → (times r h).Iter I, (∀ k < 7, k ≠ 1 → Kp r h g k) ∧ ¬ Shift r h g := by
  obtain ⟨g, mono, e⟩ := mk_map r h (f := cn) (cn_lt r h (I := I))
  have pow (L : Tm I) : g (ptx r h [L]) = ptx r h [L] := by
    rw [e]
    obtain ⟨F, s, f, a, -, -⟩ := three r h [L] [] []
    rw [eq_fine r h f ((flat_sub (cn_sub _)).trans a) a, cn_ev r h f a, evx_one, Ch_pow]
  refine ⟨g, fun k k7 k1 => ?_, ?_⟩
  · by_cases k2 : k = 2
    · subst k2
      intro p q t _
      obtain ⟨A, rfl⟩ := ptx_onto r h p
      obtain ⟨B, rfl⟩ := ptx_onto r h q
      obtain ⟨C, rfl⟩ := ptx_onto r h t
      change Mul r h (g _) (g _) (g _) ↔ Mul r h _ _ _
      rw [e, e, e, mulx_iff, mulx_iff]
      obtain ⟨F, s, f, a, b, c⟩ := three r h A B C
      have ab {A B : Tx I} (a : supp A.flatten ⊆ F) (b : supp B.flatten ⊆ F) : supp (mulx A B).flatten ⊆ F := (supp_mono (mulx_sub A B)).trans (supp_app a b)
      have a' := (flat_sub (cn_sub A)).trans a
      have b' := (flat_sub (cn_sub B)).trans b
      have c' := (flat_sub (cn_sub C)).trans c
      rw [eq_fine r h f (ab a' b') c', eq_fine r h f (ab a b) c, mul_sub h _ _ f a' b', mul_sub h _ _ f a b, cn_ev r h f a, cn_ev r h f b, cn_ev r h f c, ← Ch_mul,
        Ch_strict.injective.eq_iff]
    · refine fix_keep r h mono (fun t => pow [t]) ?_ (fun p => ?_) k7 k1 k2
      · rw [e]
        obtain ⟨F, s, f, a, -, -⟩ := three r h ([[], []] : Tx I) [] []
        rw [eq_fine r h f ((flat_sub (cn_sub _)).trans a) a, cn_ev r h f a, evx_two]
        have := Ch_step (e := 0) (z := 0) (n := 2) (by norm_num) (opow_pos _ omega0_pos)
        rw [opow_zero, one_mul, add_zero, Dd_zero, add_zero] at this
        exact this
      · obtain ⟨N, rfl⟩ := ptx_onto r h p
        constructor
        · intro H
          rw [e] at H
          obtain ⟨L, -, e1⟩ := (isA_iff r h _).mp ((indA_iff r h _).mp H)
          rw [← e, ← pow L] at e1
          rw [mono.injective e1]; exact indA_one r h L
        · intro H
          obtain ⟨L, -, e1⟩ := (isA_iff r h _).mp ((indA_iff r h _).mp H)
          rw [e1, pow]; exact indA_one r h L
  · rintro ⟨σ, -, s⟩
    have := (e [[fn 0], []]).symm.trans (s [[fn 0], []])
    obtain ⟨F, s, f, a, -, -⟩ := three r h ([[fn 0], []] : Tx I) [] []
    have := (eq_fine r h f ((flat_sub (cn_sub _)).trans a) a).mp this
    have t0 : MainMeasSum.term s (fn 0 : Nm I) = 1 := opow_zero _
    have v : evx s ([[fn 0], []] : Tx I) = ω ^ (1 : Ordinal.{u}) + 1 := by
      rw [evx_cons, evx_one]; simp only [ev, t0, add_zero, opow_zero]
    have d1 : Dd (1 : Ordinal.{u}) = 1 + 1 := by
      have := Dd_front (e := 0) (z := 0) (opow_pos _ omega0_pos)
      rwa [opow_zero, add_zero, Dd_zero, add_zero] at this
    rw [cn_ev r h f a, v, Ch_front (by rw [opow_one]; exact one_lt_omega0), d1] at this
    have := add_left_cancel this
    exact absurd this (by rw [one_add_one_eq_two]; exact one_lt_two.ne')

end

end LogicUnity.CrossRepo.MainMeasPrd
