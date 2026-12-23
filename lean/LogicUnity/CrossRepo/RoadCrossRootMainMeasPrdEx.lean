import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdRec

/-!
# Least copies: when the pointwise minimum is a copy

* `min_ok`: **without facts on powers the pointwise minimum on the letters works**: for two copies there is the copy whose letters are the smaller ones.
* `min_fails`: **with powers it does not**, already for six letters: a^m = b holds for the exponents
  ω^4 + ω^3 = ω^4 + ω^3 and ω^3 + ω^4 = ω^4, but ω^3 + ω^3 is not ω^4. There the least copy comes from the program (`nmT`), which first fixes the numbers of the
  marks (`kv`).
* `omega_needed`: a pattern that satisfies all conditions of `Good` except that it does not contain ω^(ω^ω), so that its first point need not be ω, with a copy but
  without a least copy, along every well-order with a first element. So the condition cannot be left out.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasSum (Tm)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The smaller letter. -/
def mn (a b : Nm I) : Nm I := if nlt b a = true then b else a

theorem mn_or (a b : Nm I) : mn a b = a ∨ mn a b = b := by unfold mn; split_ifs <;> simp

theorem mn_left (a b : Nm I) : nlt a (mn a b) = false := by
  unfold mn; split_ifs with c
  exacts [nlt_asymm c, nlt_irrefl a]

theorem mn_right {a b : Nm I} : nlt b (mn a b) = false := by
  unfold mn; split_ifs with c
  exacts [nlt_irrefl b, by simpa using c]

theorem nle_trans {a b c : Nm I} (nb : nf b = b) (nc : nf c = c) (h1 : nlt b a = false) (h2 : nlt c b = false) : nlt c a = false := by
  rw [← Bool.not_eq_true]; intro l
  rcases nlt_tri nb nc with k | k | k
  · rw [nlt_trans k l] at h1; exact Bool.noConfusion h1
  · subst k; rw [l] at h1; exact Bool.noConfusion h1
  · rw [k] at h2; exact Bool.noConfusion h2

/-- **Without powers the smaller letters give a copy**, below both copies. -/
theorem min_ok {D : Dat} (G : Good D) (no : ∀ f ∈ D.2, f.1.1 ≠ 6) {x y : Fin D.1 → (times r h).Iter I} (hx : CopT r h D x) (hy : CopT r h D y) :
    ∃ z, CopT r h D z ∧ z ≤ x ∧ z ≤ y ∧ ∀ a : Fin D.1, Lr D a → z a = min (x a) (y a) := by
  obtain ⟨S, t, L, rfl⟩ := (cop_iff r h G x).mp hx
  obtain ⟨-, t', L', rfl⟩ := (cop_iff r h G y).mp hy
  let m (a : ℕ) := mn (t a) (t' a)
  have nm (a : ℕ) : nf (m a) = m a := by rcases mn_or (t a) (t' a) with e | e <;> simp only [m, e]; exacts [L.1 a, L'.1 a]
  have M : LT D m := by
    refine ⟨nm, fun f hf => ⟨fun k a b => ?_, fun k => ?_, fun k => absurd k (no f hf)⟩⟩
    · have h1 := (L.2 f hf).1 k a b
      have h2 := (L'.2 f hf).1 k a b
      cases s : f.2
      · rw [s] at h1 h2
        refine iff_of_false ?_ Bool.false_ne_true
        have h1 : nlt (t f.1.2.1) (t f.1.2.2.1) = false := by simpa using h1
        have h2 : nlt (t' f.1.2.1) (t' f.1.2.2.1) = false := by simpa using h2
        rw [Bool.not_eq_true]
        rcases mn_or (t f.1.2.1) (t' f.1.2.1) with e | e
        · simp only [m]; rw [e]; exact nle_trans (L.1 _) (L.1 _) (mn_left _ _) h1
        · simp only [m]; rw [e]; exact nle_trans (L'.1 _) (L'.1 _) mn_right h2
      · rw [s] at h1 h2
        refine iff_of_true ?_ rfl
        have h1 := h1.mpr rfl
        have h2 := h2.mpr rfl
        by_contra c
        have c : nlt (m f.1.2.1) (m f.1.2.2.1) = false := by simpa using c
        rcases mn_or (t f.1.2.2.1) (t' f.1.2.2.1) with e | e
        · simp only [m] at c; rw [e] at c
          have := nle_trans (nm _) (L.1 _) c (mn_left (t f.1.2.1) (t' f.1.2.1))
          rw [h1] at this; exact Bool.noConfusion this
        · simp only [m] at c; rw [e] at c
          have := nle_trans (nm _) (L'.1 _) c (mn_right (a := t f.1.2.1) (b := t' f.1.2.1))
          rw [h2] at this; exact Bool.noConfusion this
    · rcases mn_or (t f.1.2.1) (t' f.1.2.1) with e | e <;> simp only [m, e]
      exacts [(L.2 f hf).2.1 k, (L'.2 f hf).2.1 k]
  refine ⟨vx r h D m, (cop_iff r h G _).mpr ⟨S, m, M, rfl⟩, fun a => sub_le r h fun _ _ b _ => mn_left _ _, fun a => sub_le r h fun _ _ b _ => mn_right, fun a l => ?_⟩
  rw [vx_lr r h m a.2 l, vx_lr r h t a.2 l, vx_lr r h t' a.2 l]
  simp only [m, mn]
  split_ifs with c
  · exact (min_eq_right ((let_lt r h _ _).mpr c).le).symm
  · exact (min_eq_left (not_lt.mp fun k => c ((let_lt r h _ _).mp k))).symm

/-! ### With powers -/

/-- The places of the letters in the order: letter 3 lies between the letters 1 and 2. -/
def absR (a : ℕ) : ℕ := if a = 2 then 3 else if a = 3 then 2 else a

/-- Six letters: ω, ω^ω, ω^(ω^ω), a mark m, and a, b with a^m = b, in the order ω < ω^ω < m < ω^(ω^ω) < a < b. -/
def absP : Dat := (6, (List.range 6).flatMap (fun a => [((3, a, a, a), true), ((4, a, a, a), true)]) ++
  ((List.range 6).flatMap (fun a => (List.range 6).map fun b => (((0, a, b, a), decide (absR a < absR b)) : Cd × Bool)) ++
    [((6, 0, 0, 1), true), ((6, 0, 1, 2), true), ((6, 4, 3, 5), true)]))

theorem absP_good : Good absP := by decide

/-- m = ω^(ω^3), a = ω^(ω^(ω^4)), b = ω^(ω^(ω^4+ω^3)). -/
def abs1 (a : ℕ) : List ℕ := if a = 0 then [] else if a = 1 then [0] else if a = 2 then [1] else if a = 3 then [0,0,0] else if a = 4 then [4] else [4,3]

/-- m = ω^(ω^4), a = ω^(ω^(ω^3)), b = ω^(ω^(ω^4)). -/
def abs2 (a : ℕ) : List ℕ := if a = 0 then [] else if a = 1 then [0] else if a = 2 then [1] else if a = 3 then [0,0,0,0] else if a = 4 then [3] else [4]

/-- Letters without seeds: the facts can be checked. -/
theorem lt_free {D : Dat} {T : ℕ → List ℕ} (n : ∀ a, MainMeasCalc.norm (T a) = T a) (H : ∀ f ∈ D.2,
    (f.1.1 = 0 → (MainMeasCalc.ltL (MainMeasCalc.norm (T f.1.2.1)) (MainMeasCalc.norm (T f.1.2.2.1)) = true ↔ f.2 = true)) ∧ f.1.1 ≠ 5 ∧
    (f.1.1 = 6 → f.2 = true ∧ T f.1.2.2.1 = List.replicate (T f.1.2.2.1).length 0 ∧
      T f.1.2.2.2 = MainMeasCalc.norm (T f.1.2.1 ++ [(T f.1.2.2.1).length]))) : LT D (fun a => ((none, T a) : Nm I)) := by
  refine ⟨fun a => Prod.ext rfl (n a), fun f hf => ⟨fun k _ _ => (H f hf).1 k, fun k => absurd k (H f hf).2.1, fun k => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := (H f hf).2.2 k
  exact iff_of_true ⟨_, Prod.ext rfl h2, Prod.ext rfl h3⟩ h1

theorem abs1_lt : LT absP (fun a => ((none, abs1 a) : Nm I)) :=
  lt_free (fun a => by unfold abs1; split_ifs <;> rfl) (by decide)

theorem abs2_lt : LT absP (fun a => ((none, abs2 a) : Nm I)) :=
  lt_free (fun a => by unfold abs2; split_ifs <;> rfl) (by decide)

/-- **With powers the pointwise minimum of two copies need not be a copy**, in every iterate, although all points are letters and their order is decided. -/
theorem min_fails : ∃ D : Dat, Good D ∧ ∃ x y : Fin D.1 → (times r h).Iter I, CopT r h D x ∧ CopT r h D y ∧ ¬ CopT r h D fun a => min (x a) (y a) := by
  have S : Stat absP := by decide
  refine ⟨absP, absP_good, _, _, (cop_iff r h absP_good _).mpr ⟨S, _, abs1_lt, rfl⟩, (cop_iff r h absP_good _).mpr ⟨S, _, abs2_lt, rfl⟩, fun H => ?_⟩
  have l : ∀ a < 6, Lr absP a := by decide
  have F := (H ((6, 4, 3, 5), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl
  have F : PwT r h (min (vx r h absP (fun a => ((none, abs1 a) : Nm I)) ⟨4, by decide⟩) (vx r h absP (fun a => ((none, abs2 a) : Nm I)) ⟨4, by decide⟩))
    (min (vx r h absP (fun a => ((none, abs1 a) : Nm I)) ⟨3, by decide⟩) (vx r h absP (fun a => ((none, abs2 a) : Nm I)) ⟨3, by decide⟩))
    (min (vx r h absP (fun a => ((none, abs1 a) : Nm I)) ⟨5, by decide⟩) (vx r h absP (fun a => ((none, abs2 a) : Nm I)) ⟨5, by decide⟩)) := F
  rw [vx_lr r h _ _ (l 4 (by norm_num)), vx_lr r h _ _ (l 4 (by norm_num)), vx_lr r h _ _ (l 3 (by norm_num)), vx_lr r h _ _ (l 3 (by norm_num)),
    vx_lr r h _ _ (l 5 (by norm_num)), vx_lr r h _ _ (l 5 (by norm_num)), min_eq_right ((let_lt r h _ _).mpr rfl).le, min_eq_left ((let_lt r h _ _).mpr rfl).le,
    min_eq_right ((let_lt r h _ _).mpr rfl).le, let_pw r h rfl rfl rfl] at F
  obtain ⟨j, e1, e2⟩ := F
  have : 3 = j := fn_inj (I := I) e1
  subst this
  have : ([4] : List ℕ) = [3, 3] := congrArg Prod.snd e2
  simp at this

/-! ### The first letter has to be ω -/

/-- Four letters m < e < k < d: m^m = e, k is closed, k^m is not d. -/
def omP : Dat := (4, (List.range 4).flatMap (fun a => [((3, a, a, a), true), ((4, a, a, a), true)]) ++
  ((List.range 4).flatMap (fun a => (List.range 4).map fun b => (((0, a, b, a), decide (a < b)) : Cd × Bool)) ++
    [((5, 2, 2, 2), true), ((6, 0, 0, 1), true), ((6, 2, 0, 3), false)]))

/-- The conditions of `Good`, without "x 0 ^ x 1 = x 2". -/
def Goodo (D : Dat) : Prop := (∀ a < D.1, (wrd D D.1).getD a [] ≠ []) ∧ (∀ a < D.1, ∀ b < D.1, Lr D a → Lr D b → a ≠ b → Dc D a b) ∧
  ∀ f ∈ D.2, f.1.1 < 7 ∧ In D.1 f.1 ∧ (f.1.1 = 5 → Lr D f.1.2.1) ∧
    (f.1.1 = 6 → (Lr D f.1.2.1 ∧ Lr D f.1.2.2.1 ∧ Lr D f.1.2.2.2) ∧ Mk D f.1.2.2.1 ∧ ((6, 0, 0, 1), true) ∈ D.2)

theorem omP_good : Goodo omP := by
  have a1 : ∀ a < omP.1, (wrd omP omP.1).getD a [] ≠ [] := by decide
  have a2 : ∀ a < omP.1, ∀ b < omP.1, Lr omP a → Lr omP b → a ≠ b → Dc omP a b := by decide
  have a3 : ∀ f ∈ omP.2, f.1.1 < 7 ∧ In omP.1 f.1 ∧ (f.1.1 = 5 → Lr omP f.1.2.1) ∧
    (f.1.1 = 6 → (Lr omP f.1.2.1 ∧ Lr omP f.1.2.2.1 ∧ Lr omP f.1.2.2.2) ∧ Mk omP f.1.2.2.1 ∧ ((6, 0, 0, 1), true) ∈ omP.2) := by decide
  exact ⟨a1, a2, a3⟩

/-- Copies of this pattern by letters. -/
theorem omP_copy {t : Fin 4 → Nm I} (n : ∀ a, nf (t a) = t a) (l0 : nlt (t 0) (t 1) = true) (l1 : nlt (t 1) (t 2) = true) (l2 : nlt (t 2) (t 3) = true)
    (c : (t 2).2 = []) (p : Em (t 0) (t 0) (t 1)) (q : ¬ Em (t 2) (t 0) (t 3)) : CopT r h omP (fun a : Fin 4 => ptx r h [[t a]]) := by
  have up : ∀ a b : Fin 4, a < b → nlt (t a) (t b) = true := by
    intro a b l
    fin_cases a <;> fin_cases b <;> first | exact absurd l (by decide) | skip
    exacts [l0, nlt_trans l0 l1, nlt_trans (nlt_trans l0 l1) l2, l1, nlt_trans l1 l2, l2]
  have S : ∀ f ∈ omP.2, (f.1.1 = 0 ∧ f.2 = decide (f.1.2.1 < f.1.2.2.1)) ∨ (f.1.1 = 3 ∧ f.2 = true) ∨ (f.1.1 = 4 ∧ f.2 = true) ∨ f = ((5, 2, 2, 2), true) ∨
      f = ((6, 0, 0, 1), true) ∨ f = ((6, 2, 0, 3), false) := by decide
  intro f hf hc
  rcases S f hf with ⟨k, s⟩ | ⟨k, s⟩ | ⟨k, s⟩ | rfl | rfl | rfl
  · obtain ⟨⟨k', a, b, d⟩, s'⟩ := f
    simp only at k s
    subst k
    change ptx r h [[t ⟨a, hc.1⟩]] < ptx r h [[t ⟨b, hc.2.1⟩]] ↔ s' = true
    rw [let_lt, s, decide_eq_true_iff]
    refine ⟨fun l => ?_, fun l => up ⟨a, hc.1⟩ ⟨b, hc.2.1⟩ l⟩
    by_contra c
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
    · rw [nlt_asymm (up ⟨b, hc.2.1⟩ ⟨a, hc.1⟩ c)] at l; exact Bool.noConfusion l
    · subst c; rw [nlt_irrefl] at l; exact Bool.noConfusion l
  · obtain ⟨⟨k', a, b, d⟩, s'⟩ := f
    simp only at k s
    subst k s
    exact iff_of_true (indA_one r h _) rfl
  · obtain ⟨⟨k', a, b, d⟩, s'⟩ := f
    simp only at k s
    subst k s
    exact iff_of_true (indM_let r h _) rfl
  · exact iff_of_true ((let_cl r h (n 2)).mpr c) rfl
  · exact iff_of_true ((let_pw r h (n 0) (n 0) (n 1)).mpr p) rfl
  · exact iff_of_false (fun x => q ((let_pw r h (n 2) (n 0) (n 3)).mp x)) Bool.false_ne_true

/-- **Without ω^(ω^ω) in the pattern there may be no least copy**: `omP` satisfies all other conditions, it has a copy, but no least one, along every order with a
first element. -/
theorem omega_needed (i : I) (hi : ∀ j, i ≤ j) : Goodo omP ∧ (∃ x : Fin 4 → (times r h).Iter I, CopT r h omP x) ∧
    ¬ ∃ z : Fin 4 → (times r h).Iter I, CopT r h omP z ∧ ∀ y : Fin 4 → (times r h).Iter I, CopT r h omP y → z ≤ y := by
  let t1 : Fin 4 → Nm I := ![fn 0, fn 1, (some i, []), (some i, [0, 0])]
  let t2 : Fin 4 → Nm I := ![fn 1, (none, [1]), (some i, []), (some i, [0])]
  have si (l l' : List ℕ) (c : MainMeasCalc.ltL (MainMeasCalc.norm l) (MainMeasCalc.norm l') = true) : nlt ((some i, l) : Nm I) (some i, l') = true := by
    simp [nlt, c]
  have c1 : CopT r h omP (fun a : Fin 4 => ptx r h [[t1 a]]) := by
    refine omP_copy r h (fun a => by fin_cases a <;> rfl) rfl rfl (si [] [0, 0] rfl) rfl ⟨0, rfl, rfl⟩ ?_
    rintro ⟨j, e1, e2⟩
    have : 0 = j := fn_inj (I := I) e1
    subst this
    have : ([0, 0] : List ℕ) = [0] := congrArg Prod.snd e2
    simp at this
  have c2 : CopT r h omP (fun a : Fin 4 => ptx r h [[t2 a]]) := by
    refine omP_copy r h (fun a => by fin_cases a <;> rfl) rfl rfl (si [] [0] rfl) rfl ⟨1, rfl, rfl⟩ ?_
    rintro ⟨j, e1, e2⟩
    have : 1 = j := fn_inj (I := I) e1
    subst this
    have : ([0] : List ℕ) = [1] := congrArg Prod.snd e2
    simp at this
  refine ⟨omP_good, ⟨_, c1⟩, ?_⟩
  rintro ⟨z, hz, le⟩
  have L (a : Fin 4) : ∃ t : Nm I, nf t = t ∧ z a = ptx r h [[t]] := by
    have m : ∀ a < 4, Lr omP a := by decide
    exact (letter_iff r h _).mp ⟨(hz _ (m a a.2).1 ⟨a.2, a.2, a.2⟩).mpr rfl, (hz _ (m a a.2).2 ⟨a.2, a.2, a.2⟩).mpr rfl⟩
  choose t n e using L
  have le1 (a : Fin 4) : nlt (t1 a) (t a) = false := by
    have := le _ c1 a
    rw [e, ← not_lt, let_lt] at this; simpa using this
  have le2 (a : Fin 4) : nlt (t2 a) (t a) = false := by
    have := le _ c2 a
    rw [e, ← not_lt, let_lt] at this; simpa using this
  -- m is ω
  have p : PwT r h (z 0) (z 0) (z 1) := (hz ((6, 0, 0, 1), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl
  rw [e, e, let_pw r h (n 0) (n 0) (n 1)] at p
  have e0 : t 0 = fn 0 := by
    rcases nlt_tri (n 0) (fn_nf 0) with c | c | c
    · obtain ⟨_, l, -⟩ := below_fn (n 0) c; exact absurd l (Nat.not_lt_zero _)
    · exact c
    · have := le1 0; rw [show t1 0 = fn 0 from rfl, c] at this; exact Bool.noConfusion this
  -- k is the first seed
  have cl : (t 2).2 = [] := by
    have : ClT r h (z 2) := (hz ((5, 2, 2, 2), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl
    rwa [e, let_cl r h (n 2)] at this
  have l02 : nlt (t 0) (t 2) = true := by
    have : z 0 < z 2 := (hz ((0, 0, 2, 0), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl
    rwa [e, e, let_lt] at this
  have l23 : nlt (t 2) (t 3) = true := by
    have : z 2 < z 3 := (hz ((0, 2, 3, 2), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl
    rwa [e, e, let_lt] at this
  have ek : t 2 = (some i, []) := by
    have h2 := le1 2
    generalize t 2 = k at cl l02 h2 ⊢
    obtain ⟨_ | i', l⟩ := k
    · simp only at cl; subst cl
      rw [e0] at l02; exact absurd l02 (by rw [show ((none, []) : Nm I) = fn 0 from rfl, nlt_irrefl]; exact Bool.false_ne_true)
    · simp only at cl; subst cl
      rcases (hi i').eq_or_lt with c | c
      · rw [c]
      · have : nlt ((some i, []) : Nm I) (some i', []) = true := (nlt_iff _ _).mpr (.inl c)
        rw [show t1 2 = (some i, []) from rfl, this] at h2; exact Bool.noConfusion h2
  -- d is its successor
  have ed : t 3 = (some i, [0]) := by
    have h3 := le2 3
    have n3 := n 3
    rw [ek] at l23
    generalize t 3 = d at l23 h3 n3 ⊢
    rcases nlt_tri n3 (show nf ((some i, [0]) : Nm I) = (some i, [0]) from rfl) with c | c | c
    · exfalso
      rw [nlt_iff] at l23 c
      obtain ⟨_ | i', l⟩ := d
      · exact l23
      · simp only at l23 c
        rcases l23 with a | ⟨a, a'⟩ <;> rcases c with b | ⟨b, b'⟩
        · exact lt_asymm a b
        · exact absurd a (by rw [b]; exact lt_irrefl _)
        · exact absurd b (by rw [a]; exact lt_irrefl _)
        · have w : val.{0} [0] = 1 := by simp only [val, W0, add_zero]
          rw [w, Order.lt_one_iff] at b'
          rw [b'] at a'; exact not_lt_zero a'
    · exact c
    · rw [show t2 3 = (some i, [0]) from rfl, c] at h3; exact Bool.noConfusion h3
  have := (hz ((6, 2, 0, 3), false) (by decide) ⟨by decide, by decide, by decide⟩).mp (by
    change PwT r h (z 2) (z 0) (z 3)
    rw [e, e, e, let_pw r h (n 2) (n 0) (n 3), e0, ek, ed]
    exact ⟨0, rfl, rfl⟩)
  exact Bool.false_ne_true this

end

end LogicUnity.CrossRepo.MainMeasPrd
