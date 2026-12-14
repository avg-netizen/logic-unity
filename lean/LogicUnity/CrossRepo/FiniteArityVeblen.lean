import LogicUnity.Lanes.AstraA6.FiniteVeblenCoordinates

/-! Finitary Veblen functions with coordinates as lists, over the finite-coordinate
functions `finiteVeblen` of `Lanes.AstraA6.FiniteVeblenCoordinates`.

`V f [a_k,…,a_1] x` is `φ_f(a_k,…,a_1,x)`: the head is the most significant
coordinate, and `x` the running argument. The comparison lemmas here are the
semantic half of the computable notation of `FiniteArityVeblenCode`:

* `fixed_point`: the finitary fixed-point lemma (lexicographically smaller vectors
  whose later coordinates lie below `z` fix every value `z` of a larger vector);
* `lt_of_lexLt` (S1), `lt_of_lexGt` (S3): the order between two values whose coordinate
  lists differ first at the head, with no normal-form hypothesis;
* `eq_iff_of_nf`: injectivity on normal forms (every coordinate below the value);
* `V_lt_svo`: values with all coordinates below the small Veblen ordinal stay below it.
-/
namespace LogicUnity.CrossRepo.FiniteArityVeblen

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6

/-- The section at leading coordinate `a`, with `m` further coordinates. -/
noncomputable def Sec (m : ℕ) (f : O → O) (a : O) : O → O :=
  finiteVeblen m f (leadingCoordinates m a)

/-- `V f [a_k,…,a_1] x = φ_f(a_k,…,a_1,x)`. -/
noncomputable def V (f : O → O) : List O → O → O
  | [] => f
  | a :: l => V (Sec l.length f a) l

theorem V_nil (f : O → O) : V f [] = f := rfl

theorem V_cons (f : O → O) (a : O) (l : List O) : V f (a :: l) = V (Sec l.length f a) l := rfl

theorem sec_zero_len (f : O → O) (a : O) : Sec 0 f a = veblenWith f a := rfl

variable {f : O → O}

theorem sec_props (m : ℕ) (hn : IsNormal f) (hp : 0 < f 0) (a : O) :
    IsNormal (Sec m f a) ∧ 0 < Sec m f a 0 ∧ (0 < a → ∀ x, f (Sec m f a x) = Sec m f a x) ∧
      a ≤ Sec m f a 0 := by
  cases m with
  | zero =>
    refine ⟨isNormal_veblenWith hn a, veblenWith_pos hn hp, fun ha x => ?_,
      left_le_veblenWith hn hp a 0⟩
    have h := veblenWith_veblenWith_of_lt hn ha x
    rwa [veblenWith_zero] at h
  | succ k =>
    have e : Sec (k+1) f = rangeHierarchy (higherDerivative k) f :=
      funext (finiteVeblen_eq_rangeHierarchy k hn hp)
    rw [e]
    have st := rangeHierarchy_stages (higherDerivative_step k) hn hp a
    refine ⟨st.1, st.2.1, fun ha x => ?_,
      (rangeHierarchy_diag_normal (higherDerivative_step k) hn hp).strictMono.le_apply⟩
    have h := st.2.2 0 ha x
    rwa [rangeHierarchy_zero] at h

theorem sec_zero (m : ℕ) (hn : IsNormal f) (hp : 0 < f 0) : Sec m f 0 = f := by
  cases m with
  | zero => exact veblenWith_zero f
  | succ k =>
    change finiteVeblen (k+1) f (leadingCoordinates (k+1) 0) = f
    rw [finiteVeblen_eq_rangeHierarchy k hn hp, rangeHierarchy_zero]

theorem range_sec (m : ℕ) (hn : IsNormal f) (hp : 0 < f 0) (a : O) {z : O}
    (hz : z ∈ Set.range (Sec m f a)) : z ∈ Set.range f := by
  rcases eq_or_ne a 0 with rfl | ha
  · rwa [sec_zero m hn hp] at hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, (sec_props m hn hp a).2.2.1 (pos_iff_ne_zero.2 ha) x⟩

/-- Normality, positivity, range inclusion, and every coordinate below the value. -/
theorem V_props (hn : IsNormal f) (hp : 0 < f 0) (l : List O) :
    IsNormal (V f l) ∧ 0 < V f l 0 ∧ (∀ z ∈ Set.range (V f l), z ∈ Set.range f) ∧
      ∀ x, ∀ c ∈ l, c ≤ V f l x := by
  induction l generalizing f with
  | nil => exact ⟨hn, hp, fun _ h => h, fun _ c hc => absurd hc List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨sn, sp, -, sdiag⟩ := sec_props l.length hn hp a
    obtain ⟨n', p', r', c'⟩ := ih sn sp
    rw [V_cons]
    refine ⟨n', p', fun z hz => range_sec l.length hn hp a (r' z hz), fun x c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨y, hy⟩ := r' _ ⟨x, rfl⟩
      exact sdiag.trans ((sn.strictMono.monotone zero_le).trans hy.le)
    · exact c' x c hc

theorem V_normal (hn : IsNormal f) (hp : 0 < f 0) (l : List O) : IsNormal (V f l) :=
  (V_props hn hp l).1

theorem V_pos (hn : IsNormal f) (hp : 0 < f 0) (l : List O) (x : O) : 0 < V f l x :=
  (V_props hn hp l).2.1.trans_le ((V_normal hn hp l).strictMono.monotone zero_le)

theorem coord_le (hn : IsNormal f) (hp : 0 < f 0) {l : List O} (x : O) {c : O} (hc : c ∈ l) :
    c ≤ V f l x := (V_props hn hp l).2.2.2 x c hc

theorem arg_le (hn : IsNormal f) (hp : 0 < f 0) (l : List O) (x : O) : x ≤ V f l x :=
  (V_normal hn hp l).strictMono.le_apply

theorem V_zeros (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) : V f (List.replicate k 0) = f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, V_cons, sec_zero _ hn hp, ih]

theorem V_allzero (hn : IsNormal f) (hp : 0 < f 0) {R : List O} (h : ∀ s ∈ R, s = 0) :
    V f R = f := by
  rw [List.eq_replicate_iff.2 ⟨rfl, h⟩, V_zeros hn hp]

theorem V_pad (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) (l : List O) :
    V f (List.replicate k 0 ++ l) = V f l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, V_cons, sec_zero _ hn hp, ih]

/-- Values with a positive head are fixed by the base. -/
theorem base_fixes (hn : IsNormal f) (hp : 0 < f 0) {a : O} (ha : 0 < a) (l : List O) (x : O) :
    f (V f (a :: l) x) = V f (a :: l) x := by
  obtain ⟨y, hy⟩ := (V_props (sec_props l.length hn hp a).1 (sec_props l.length hn hp a).2.1 l).2.2.1
    _ ⟨x, rfl⟩
  rw [V_cons, ← hy]
  exact (sec_props l.length hn hp a).2.2.1 ha y

/-! ### The fixed-point lemma -/

/-- `C0`: with no further coordinate, a larger section's values are fixed points. -/
theorem lead_fix_zero (hn : IsNormal f) {a b z : O} (ab : a < b)
    (hz : z ∈ Set.range (Sec 0 f b)) : Sec 0 f a z = z := by
  obtain ⟨y, rfl⟩ := hz
  exact veblenWith_veblenWith_of_lt hn ab y

/-- `C1`: a value of the section at `b` is fixed by the diagonal of every smaller section. -/
theorem lead_fix_succ (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) {a b z : O} (ab : a < b)
    (hz : z ∈ Set.range (Sec (k+1) f b)) :
    V (Sec (k+1) f a) (z :: List.replicate k 0) 0 = z := by
  have sa := sec_props (k+1) hn hp a
  have sk := sec_props k sa.1 sa.2.1 z
  rw [V_cons, List.length_replicate, V_zeros sk.1 sk.2.1]
  have h := (mem_range_finiteVeblen_leading k hn hp (a := b) (z := z) (ne_bot_of_gt ab)).1 hz a ab
  rw [finiteVeblen_block k f a (leadingCoordinates k z)] at h
  exact h

/-- First difference at the head is `<`, later coordinates of the smaller vector below `z`. -/
def Dom (z : O) : List O → List O → Prop
  | a :: cs, b :: ds => (a < b ∧ ∀ c ∈ cs, c < z) ∨ (a = b ∧ Dom z cs ds)
  | _, _ => False

/-- The finitary fixed-point lemma. -/
theorem fixed_point : ∀ (cs : List O) {f : O → O}, IsNormal f → 0 < f 0 →
    ∀ (ds : List O), cs.length = ds.length → ∀ z, Dom z cs ds → z ∈ Set.range (V f ds) →
      V f cs z = z
  | [], _, _, _, ds, _, z, hd, _ => by cases ds <;> exact hd.elim
  | _ :: _, _, _, _, [], _, _, hd, _ => hd.elim
  | a :: cs, f, hn, hp, b :: ds, hl, z, hd, hz => by
    have hl' : cs.length = ds.length := by simpa using hl
    rw [V_cons]
    rw [V_cons, ← hl'] at hz
    rcases hd with ⟨ab, small⟩ | ⟨rfl, hd⟩
    · have sb := sec_props cs.length hn hp b
      have zb := (V_props sb.1 sb.2.1 ds).2.2.1 z hz
      cases cs with
      | nil => exact lead_fix_zero hn ab zb
      | cons c cs =>
        have sa := sec_props (cs.length+1) hn hp a
        have key := lead_fix_succ hn hp cs.length ab zb
        exact fixed_point (c :: cs) sa.1 sa.2.1 (z :: List.replicate cs.length 0) (by simp) z
          (Or.inl ⟨small c (by simp), fun c' hc' => small c' (by simp [hc'])⟩) ⟨0, key⟩
    · have sa := sec_props cs.length hn hp a
      exact fixed_point cs sa.1 sa.2.1 ds hl' z hd hz

/-! ### Comparison at a first difference at the head -/

/-- (S1) The head of the left vector is smaller: compare its later coordinates and
argument with the right value. No normal-form hypothesis. -/
theorem lt_of_lexLt (hn : IsNormal f) (hp : 0 < f 0) {a b : O} (ab : a < b) {P Q : List O}
    (hl : P.length = Q.length) (y x : O) :
    V f (a :: P) y < V f (b :: Q) x ↔ (∀ m ∈ P, m < V f (b :: Q) x) ∧ y < V f (b :: Q) x := by
  constructor
  · intro lt
    exact ⟨fun m hm => (coord_le hn hp y (List.mem_cons_of_mem a hm)).trans_lt lt,
      (arg_le hn hp _ y).trans_lt lt⟩
  · rintro ⟨small, ylt⟩
    have fp := fixed_point (a :: P) hn hp (b :: Q) (by simp [hl]) (V f (b :: Q) x)
      (Or.inl ⟨ab, small⟩) ⟨x, rfl⟩
    exact ((V_normal hn hp _).strictMono ylt).trans_eq fp

/-- The equality test of (S3): with `p` fixed by the diagonal, `V g R y = p` exactly when
the first coordinate equal to `p` is followed by zeros only (argument included), or,
with no coordinate equal to `p`, when `y = p`. -/
def E (p : O) : List O → O → Prop
  | [], y => y = p
  | r :: R, y => if r = p then (∀ s ∈ R, s = 0) ∧ y = 0 else E p R y

/-- `p` is a fixed point of the diagonal of `g` at `k` further coordinates. -/
def FixedAt (g : O → O) (p : O) : ℕ → Prop
  | 0 => g p = p
  | k+1 => V g (p :: List.replicate k 0) 0 = p

/-- A list with a nonzero entry exceeds the zero list in the value order. -/
theorem zeros_lt (hn : IsNormal f) (hp : 0 < f 0) : ∀ (R : List O) (y : O), (∃ s ∈ R, s ≠ 0) →
    V f (List.replicate R.length 0) 0 < V f R y
  | [], _, h => by simp at h
  | r :: R, y, h => by
    rcases eq_or_ne r 0 with rfl | hr
    · have h' : ∃ s ∈ R, s ≠ 0 := by
        obtain ⟨s, hs, ne⟩ := h
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (ne rfl).elim
        · exact ⟨s, hs, ne⟩
      rw [List.length_cons, List.replicate_succ, V_cons, V_cons, List.length_replicate,
        sec_zero _ hn hp]
      have := zeros_lt hn hp R y h'
      rwa [V_zeros hn hp] at this ⊢
    · rw [List.length_cons, List.replicate_succ]
      exact (lt_of_lexLt hn hp (pos_iff_ne_zero.2 hr) (by simp) 0 y).2
        ⟨fun m hm => by
          rw [(List.mem_replicate.mp hm).2]
          exact V_pos hn hp _ _, V_pos hn hp _ _⟩

theorem fixedAt_of_lt (hn : IsNormal f) (hp : 0 < f 0) {a b p : O} (ab : a < b) (R : List O)
    (hz : p ∈ Set.range (Sec R.length f b)) : FixedAt (Sec R.length f a) p R.length := by
  cases R with
  | nil => exact lead_fix_zero hn ab hz
  | cons r R => exact lead_fix_succ hn hp R.length ab hz

theorem E_spec : ∀ (R : List O) {g : O → O}, IsNormal g → 0 < g 0 → ∀ {p : O},
    FixedAt g p R.length → (∀ r ∈ R, r ≤ p) → ∀ y, V g R y = p ↔ E p R y
  | [], g, hn, _, p, fx, _, y => by
    change g y = p ↔ y = p
    change g p = p at fx
    conv_lhs => rw [← fx]
    exact hn.strictMono.injective.eq_iff
  | r :: R, g, hn, hp, p, fx, le, y => by
    change V g (p :: List.replicate R.length 0) 0 = p at fx
    rw [V_cons] at fx ⊢
    rw [List.length_replicate] at fx
    have sp := sec_props R.length hn hp p
    rw [V_zeros sp.1 sp.2.1] at fx
    simp only [E]
    split_ifs with hr
    · subst hr
      have sr := sec_props R.length hn hp r
      constructor
      · intro eqn
        by_cases allz : ∀ s ∈ R, s = 0
        · refine ⟨allz, ?_⟩
          rw [V_allzero sr.1 sr.2.1 allz] at eqn
          exact sr.1.strictMono.injective (eqn.trans fx.symm)
        · push Not at allz
          have lt := zeros_lt sr.1 sr.2.1 R y allz
          rw [V_zeros sr.1 sr.2.1, fx, eqn] at lt
          exact (lt_irrefl _ lt).elim
      · rintro ⟨allz, rfl⟩
        rw [V_allzero sr.1 sr.2.1 allz]
        exact fx
    · have rp : r < p := lt_of_le_of_ne (le r (by simp)) hr
      have hz : p ∈ Set.range (Sec R.length g p) := ⟨0, fx⟩
      have fa := fixedAt_of_lt hn hp rp R hz
      have sr := sec_props R.length hn hp r
      exact E_spec R sr.1 sr.2.1 fa (fun s hs => le s (by simp [hs])) y

/-- (S3) The head of the right vector is smaller. `c` is the left value. -/
theorem lt_of_lexGt (hn : IsNormal f) (hp : 0 < f 0) {a b : O} (ba : b < a) {P Q : List O}
    (hl : P.length = Q.length) (y x : O) :
    V f (a :: P) y < V f (b :: Q) x ↔
      (∃ d ∈ Q, V f (a :: P) y < d) ∨ V f (a :: P) y < x ∨
        (((∃ d ∈ Q, d = V f (a :: P) y) ∨ x = V f (a :: P) y) ∧ ¬E (V f (a :: P) y) Q x) := by
  set c := V f (a :: P) y with hc
  set A := V f (b :: Q) x with hA
  have sb := sec_props Q.length hn hp b
  have hAQ : A = V (Sec Q.length f b) Q x := rfl
  have crange : c ∈ Set.range (Sec Q.length f a) := by
    have sa := sec_props P.length hn hp a
    have := (V_props sa.1 sa.2.1 P).2.2.1 c ⟨y, rfl⟩
    rwa [hl] at this
  have fx := fixedAt_of_lt hn hp ba Q crange
  constructor
  · intro lt
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have allle : ∀ d ∈ Q, d ≤ c := fun d hd => h1 d hd
    by_cases some : (∃ d ∈ Q, d = c) ∨ x = c
    · have e := (E_spec Q sb.1 sb.2.1 fx allle x).2 (h3 some)
      rw [← hAQ] at e
      exact (lt_irrefl _) (e ▸ lt)
    · push Not at some
      have strict : ∀ d ∈ Q, d < c := fun d hd => lt_of_le_of_ne (allle d hd) (some.1 d hd)
      have xc : x < c := lt_of_le_of_ne h2 some.2
      -- `A < c` by the fixed-point lemma at the section
      have Ac : A < c := by
        rw [hAQ]
        cases Q with
        | nil =>
          change Sec 0 f b x < c
          change Sec 0 f b c = c at fx
          exact (sb.1.strictMono xc).trans_eq fx
        | cons q Q' =>
          change V (Sec (Q'.length+1) f b) (c :: List.replicate Q'.length 0) 0 = c at fx
          have fp := fixed_point (q :: Q') sb.1 sb.2.1 (c :: List.replicate Q'.length 0)
            (by simp) c (Or.inl ⟨strict q (by simp), fun d hd => strict d (by simp [hd])⟩)
            ⟨0, fx⟩
          exact ((V_normal sb.1 sb.2.1 _).strictMono xc).trans_eq fp
      exact (lt_asymm lt Ac)
  · rintro (⟨d, hd, cd⟩ | cx | ⟨some, notE⟩)
    · exact cd.trans_le (coord_le hn hp x (List.mem_cons_of_mem b hd))
    · exact cx.trans_le (arg_le hn hp _ x)
    · have cle : c ≤ A := by
        rcases some with ⟨d, hd, rfl⟩ | rfl
        · exact coord_le hn hp x (List.mem_cons_of_mem b hd)
        · exact arg_le hn hp _ _
      rcases cle.lt_or_eq with lt | eq
      · exact lt
      · by_contra
        -- every coordinate is at most `c`
        have allle : ∀ d ∈ Q, d ≤ c := fun d hd =>
          eq ▸ coord_le hn hp x (List.mem_cons_of_mem b hd)
        exact notE ((E_spec Q sb.1 sb.2.1 fx allle x).1 (by rw [← hAQ]; exact eq.symm))

/-! ### Prefixes, lexicographic order, injectivity on normal forms -/

/-- The base reached after a common prefix, with `k` coordinates still to come. -/
noncomputable def W (f : O → O) : List O → ℕ → O → O
  | [], _ => f
  | a :: pre, k => W (Sec (pre.length + k) f a) pre k

theorem W_props (hn : IsNormal f) (hp : 0 < f 0) (pre : List O) (k : ℕ) :
    IsNormal (W f pre k) ∧ 0 < W f pre k 0 := by
  induction pre generalizing f with
  | nil => exact ⟨hn, hp⟩
  | cons a pre ih =>
    have s := sec_props (pre.length + k) hn hp a
    exact ih s.1 s.2.1

theorem V_append (f : O → O) (pre l : List O) : V f (pre ++ l) = V (W f pre l.length) l := by
  induction pre generalizing f with
  | nil => rfl
  | cons a pre ih =>
    rw [List.cons_append, V_cons, List.length_append, ih]
    rfl

/-- First difference with smaller entry on the left. -/
def LexLt : List O → List O → Prop
  | a :: cs, b :: ds => a < b ∨ (a = b ∧ LexLt cs ds)
  | _, _ => False

theorem lex_trichotomy : ∀ (cs ds : List O), cs.length = ds.length →
    LexLt cs ds ∨ cs = ds ∨ LexLt ds cs
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: cs, b :: ds, hl => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases lex_trichotomy cs ds (by simpa using hl) with h | h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem dom_of_lexLt : ∀ {cs ds : List O} {z : O}, LexLt cs ds → (∀ c ∈ cs, c < z) → Dom z cs ds
  | a :: cs, b :: ds, z, h, small => by
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl ⟨h, fun c hc => small c (by simp [hc])⟩
    · exact Or.inr ⟨rfl, dom_of_lexLt h (fun c hc => small c (by simp [hc]))⟩
  | [], _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

/-- Lexicographically smaller vectors with all coordinates below the right value. -/
theorem lt_of_lex (hn : IsNormal f) (hp : 0 < f 0) {cs ds : List O} (hl : cs.length = ds.length)
    (h : LexLt cs ds) {y x : O} (small : ∀ c ∈ cs, c < V f ds x) (yx : y < V f ds x) :
    V f cs y < V f ds x := by
  have fp := fixed_point cs hn hp ds hl _ (dom_of_lexLt h small) ⟨x, rfl⟩
  exact ((V_normal hn hp _).strictMono yx).trans_eq fp

/-- Normal form: every coordinate and the argument lie strictly below the value. -/
def NF (f : O → O) (l : List O) (x : O) : Prop := (∀ c ∈ l, c < V f l x) ∧ x < V f l x

/-- Injectivity on normal forms of equal length. -/
theorem eq_iff_of_nf (hn : IsNormal f) (hp : 0 < f 0) {cs ds : List O}
    (hl : cs.length = ds.length) {y x : O} (nc : NF f cs y) (nd : NF f ds x) :
    V f cs y = V f ds x ↔ cs = ds ∧ y = x := by
  constructor
  · intro eq
    rcases lex_trichotomy cs ds hl with h | h | h
    · exact ((lt_of_lex hn hp hl h (fun c hc => eq ▸ nc.1 c hc) (eq ▸ nc.2)).ne eq).elim
    · subst h
      exact ⟨rfl, (V_normal hn hp cs).strictMono.injective eq⟩
    · exact ((lt_of_lex hn hp hl.symm h (fun c hc => eq ▸ nd.1 c hc) (eq ▸ nd.2)).ne eq.symm).elim
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### The small Veblen ordinal -/

theorem V_lead_eq (g : O → O) (hn : IsNormal g) (hp : 0 < g 0) (k : ℕ) (z : O) :
    V g (z :: List.replicate k 0) = finiteVeblen k g (leadingCoordinates k z) := by
  have s := sec_props k hn hp z
  rw [V_cons, List.length_replicate, V_zeros s.1 s.2.1]
  rfl

private theorem opow_normal : IsNormal (fun x : O => ω ^ x) := isNormal_opow one_lt_omega0

private theorem opow_pos0 : (0 : O) < (fun x : O => ω ^ x) 0 := by simp

/-- The `d`-th approximation `φ(1,0,…,0)` (with `d` zeros and argument `0`). -/
noncomputable def svoStep (d : ℕ) : O := V (fun x : O => ω ^ x) (1 :: List.replicate d 0) 0

theorem svo_eq_iSup : smallVeblenOrdinal = ⨆ d : ℕ, svoStep d := by
  unfold smallVeblenOrdinal svoStep
  congr 1
  funext d
  rw [V_lead_eq _ opow_normal opow_pos0]

theorem one_lt_svoStep (d : ℕ) : 1 < svoStep d := by
  have fx := base_fixes opow_normal opow_pos0 zero_lt_one (List.replicate d 0) 0
  have le : (1 : O) ≤ svoStep d := coord_le opow_normal opow_pos0 0 (by simp)
  rcases le.lt_or_eq with h | h
  · exact h
  · exfalso
    change ω ^ svoStep d = svoStep d at fx
    rw [← h, opow_one] at fx
    exact (one_lt_omega0.ne fx.symm)

/-- Padding below a fixed larger vector: values whose coordinates (at most `d`) and
argument lie below `svoStep d` stay below it. -/
theorem V_lt_svoStep (l : List O) (x : O) (d : ℕ) (len : l.length ≤ d)
    (small : ∀ c ∈ l, c < svoStep d) (xs : x < svoStep d) :
    V (fun x : O => ω ^ x) l x < svoStep d := by
  have pad := V_pad opow_normal opow_pos0 (d + 1 - l.length) l
  rw [← pad]
  apply lt_of_lex opow_normal opow_pos0 (by simp; omega) _ _ xs
  · obtain ⟨k, hk⟩ : ∃ k, d + 1 - l.length = k + 1 := ⟨d - l.length, by omega⟩
    rw [hk, List.replicate_succ, List.cons_append]
    exact Or.inl zero_lt_one
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [(List.mem_replicate.mp hc).2]
      exact zero_lt_one.trans (one_lt_svoStep d)
    · exact small c hc

theorem svoStep_mono {d e : ℕ} (h : d ≤ e) : svoStep d ≤ svoStep e := by
  induction e with
  | zero => rw [Nat.le_zero.mp h]
  | succ e ih =>
    rcases h.lt_or_eq with h | rfl
    · refine (ih (Nat.lt_succ_iff.mp h)).trans (le_of_lt ?_)
      apply V_lt_svoStep _ _ _ (by simp)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact one_lt_svoStep _
        · rw [(List.mem_replicate.mp hc).2]
          exact zero_lt_one.trans (one_lt_svoStep _)
      · exact zero_lt_one.trans (one_lt_svoStep _)
    · exact le_rfl

theorem lt_svo_iff {z : O} : z < smallVeblenOrdinal ↔ ∃ d, z < svoStep d := by
  rw [svo_eq_iSup]
  exact Ordinal.lt_iSup_iff

/-- Every finitary Veblen value whose coordinates and argument lie below the small
Veblen ordinal lies below it. -/
theorem V_lt_svo (l : List O) (x : O) (small : ∀ c ∈ l, c < smallVeblenOrdinal)
    (xs : x < smallVeblenOrdinal) : V (fun x : O => ω ^ x) l x < smallVeblenOrdinal := by
  have bound : ∃ d, l.length ≤ d ∧ (∀ c ∈ l, c < svoStep d) ∧ x < svoStep d := by
    induction l with
    | nil =>
      obtain ⟨d, hd⟩ := lt_svo_iff.1 xs
      exact ⟨d, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, hd⟩
    | cons a l ih =>
      obtain ⟨d, hl, hs, hx⟩ := ih (fun c hc => small c (by simp [hc]))
      obtain ⟨e, he⟩ := lt_svo_iff.1 (small a (by simp))
      let m := max (d+1) e
      refine ⟨m, by simp; omega, fun c hc => ?_, hx.trans_le (svoStep_mono (by omega))⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact he.trans_le (svoStep_mono (by omega))
      · exact (hs c hc).trans_le (svoStep_mono (by omega))
  obtain ⟨d, hl, hs, hx⟩ := bound
  exact lt_svo_iff.2 ⟨d, V_lt_svoStep l x d hl hs hx⟩

/-- Binary case: one coordinate is Mathlib's Veblen function. -/
theorem V_single (a x : O) : V (fun x : O => ω ^ x) [a] x = veblen a x := rfl

end LogicUnity.CrossRepo.FiniteArityVeblen

#print axioms LogicUnity.CrossRepo.FiniteArityVeblen.fixed_point
#print axioms LogicUnity.CrossRepo.FiniteArityVeblen.lt_of_lexLt
#print axioms LogicUnity.CrossRepo.FiniteArityVeblen.lt_of_lexGt
#print axioms LogicUnity.CrossRepo.FiniteArityVeblen.eq_iff_of_nf
#print axioms LogicUnity.CrossRepo.FiniteArityVeblen.V_lt_svo
