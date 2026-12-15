import LogicUnity.CrossRepo.FiniteArityVeblen

/-! Transfinite-arity Veblen functions (Schütte's Klammersymbole), semantic half.

A Klammersymbol is a list of entries `(p, c)` (position `p`, coefficient `c`), positions
strictly decreasing. Over a normal base `f`:

* `Sec p f a` is the section at position `p` with coefficient `a` and zeros below:
  `Sec p f 0 = f`, and for `a > 0` it enumerates the common fixed points of
  `Sec p f b` and of the diagonals `Diag q (Sec p f b)`, for `b < a` and `q < p`;
* `Diag q g z = Sec q g z 0` is the diagonal at position `q`;
* `V f K x` applies the entries head first: `V f ((p,a) :: K) = V (Sec p f a) K`.

Position `0` is the binary Veblen coordinate (`Sec 0 f a = veblenWith f a`,
`sec_zero_eq`), so `V (ω^·) [(p,a)] x` is Schütte's `φ(a@(1+p), x@0)`; the offset vanishes
at limit positions.

Proved here, for any normal `f` with `0 < f 0`: normality (`sec_normal`, `diag_normal`), the
range law (`mem_range_sec`), the absorption lemma (`absorb`: a common fixed point of `f` and
all diagonals below `π` is fixed by `V f K` for every `K` with positions below `π` and
coefficients below the point), and the comparisons at a first difference of two
Klammersymbole (`lt_head_lt`, `lt_head_gt`, with the exact equality test `E`). -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeSem

universe u

open Ordinal Order

abbrev O := Ordinal.{0}

instance smallOption {α : Type u} [Small.{0} α] : Small.{0} (Option α) :=
  small_map (Equiv.optionEquivSumPUnit.{u, u} α)

/-- Sections at transfinite positions. -/
noncomputable def Sec (p : O) (f : O → O) (a : O) : O → O :=
  if a = 0 then f else
  derivFamily fun (i : Set.Iio a × Option (Set.Iio p)) =>
    match i.2 with
    | none => Sec p f i.1.1
    | some q => fun z => Sec q.1 (Sec p f i.1.1) z 0
termination_by (p, a)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ i.1.2
    | (have hq := Subtype.prop ‹Set.Iio p›
       exact Prod.Lex.left _ _ (Set.mem_Iio.mp hq))

/-- The family whose common fixed points `Sec p f a` enumerates (for `a ≠ 0`). -/
noncomputable def fam (p : O) (f : O → O) (a : O) : Set.Iio a × Option (Set.Iio p) → O → O :=
  fun i => match i.2 with
    | none => Sec p f i.1.1
    | some q => fun z => Sec q.1 (Sec p f i.1.1) z 0

theorem sec_zero_coef (p : O) (f : O → O) : Sec p f 0 = f := by
  rw [Sec, if_pos rfl]

theorem sec_of_ne (p : O) (f : O → O) {a : O} (ha : a ≠ 0) : Sec p f a = derivFamily (fam p f a) := by
  rw [Sec, if_neg ha]
  rfl

/-- The diagonal at position `q`. -/
noncomputable def Diag (q : O) (g : O → O) (z : O) : O := Sec q g z 0

/-- `z` is fixed by `g` and by every diagonal of `g` below position `π`. -/
def FixAll (π : O) (g : O → O) (z : O) : Prop := g z = z ∧ ∀ q < π, Diag q g z = z

theorem fam_none (p : O) (f : O → O) (a : O) (b : Set.Iio a) :
    fam p f a (b, none) = Sec p f b.1 := rfl

theorem fam_some (p : O) (f : O → O) (a : O) (b : Set.Iio a) (q : Set.Iio p) :
    fam p f a (b, some q) = Diag q.1 (Sec p f b.1) := rfl

section level
variable {p : O} (H : ∀ q < p, ∀ {g : O → O}, IsNormal g → 0 < g 0 → IsNormal (Diag q g))
variable {f : O → O}
include H

theorem sec_basic (hn : IsNormal f) (hp : 0 < f 0) (a : O) :
    IsNormal (Sec p f a) ∧ 0 < Sec p f a 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sec_zero_coef]; exact ⟨hn, hp⟩
  rw [sec_of_ne p f ha]
  refine ⟨isNormal_derivFamily _, ?_⟩
  rw [derivFamily_zero]
  have h := foldr_le_nfpFamily (fam p f a) 0 [(⟨0, pos_iff_ne_zero.2 ha⟩, none)]
  simp only [List.foldr_cons, List.foldr_nil, fam_none, sec_zero_coef] at h
  exact hp.trans_le h

theorem fam_normal (hn : IsNormal f) (hp : 0 < f 0) (a : O) :
    ∀ i, IsNormal (fam p f a i)
  | (b, none) => (sec_basic H hn hp b.1).1
  | (b, some q) => H q.1 q.2 (sec_basic H hn hp b.1).1 (sec_basic H hn hp b.1).2

theorem mem_range_sec_of (hn : IsNormal f) (hp : 0 < f 0) {a z : O} (ha : a ≠ 0) :
    z ∈ Set.range (Sec p f a) ↔ ∀ b < a, FixAll p (Sec p f b) z := by
  rw [sec_of_ne p f ha, mem_range_derivFamily (fam_normal H hn hp a)]
  constructor
  · intro h b hb
    exact ⟨h (⟨b, hb⟩, none), fun q hq => h (⟨b, hb⟩, some ⟨q, hq⟩)⟩
  · rintro h ⟨b, _ | q⟩
    · exact (h b.1 b.2).1
    · exact (h b.1 b.2).2 q.1 q.2

theorem sec_fix_of (hn : IsNormal f) (hp : 0 < f 0) {a b z : O} (hb : b < a)
    (hz : z ∈ Set.range (Sec p f a)) : FixAll p (Sec p f b) z :=
  (mem_range_sec_of H hn hp (pos_iff_ne_zero.1 (zero_le.trans_lt hb))).1 hz b hb

theorem diag_normal_of (hn : IsNormal f) (hp : 0 < f 0) : IsNormal (Diag p f) := by
  have st := sec_basic H hn hp
  have strict : StrictMono (Diag p f) := by
    intro a b hab
    have fx := (sec_fix_of H hn hp hab ⟨0, rfl⟩).1
    exact ((st a).1.strictMono (st b).2).trans_eq fx
  refine isNormal_iff.2 ⟨strict, ?_⟩
  intro l hl t ht
  haveI : Nonempty (Set.Iio l) := ⟨⟨0, hl.bot_lt⟩⟩
  let u := ⨆ b : Set.Iio l, Diag p f b.1
  have hl0 : l ≠ 0 := hl.ne_bot
  have fixe : ∀ i, fam p f l i u = u := by
    intro i
    have hm := fam_normal H hn hp l i
    apply le_antisymm _ hm.strictMono.le_apply
    have upper : ∀ b'' : Set.Iio l, i.1.1 < b''.1 → fam p f l i (Diag p f b''.1) = Diag p f b''.1 := by
      intro b'' hb''
      have fa := sec_fix_of H hn hp hb'' ⟨0, rfl⟩
      rcases i with ⟨b, _ | q⟩
      · exact fa.1
      · exact fa.2 q.1 q.2
    dsimp only [u]
    rw [hm.map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro b
    let m : Set.Iio l := ⟨max i.1.1 b.1 + 1, hl.add_one_lt (max_lt i.1.2 b.2)⟩
    have im : i.1.1 < m.1 := (le_max_left _ _).trans_lt (lt_add_one _)
    have bm : b.1 < m.1 := (le_max_right _ _).trans_lt (lt_add_one _)
    exact (hm.monotone (strict bm).le).trans
      ((upper m im).le.trans (Ordinal.le_iSup (fun b : Set.Iio l => Diag p f b.1) m))
  have hu : u ∈ Set.range (derivFamily (fam p f l)) :=
    (mem_range_derivFamily (fam_normal H hn hp l)).2 fixe
  obtain ⟨o, ho⟩ := hu
  change Sec p f l 0 ≤ t
  rw [sec_of_ne p f hl0]
  exact ((isNormal_derivFamily _).monotone (zero_le (a := o))).trans
    (ho.le.trans (Ordinal.iSup_le (fun j => ht j.1 j.2)))

end level

/-- Every diagonal is normal. -/
theorem diag_normal : ∀ (p : O) {f : O → O}, IsNormal f → 0 < f 0 → IsNormal (Diag p f) := by
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ih => exact fun hn hp => diag_normal_of (fun q hq _ hg hg0 => ih q hq hg hg0) hn hp

private theorem H_all (p : O) : ∀ q < p, ∀ {g : O → O}, IsNormal g → 0 < g 0 → IsNormal (Diag q g) :=
  fun q _ _ => diag_normal q

variable {f : O → O}

theorem sec_normal (p : O) (hn : IsNormal f) (hp : 0 < f 0) (a : O) : IsNormal (Sec p f a) :=
  (sec_basic (H_all p) hn hp a).1

theorem sec_pos (p : O) (hn : IsNormal f) (hp : 0 < f 0) (a : O) : 0 < Sec p f a 0 :=
  (sec_basic (H_all p) hn hp a).2

/-- The range law: a positive coefficient imposes every earlier fixed-point equation. -/
theorem mem_range_sec (p : O) (hn : IsNormal f) (hp : 0 < f 0) {a z : O} (ha : a ≠ 0) :
    z ∈ Set.range (Sec p f a) ↔ ∀ b < a, FixAll p (Sec p f b) z :=
  mem_range_sec_of (H_all p) hn hp ha

theorem sec_fix (p : O) (hn : IsNormal f) (hp : 0 < f 0) {a b z : O} (hb : b < a)
    (hz : z ∈ Set.range (Sec p f a)) : FixAll p (Sec p f b) z :=
  sec_fix_of (H_all p) hn hp hb hz

/-- Ranges shrink as the coefficient grows. -/
theorem range_sec_mono (p : O) (hn : IsNormal f) (hp : 0 < f 0) {a b z : O} (hab : b ≤ a)
    (hz : z ∈ Set.range (Sec p f a)) : z ∈ Set.range (Sec p f b) := by
  rcases hab.lt_or_eq with lt | rfl
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [sec_zero_coef]
      have := (sec_fix p hn hp lt hz).1
      rw [sec_zero_coef] at this
      exact ⟨z, this⟩
    · exact (mem_range_sec p hn hp hb).2 fun b' hb' => sec_fix p hn hp (hb'.trans lt) hz
  · exact hz

theorem range_sec_base (p : O) (hn : IsNormal f) (hp : 0 < f 0) {a z : O}
    (hz : z ∈ Set.range (Sec p f a)) : z ∈ Set.range f := by
  have := range_sec_mono p hn hp (zero_le (a := a)) hz
  rwa [sec_zero_coef] at this

/-- A value of a positive section is a fixed point of the base. -/
theorem base_fix_of_sec (p : O) (hn : IsNormal f) (hp : 0 < f 0) {a z : O} (ha : 0 < a)
    (hz : z ∈ Set.range (Sec p f a)) : f z = z := by
  have := (sec_fix p hn hp ha hz).1
  rwa [sec_zero_coef] at this

theorem diag_eq_self_iff (p : O) (hn : IsNormal f) (hp : 0 < f 0) {z : O} (hz : 0 < z) :
    Diag p f z = z ↔ z ∈ Set.range (Sec p f z) := by
  constructor
  · intro h; exact ⟨0, h⟩
  · rintro ⟨y, hy⟩
    apply le_antisymm _ (diag_normal p hn hp).strictMono.le_apply
    exact ((sec_normal p hn hp z).monotone (zero_le (a := y))).trans hy.le

theorem le_diag (p : O) (hn : IsNormal f) (hp : 0 < f 0) (a : O) : a ≤ Sec p f a 0 :=
  (diag_normal p hn hp).strictMono.le_apply

/-! ### Klammersymbole -/

abbrev Entry := O × O

/-- `V f K x`: entries applied head first. -/
noncomputable def V (f : O → O) : List Entry → O → O
  | [] => f
  | e :: K => V (Sec e.1 f e.2) K

theorem V_nil (f : O → O) : V f [] = f := rfl

theorem V_cons (f : O → O) (e : Entry) (K : List Entry) : V f (e :: K) = V (Sec e.1 f e.2) K := rfl

/-- Strictly decreasing positions. -/
def Dec (K : List Entry) : Prop := K.Pairwise (fun s t => t.1 < s.1)

theorem V_props (hn : IsNormal f) (hp : 0 < f 0) (K : List Entry) :
    IsNormal (V f K) ∧ 0 < V f K 0 ∧ (∀ z ∈ Set.range (V f K), z ∈ Set.range f) ∧
      ∀ x, ∀ e ∈ K, e.2 ≤ V f K x := by
  induction K generalizing f with
  | nil => exact ⟨hn, hp, fun _ h => h, fun _ e he => absurd he List.not_mem_nil⟩
  | cons e K ih =>
    have sn := sec_normal e.1 hn hp e.2
    have sp := sec_pos e.1 hn hp e.2
    obtain ⟨n', p', r', c'⟩ := ih sn sp
    rw [V_cons]
    refine ⟨n', p', fun z hz => range_sec_base e.1 hn hp (r' z hz), fun x c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨y, hy⟩ := r' _ ⟨x, rfl⟩
      exact (le_diag c.1 hn hp c.2).trans ((sn.strictMono.monotone zero_le).trans hy.le)
    · exact c' x c hc

theorem V_normal (hn : IsNormal f) (hp : 0 < f 0) (K : List Entry) : IsNormal (V f K) :=
  (V_props hn hp K).1

theorem V_pos (hn : IsNormal f) (hp : 0 < f 0) (K : List Entry) (x : O) : 0 < V f K x :=
  (V_props hn hp K).2.1.trans_le ((V_normal hn hp K).strictMono.monotone zero_le)

theorem coef_le (hn : IsNormal f) (hp : 0 < f 0) {K : List Entry} (x : O) {e : Entry}
    (he : e ∈ K) : e.2 ≤ V f K x := (V_props hn hp K).2.2.2 x e he

theorem arg_le (hn : IsNormal f) (hp : 0 < f 0) (K : List Entry) (x : O) : x ≤ V f K x :=
  (V_normal hn hp K).strictMono.le_apply

theorem mem_range_head (hn : IsNormal f) (hp : 0 < f 0) (p a : O) (K : List Entry) (x : O) :
    V f ((p, a) :: K) x ∈ Set.range (Sec p f a) :=
  (V_props (sec_normal p hn hp a) (sec_pos p hn hp a) K).2.2.1 _ ⟨x, rfl⟩

theorem V_zero_head (f : O → O) (p : O) (K : List Entry) : V f ((p, 0) :: K) = V f K := by
  rw [V_cons, sec_zero_coef]

theorem V_allzero (f : O → O) : ∀ (K : List Entry), (∀ e ∈ K, e.2 = 0) → V f K = f
  | [], _ => rfl
  | e :: K, h => by
    rw [V_cons, h e (by simp), sec_zero_coef]
    exact V_allzero f K (fun s hs => h s (by simp [hs]))

/-- A nonzero coefficient lifts the value above `f 0`. -/
theorem lt_of_nonzero (hn : IsNormal f) (hp : 0 < f 0) : ∀ (K : List Entry) (y : O),
    (∃ e ∈ K, e.2 ≠ 0) → f 0 < V f K y
  | [], _, h => by simp at h
  | e :: K, y, h => by
    rcases eq_or_ne e.2 0 with h0 | h0
    · have h' : ∃ s ∈ K, s.2 ≠ 0 := by
        obtain ⟨s, hs, ne⟩ := h
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (ne h0).elim
        · exact ⟨s, hs, ne⟩
      rw [V_cons, h0, sec_zero_coef]
      exact lt_of_nonzero hn hp K y h'
    · have w := mem_range_head hn hp e.1 e.2 K y
      have fx := base_fix_of_sec e.1 hn hp (pos_iff_ne_zero.2 h0) w
      have pos := V_pos hn hp (e :: K) y
      exact (hn.strictMono pos).trans_eq fx

/-! ### Absorption and the fixed-point lemma -/

/-- A common fixed point of `g` and of every diagonal of `g` below `π` is fixed by `V g K`
for every `K` with positions below `π` and coefficients below the point. -/
theorem absorb : ∀ (K : List Entry) {g : O → O} {π z : O}, IsNormal g → 0 < g 0 → Dec K →
    (∀ e ∈ K, e.1 < π) → (∀ e ∈ K, e.2 < z) → FixAll π g z → V g K z = z
  | [], _, _, _, _, _, _, _, _, fx => fx.1
  | e :: K, g, π, z, hn, hp, dec, pos, coef, fx => by
    rw [V_cons]
    have dec' := List.pairwise_cons.mp dec
    have hz : z ∈ Set.range (Sec e.1 g z) := ⟨0, fx.2 e.1 (pos e (by simp))⟩
    have f2 := sec_fix e.1 hn hp (coef e (by simp)) hz
    exact absorb K (sec_normal e.1 hn hp e.2) (sec_pos e.1 hn hp e.2) dec'.2
      (fun s hs => dec'.1 s hs) (fun s hs => coef s (by simp [hs])) f2

/-! ### Comparison at a first difference -/

/-- (S1) Equal head positions, smaller head coefficient on the left. -/
theorem lt_head_lt (hn : IsNormal f) (hp : 0 < f 0) {π a b : O} (ab : a < b) {P Q : List Entry}
    (dP : Dec P) (posP : ∀ e ∈ P, e.1 < π) (y x : O) :
    V f ((π, a) :: P) y < V f ((π, b) :: Q) x ↔
      (∀ e ∈ P, e.2 < V f ((π, b) :: Q) x) ∧ y < V f ((π, b) :: Q) x := by
  constructor
  · intro lt
    exact ⟨fun e he => (coef_le hn hp y (List.mem_cons_of_mem _ he)).trans_lt lt,
      (arg_le hn hp _ y).trans_lt lt⟩
  · rintro ⟨small, ylt⟩
    set z := V f ((π, b) :: Q) x
    have fx := sec_fix π hn hp ab (mem_range_head hn hp π b Q x)
    have ab' := absorb P (sec_normal π hn hp a) (sec_pos π hn hp a) dP posP small fx
    rw [V_cons]
    exact ((V_normal (sec_normal π hn hp a) (sec_pos π hn hp a) P).strictMono ylt).trans_eq ab'

/-- The exact equality test: with `c` a common fixed point of `g` and its diagonals,
`V g K y = c` exactly when the first coefficient equal to `c` is followed by zero
coefficients and argument `0`, or, with no coefficient equal to `c`, when `y = c`. -/
def E (c : O) : List Entry → O → Prop
  | [], y => y = c
  | e :: K, y => if e.2 = c then (∀ s ∈ K, s.2 = 0) ∧ y = 0 else E c K y

theorem E_spec : ∀ (K : List Entry) {g : O → O} {π c : O}, IsNormal g → 0 < g 0 → Dec K →
    (∀ e ∈ K, e.1 < π) → (∀ e ∈ K, e.2 ≤ c) → FixAll π g c → ∀ y, V g K y = c ↔ E c K y
  | [], g, π, c, hn, _, _, _, _, fx, y => by
    change g y = c ↔ y = c
    conv_lhs => rw [← fx.1]
    exact hn.strictMono.injective.eq_iff
  | e :: K, g, π, c, hn, hp, dec, pos, le, fx, y => by
    have dec' := List.pairwise_cons.mp dec
    rw [V_cons]
    simp only [E]
    have sn := sec_normal e.1 hn hp e.2
    have sp := sec_pos e.1 hn hp e.2
    split_ifs with hc
    · have h0 : Sec e.1 g e.2 0 = c := by rw [hc]; exact fx.2 e.1 (pos e (by simp))
      constructor
      · intro eqn
        by_cases allz : ∀ s ∈ K, s.2 = 0
        · refine ⟨allz, ?_⟩
          rw [V_allzero _ K allz] at eqn
          exact sn.strictMono.injective (eqn.trans h0.symm)
        · push Not at allz
          have lt := lt_of_nonzero sn sp K y allz
          rw [h0, eqn] at lt
          exact (lt_irrefl _ lt).elim
      · rintro ⟨allz, rfl⟩
        rw [V_allzero _ K allz]
        exact h0
    · have ec : e.2 < c := lt_of_le_of_ne (le e (by simp)) hc
      have hz : c ∈ Set.range (Sec e.1 g c) := ⟨0, fx.2 e.1 (pos e (by simp))⟩
      have f2 := sec_fix e.1 hn hp ec hz
      exact E_spec K sn sp dec'.2 (fun s hs => dec'.1 s hs) (fun s hs => le s (by simp [hs])) f2 y

/-- (S3) Equal head positions, smaller head coefficient on the right. `c` is the left value. -/
theorem lt_head_gt (hn : IsNormal f) (hp : 0 < f 0) {π a b : O} (ba : b < a) {P Q : List Entry}
    (dQ : Dec Q) (posQ : ∀ e ∈ Q, e.1 < π) (y x : O) :
    V f ((π, a) :: P) y < V f ((π, b) :: Q) x ↔
      (∃ e ∈ Q, V f ((π, a) :: P) y < e.2) ∨ V f ((π, a) :: P) y < x ∨
        (((∃ e ∈ Q, e.2 = V f ((π, a) :: P) y) ∨ x = V f ((π, a) :: P) y) ∧
          ¬E (V f ((π, a) :: P) y) Q x) := by
  set c := V f ((π, a) :: P) y with hc
  set A := V f ((π, b) :: Q) x with hA
  have sn := sec_normal π hn hp b
  have sp := sec_pos π hn hp b
  have hAQ : A = V (Sec π f b) Q x := rfl
  have fx := sec_fix π hn hp ba (mem_range_head hn hp π a P y)
  constructor
  · intro lt
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    by_cases some : (∃ e ∈ Q, e.2 = c) ∨ x = c
    · have e := (E_spec Q sn sp dQ posQ h1 fx x).2 (h3 some)
      rw [← hAQ] at e
      exact (lt_irrefl _) (e ▸ lt)
    · push Not at some
      have strict : ∀ e ∈ Q, e.2 < c := fun e he => lt_of_le_of_ne (h1 e he) (some.1 e he)
      have xc : x < c := lt_of_le_of_ne h2 some.2
      have ab' := absorb Q sn sp dQ posQ strict fx
      have Ac : A < c := ((V_normal sn sp Q).strictMono xc).trans_eq ab'
      exact lt_asymm lt Ac
  · rintro (⟨e, he, ce⟩ | cx | ⟨some, notE⟩)
    · exact ce.trans_le (coef_le hn hp x (List.mem_cons_of_mem _ he))
    · exact cx.trans_le (arg_le hn hp _ x)
    · have cle : c ≤ A := by
        rcases some with ⟨e, he, eq⟩ | rfl
        · rw [← eq]; exact coef_le hn hp x (List.mem_cons_of_mem _ he)
        · exact arg_le hn hp _ _
      rcases cle.lt_or_eq with lt | eq
      · exact lt
      · exfalso
        have allle : ∀ e ∈ Q, e.2 ≤ c := fun e he =>
          eq ▸ coef_le hn hp x (List.mem_cons_of_mem _ he)
        exact notE ((E_spec Q sn sp dQ posQ allle fx x).1 (by rw [← hAQ]; exact eq.symm))

/-! ### Prefixes -/

/-- The base reached after a common prefix. -/
noncomputable def W (f : O → O) : List Entry → O → O
  | [] => f
  | e :: pre => W (Sec e.1 f e.2) pre

theorem W_props (hn : IsNormal f) (hp : 0 < f 0) (pre : List Entry) :
    IsNormal (W f pre) ∧ 0 < W f pre 0 := by
  induction pre generalizing f with
  | nil => exact ⟨hn, hp⟩
  | cons e pre ih => exact ih (sec_normal e.1 hn hp e.2) (sec_pos e.1 hn hp e.2)

theorem V_append (f : O → O) (pre K : List Entry) : V f (pre ++ K) = V (W f pre) K := by
  induction pre generalizing f with
  | nil => rfl
  | cons e pre ih => rw [List.cons_append, V_cons, ih]; rfl

end LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
