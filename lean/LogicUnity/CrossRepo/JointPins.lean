import LogicUnity.CrossRepo.ReflectionCertificatesClean
import Mathlib.Order.WellFounded

/-! Joint pins: one response that moves several points at once.

A row of width `n` is a pair of increasing lists `x 0 < … < x n`, `y 0 < … < y n` with
`x i ≤ y i`.  `E n x y` says: every finite set of points below the roof `y n` has an order
preserving response into the points below `x n` that fixes everything below `x 0`, sends every
`y i` to `x i`, and keeps all rows of every width.  The definition is by recursion on the roof.

* `n = 0` is Carlson's `≤₁` read in the order together with all these rows, positively.
* `x = (a,b)`, `y = (b,c)` is the one-point relation, here with rows of every width kept.
* A Qi row `zs` of step `l` is `x = zs` without its last `l` entries, `y = zs` without its first. -/
namespace LogicUnity.CrossRepo.JointPins

variable {Ω : Type*} [LinearOrder Ω]

structure Shape (n : ℕ) (x y : ℕ → Ω) : Prop where
  left : ∀ i j, i < j → j ≤ n → x i < x j
  right : ∀ i j, i < j → j ≤ n → y i < y j
  le : ∀ i ≤ n, x i ≤ y i

/-- A response `h` to the finite test `F` for the row `(x,y)`, keeping the rows `old`. -/
structure Response (n : ℕ) (x y : ℕ → Ω) (old : ℕ → (ℕ → Ω) → (ℕ → Ω) → Prop)
    (new : ℕ → (ℕ → Ω) → (ℕ → Ω) → Prop) (F : Finset Ω) (h : Ω → Ω) : Prop where
  mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q
  fix : ∀ p ∈ F, p < x 0 → h p = p
  pin : ∀ i ≤ n, y i ∈ F → h (y i) = x i
  bound : ∀ p ∈ F, h p < x n
  keep : ∀ m u v, old m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → new m (h ∘ u) (h ∘ v)

def step (c : Ω) (prev : ∀ d < c, ℕ → (ℕ → Ω) → (ℕ → Ω) → Prop)
    (n : ℕ) (x y : ℕ → Ω) : Prop :=
  Shape n x y ∧ ∀ F : Finset Ω, (∀ p ∈ F, p < c) → ∃ h : Ω → Ω,
    Response n x y (fun m u v => ∃ lt : v m < c, prev (v m) lt m u v)
      (fun m u v => ∃ lt : v m < c, prev (v m) lt m u v) F h

variable [WellFoundedLT Ω]

noncomputable def atTop (c : Ω) : ℕ → (ℕ → Ω) → (ℕ → Ω) → Prop := wellFounded_lt.fix step c

/-- The canonical joint-pin relation. -/
def E (n : ℕ) (x y : ℕ → Ω) : Prop := atTop (y n) n x y

variable {n m : ℕ} {x y z u v : ℕ → Ω}

theorem unfold_E : E n x y ↔ Shape n x y ∧
    ∀ F : Finset Ω, (∀ p ∈ F, p < y n) → ∃ h, Response n x y E E F h := by
  have eq : E n x y = step (y n) (fun d _ => atTop d) n x y := by
    unfold E atTop
    rw [wellFounded_lt.fix_eq]
  rw [eq, step]
  refine and_congr_right fun sh => forall_congr' fun F => ?_
  refine forall_congr' fun low => exists_congr fun h => ?_
  constructor
  · rintro ⟨a, b, c, d, k⟩
    exact ⟨a, b, c, d, fun m u v f inF =>
      (k m u v ⟨low _ (inF m le_rfl).2, f⟩ inF).2⟩
  · rintro ⟨a, b, c, d, k⟩
    exact ⟨a, b, c, d, fun m u v f inF =>
      ⟨(d _ (inF m le_rfl).2).trans_le (sh.le n le_rfl), k m u v f.2 inF⟩⟩

theorem E.shape (h : E n x y) : Shape n x y := (unfold_E.mp h).1

theorem E.respond (h : E n x y) (F : Finset Ω) (low : ∀ p ∈ F, p < y n) :
    ∃ f, Response n x y E E F f := (unfold_E.mp h).2 F low

/-- Only the entries up to the width matter. -/
theorem E.congr (h : E n x y) (hx : ∀ i ≤ n, x i = u i) (hy : ∀ i ≤ n, y i = v i) : E n u v := by
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · exact fun i j ij jn => hx i (by omega) ▸ hx j jn ▸ h.shape.left i j ij jn
  · exact fun i j ij jn => hy i (by omega) ▸ hy j jn ▸ h.shape.right i j ij jn
  · exact fun i hi => hx i hi ▸ hy i hi ▸ h.shape.le i hi
  · obtain ⟨f, r⟩ := h.respond F (by rwa [hy n le_rfl])
    exact ⟨f, r.mono, hx 0 (Nat.zero_le _) ▸ r.fix,
      fun i hi => hx i hi ▸ hy i hi ▸ r.pin i hi, hx n le_rfl ▸ r.bound, r.keep⟩

/-! ### The general laws -/

theorem E.refl (inc : ∀ i j, i < j → j ≤ n → x i < x j) : E n x x :=
  unfold_E.mpr ⟨⟨inc, inc, fun _ _ => le_rfl⟩, fun _ low =>
    ⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl, fun _ _ _ => rfl, low, fun _ _ _ f _ => f⟩⟩

/-- **Rows compose.** -/
theorem E.comp (h : E n x y) (k : E n y z) : E n x z := by
  classical
  refine unfold_E.mpr ⟨⟨h.shape.left, k.shape.right,
    fun i hi => (h.shape.le i hi).trans (k.shape.le i hi)⟩, fun F low => ?_⟩
  obtain ⟨g, rg⟩ := k.respond F low
  have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem g hp
  obtain ⟨f, rf⟩ := h.respond (F.image g) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact rg.bound p hp)
  refine ⟨f ∘ g, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp q hq l => rf.mono _ (im p hp) _ (im q hq) (rg.mono p hp q hq l)
  · intro p hp l
    have e := rg.fix p hp (l.trans_le (h.shape.le 0 (Nat.zero_le _)))
    have q := rf.fix (g p) (im p hp) (by rwa [e])
    simpa only [Function.comp_apply, e] using q
  · intro i hi hz
    have e := rg.pin i hi hz
    have q := rf.pin i hi (e ▸ im _ hz)
    simpa only [Function.comp_apply, e] using q
  · exact fun p hp => rf.bound _ (im p hp)
  · exact fun m u v old inF => rf.keep m _ _ (rg.keep m u v old inF)
      fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

/-- **Subrows** that keep the first entry. -/
theorem E.restrict (h : E n x y) {φ : ℕ → ℕ} (inc : ∀ i j, i < j → j ≤ m → φ i < φ j)
    (zero : φ 0 = 0) (last : φ m ≤ n) : E m (x ∘ φ) (y ∘ φ) := by
  classical
  have le (i) (hi : i ≤ m) : φ i ≤ n := by
    rcases hi.eq_or_lt with rfl | l
    exacts [last, (inc i m l le_rfl).le.trans last]
  refine unfold_E.mpr ⟨⟨fun i j ij jm => h.shape.left _ _ (inc i j ij jm) (le j jm),
    fun i j ij jm => h.shape.right _ _ (inc i j ij jm) (le j jm),
    fun i hi => h.shape.le _ (le i hi)⟩, fun F low => ?_⟩
  change ∀ p ∈ F, p < y (φ m) at low
  rcases last.eq_or_lt with e | l
  · obtain ⟨f, r⟩ := h.respond F (by rwa [← e])
    exact ⟨f, r.mono, by simpa [zero] using r.fix, fun i hi => r.pin _ (le i hi),
      by simpa [e] using r.bound, r.keep⟩
  · have yl := h.shape.right _ _ l le_rfl
    obtain ⟨f, r⟩ := h.respond (insert (y (φ m)) F) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      exacts [yl, (low p hp).trans yl])
    have sub (p) (hp : p ∈ F) : p ∈ insert (y (φ m)) F := Finset.mem_insert_of_mem hp
    refine ⟨f, fun p hp q hq => r.mono p (sub p hp) q (sub q hq),
      fun p hp => by simpa [zero] using r.fix p (sub p hp),
      fun i hi hy => r.pin _ (le i hi) (sub _ hy), fun p hp => ?_,
      fun m u v old inF => r.keep m u v old fun i hi => ⟨sub _ (inF i hi).1, sub _ (inF i hi).2⟩⟩
    exact (r.mono p (sub p hp) _ (by simp) (low p hp)).trans_eq (r.pin _ last (by simp))

def cons (p : Ω) (x : ℕ → Ω) : ℕ → Ω
  | 0 => p
  | i + 1 => x i

/-- **A fixed point** below the row may be added as a pin. -/
theorem E.param (h : E n x y) {p : Ω} (px : p < x 0) : E (n + 1) (cons p x) (cons p y) := by
  have low0 := px.trans_le (h.shape.le 0 (Nat.zero_le _))
  have up {w : ℕ → Ω} (w0 : p < w 0) (inc : ∀ i j, i < j → j ≤ n → w i < w j) :
      ∀ i j, i < j → j ≤ n + 1 → cons p w i < cons p w j := by
    intro i j ij jn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rcases i with _ | i
    · rcases Nat.eq_zero_or_pos j with rfl | j0
      exacts [w0, w0.trans (inc 0 j j0 (by omega))]
    · exact inc i j (by omega) (by omega)
  refine unfold_E.mpr ⟨⟨up px h.shape.left, up low0 h.shape.right, ?_⟩, fun F low => ?_⟩
  · rintro (_ | i) hi
    exacts [le_rfl, h.shape.le i (by omega)]
  · obtain ⟨f, r⟩ := h.respond F low
    refine ⟨f, r.mono, fun q hq l => r.fix q hq (l.trans px), ?_, r.bound, r.keep⟩
    rintro (_ | i) hi hy
    exacts [r.fix p hy px, r.pin i (by omega) hy]

/-- **Roofs go down, and bounds go up** as long as some point is pinned below the roof. -/
theorem E.weaken (h : E n x y) {e c : Ω} (he : x n ≤ e) (ec : e ≤ c) (hc : c ≤ y n)
    (gap : ∀ i < n, y i < c) (free : 0 < n ∨ e = x n) :
    E n (Function.update x n e) (Function.update y n c) := by
  have xu (i) (hi : i < n) : Function.update x n e i = x i := Function.update_of_ne hi.ne _ _
  have yu (i) (hi : i < n) : Function.update y n c i = y i := Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jn
    rw [xu i (by omega)]
    rcases jn.eq_or_lt with rfl | l
    · rw [Function.update_self]; exact (h.shape.left i j ij le_rfl).trans_le he
    · rw [xu j l]; exact h.shape.left i j ij jn
  · intro i j ij jn
    rw [yu i (by omega)]
    rcases jn.eq_or_lt with rfl | l
    · rw [Function.update_self]; exact gap i ij
    · rw [yu j l]; exact h.shape.right i j ij jn
  · intro i hi
    rcases hi.eq_or_lt with rfl | l
    · simpa using ec
    · rw [xu i l, yu i l]; exact h.shape.le i hi
  · rw [Function.update_self] at low
    obtain ⟨f, r⟩ := h.respond F fun p hp => (low p hp).trans_le hc
    refine ⟨f, r.mono, fun p hp l => ?_, fun i hi hy => ?_, fun p hp => ?_, r.keep⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · rw [Function.update_self, free.resolve_left (lt_irrefl 0)] at l
        exact r.fix p hp l
      · rw [xu 0 n0] at l; exact r.fix p hp l
    · rcases hi.eq_or_lt with rfl | l
      · rw [Function.update_self] at hy; exact absurd (low _ hy) (lt_irrefl _)
      · rw [yu i l] at hy ⊢; rw [xu i l]; exact r.pin i hi hy
    · rw [Function.update_self]; exact (r.bound p hp).trans_le he

/-! ### Roofs rise along the width-zero relation -/

/-- Width zero: `a ≤₁ c` in the structure of the order with all rows. -/
def Reach (a c : Ω) : Prop := E 0 (fun _ => a) (fun _ => c)

theorem Reach.lower {a w c : Ω} (h : Reach a c) (aw : a ≤ w) (wc : w ≤ c) : Reach a w :=
  (E.weaken h (e := a) (c := w) le_rfl aw wc (by omega) (.inr rfl)).congr
    (by intro i hi; obtain rfl : i = 0 := by omega
        simp)
    (by intro i hi; obtain rfl : i = 0 := by omega
        simp)

/-- **Lift.** If the roof `a` of a row satisfies `a ≤₁ c`, the row also has roof `c`. -/
theorem E.lift (h : E n x y) {c : Ω} (r : Reach (y n) c) : E n x (Function.update y n c) := by
  classical
  have ac : y n ≤ c := r.shape.le 0 le_rfl
  have yu (i) (hi : i < n) : Function.update y n c i = y i := Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨h.shape.left, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jn
    rw [yu i (by omega)]
    rcases jn.eq_or_lt with rfl | l
    · rw [Function.update_self]; exact (h.shape.right i j ij le_rfl).trans_le ac
    · rw [yu j l]; exact h.shape.right i j ij jn
  · intro i hi
    rcases hi.eq_or_lt with rfl | l
    · rw [Function.update_self]; exact (h.shape.le i le_rfl).trans ac
    · rw [yu i l]; exact h.shape.le i hi
  · rw [Function.update_self] at low
    obtain ⟨g, rg⟩ := r.respond F low
    have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem g hp
    obtain ⟨f, rf⟩ := h.respond (F.image g) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact rg.bound p hp)
    refine ⟨f ∘ g, ?_, ?_, ?_, fun p hp => rf.bound _ (im p hp), ?_⟩
    · exact fun p hp q hq l => rf.mono _ (im p hp) _ (im q hq) (rg.mono p hp q hq l)
    · intro p hp l
      have e : g p = p := rg.fix p hp (l.trans_le
        ((h.shape.le 0 (Nat.zero_le _)).trans (by
          rcases Nat.eq_zero_or_pos n with rfl | n0
          exacts [le_rfl, (h.shape.right 0 n n0 le_rfl).le])))
      have q := rf.fix (g p) (im p hp) (by rwa [e])
      simpa only [Function.comp_apply, e] using q
    · intro i hi hy
      rcases hi.eq_or_lt with rfl | l
      · rw [Function.update_self] at hy; exact absurd (low _ hy) (lt_irrefl _)
      · rw [yu i l] at hy ⊢
        have e : g (y i) = y i := rg.fix _ hy (h.shape.right i n l le_rfl)
        have q := rf.pin i hi (e ▸ im _ hy)
        simpa only [Function.comp_apply, e] using q
    · exact fun m u v old inF => rf.keep m _ _ (rg.keep m u v old inF)
        fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

/-- A row whose every pin is the next point: `x (i+1) = y i`. -/
def Shift (n : ℕ) (x y : ℕ → Ω) : Prop := ∀ i < n, x (i + 1) = y i

/-- The first point of a shift row reaches every one of its roofs. -/
theorem E.floor (h : E n x y) (s : Shift n x y) : ∀ i ≤ n, Reach (x 0) (y i) := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    refine (h.restrict (m := 0) (φ := id) (by omega) rfl (Nat.zero_le _)).congr ?_ ?_ <;>
      (intro i hi; obtain rfl : i = 0 := by omega
       rfl)
  | succ i ih =>
    intro hi
    have inner := ih (by omega)
    have row : E (i + 1) x y := h.restrict (φ := id) (fun _ _ l _ => l) rfl hi
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ =>
      (inner.shape.le 0 le_rfl).trans (h.shape.right i (i + 1) (by omega) hi).le⟩, fun F low => ?_⟩
    obtain ⟨g, rg⟩ := row.respond F low
    have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem g hp
    obtain ⟨f, rf⟩ := inner.respond (F.image g) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (rg.bound p hp).trans_eq (s i (by omega)))
    refine ⟨f ∘ g, ?_, ?_, ?_, fun p hp => rf.bound _ (im p hp), ?_⟩
    · exact fun p hp q hq l => rf.mono _ (im p hp) _ (im q hq) (rg.mono p hp q hq l)
    · intro p hp l
      have e := rg.fix p hp l
      have q := rf.fix (g p) (im p hp) (by rwa [e])
      simpa only [Function.comp_apply, e] using q
    · exact fun _ _ hy => absurd (low _ hy) (lt_irrefl _)
    · exact fun m u v old inF => rf.keep m _ _ (rg.keep m u v old inF)
        fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

/-- **Incoming rows.** A row that starts and stays below `x 0`, with roof at the first moved
point of a shift row, also has the roof of that shift row. -/
theorem E.incoming (h : E n x y) (s : Shift n x y) (k : E m u v) (um : u m < x 0)
    (top : v m = y 0) : E m u (Function.update v m (y n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · exact k.congr (fun _ _ => rfl) fun i hi => by
      rcases hi.eq_or_lt with rfl | l
      · rw [Function.update_self, top]
      · rw [Function.update_of_ne l.ne]
  have y0n := h.shape.right 0 n n0 le_rfl
  have ul (i) (hi : i ≤ m) : u i < x 0 := by
    rcases hi.eq_or_lt with rfl | l
    exacts [um, (k.shape.left i m l le_rfl).trans um]
  have vl (i) (hi : i ≤ m) : v i ≤ y 0 := by
    rcases hi.eq_or_lt with rfl | l
    exacts [top.le, (k.shape.right i m l le_rfl).le.trans_eq top]
  have vu (i) (hi : i < m) : Function.update v m (y n) i = v i := Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨k.shape.left, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jm
    rw [vu i (by omega)]
    rcases jm.eq_or_lt with rfl | l
    · rw [Function.update_self]; exact (vl i (by omega)).trans_lt y0n
    · rw [vu j l]; exact k.shape.right i j ij jm
  · intro i hi
    rcases hi.eq_or_lt with rfl | l
    · rw [Function.update_self]
      exact (um.le.trans (h.shape.le 0 (Nat.zero_le _))).trans y0n.le
    · rw [vu i l]; exact k.shape.le i hi
  rw [Function.update_self] at low
  let G := F ∪ ((Finset.range (m + 1)).image u ∪ (Finset.range (m + 1)).image v)
  have uG (i) (hi : i ≤ m) : u i ∈ G := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem u (by simpa [Nat.lt_succ_iff] using hi)))
  have vG (i) (hi : i ≤ m) : v i ∈ G := Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem v (by simpa [Nat.lt_succ_iff] using hi)))
  have FG (p) (hp : p ∈ F) : p ∈ G := Finset.mem_union_left _ hp
  obtain ⟨g, rg⟩ := h.respond G (by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact low p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact ((ul i (by simpa [Nat.lt_succ_iff] using hi)).trans_le
        (h.shape.le 0 (Nat.zero_le _))).trans y0n
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact (vl i (by simpa [Nat.lt_succ_iff] using hi)).trans_lt y0n)
  have gu (i) (hi : i ≤ m) : g (u i) = u i := rg.fix _ (uG i hi) (ul i hi)
  have gt : g (v m) = x 0 := by
    have := vG m le_rfl
    rw [top] at this ⊢
    exact rg.pin 0 (Nat.zero_le _) this
  -- the moved row has roof `x 0`, which reaches the bound `x n`
  have moved : E m u (g ∘ v) :=
    (rg.keep m u v k fun i hi => ⟨uG i hi, vG i hi⟩).congr (fun i hi => gu i hi) fun _ _ => rfl
  have reach : Reach ((g ∘ v) m) (x n) := by
    change Reach (g (v m)) (x n)
    rw [gt]
    exact (h.floor s n le_rfl).lower (h.shape.left 0 n n0 le_rfl).le (h.shape.le n le_rfl)
  have raised := moved.lift reach
  have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem g hp
  obtain ⟨f, rf⟩ := raised.respond (F.image g) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Function.update_self]
    exact rg.bound p (FG p hp))
  refine ⟨f ∘ g, ?_, ?_, ?_, fun p hp => rf.bound _ (im p hp), ?_⟩
  · exact fun p hp q hq l => rf.mono _ (im p hp) _ (im q hq) (rg.mono p (FG p hp) q (FG q hq) l)
  · intro p hp l
    have e := rg.fix p (FG p hp) (l.trans (ul 0 (Nat.zero_le _)))
    have q := rf.fix (g p) (im p hp) (by rwa [e])
    simpa only [Function.comp_apply, e] using q
  · intro i hi hy
    rcases hi.eq_or_lt with rfl | l
    · rw [Function.update_self] at hy; exact absurd (low _ hy) (lt_irrefl _)
    · rw [vu i l] at hy ⊢
      have q := rf.pin i hi
      rw [Function.update_of_ne l.ne] at q
      exact q (im _ hy)
  · exact fun m' u' v' old inF =>
      rf.keep m' _ _ (rg.keep m' u' v' old fun i hi => ⟨FG _ (inF i hi).1, FG _ (inF i hi).2⟩)
        fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

/-! ### The number of points moved at once is a strict hierarchy -/

/-- The row of `k` joint pins along a list: `X (i+1), …, X (i+k)` go to `X i, …, X (i+k-1)`,
with roof `X (i+k+1)` and bound `X (i+k)`. -/
def Window (k : ℕ) (X : ℕ → Ω) (i : ℕ) : Prop :=
  E k (fun j => X (i + j)) (fun j => X (i + 1 + j))

theorem Window.fewer {k l : ℕ} {X : ℕ → Ω} {i : ℕ} (h : Window k X i) (lk : l ≤ k) :
    Window l X i := E.restrict (φ := id) h (fun _ _ l _ => l) rfl lk

/-- Points `X 0 < … < X N` in which every `k + 2` consecutive ones carry `k` joint pins. -/
def Path (k N : ℕ) (X : ℕ → Ω) : Prop :=
  (∀ i j, i < j → j ≤ N → X i < X j) ∧ ∀ i, i + k + 1 ≤ N → Window k X i

/-- One more joint pin at the start gives a path of the same length with a smaller start. -/
theorem Path.smaller {k N : ℕ} {X : ℕ → Ω} (h : Path k N X) (kN : k + 2 ≤ N)
    (more : Window (k + 1) X 0) : ∃ Y, Path k N Y ∧ Y 0 < X 0 := by
  classical
  obtain ⟨f, r⟩ := more.respond ((Finset.range (k + 2)).image X) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact h.1 _ _ (by have := Finset.mem_range.mp hi; omega) (by omega))
  have mem (i) (hi : i < k + 2) : X i ∈ (Finset.range (k + 2)).image X :=
    Finset.mem_image_of_mem X (Finset.mem_range.mpr hi)
  have pin (i) (hi : i ≤ k) : f (X (i + 1)) = X i := by
    have := r.pin i (by omega)
    simp only [Nat.zero_add, Nat.add_comm 1 i] at this
    exact this (mem _ (by omega))
  have start : f (X 0) < X 0 := by
    have := r.mono _ (mem 0 (by omega)) _ (mem 1 (by omega)) (h.1 0 1 (by omega) (by omega))
    rwa [pin 0 (by omega)] at this
  refine ⟨cons (f (X 0)) X, ⟨?_, ?_⟩, start⟩
  · intro i j ij jN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rcases i with _ | i
    · rcases Nat.eq_zero_or_pos j with rfl | j0
      exacts [start, start.trans (h.1 0 j j0 (by omega))]
    · exact h.1 i j (by omega) (by omega)
  · rintro (_ | i) hi
    · have moved := r.keep k _ _ (h.2 0 (by omega)) fun i hi =>
        ⟨mem _ (by omega), mem _ (by omega)⟩
      refine moved.congr (fun i hi => ?_) fun i hi => ?_
      · rcases i with _ | i
        · rfl
        · simpa [cons, Function.comp] using pin i (by omega)
      · have := pin i hi
        simpa [cons, Function.comp, Nat.add_comm 1 i] using this
    · refine (h.2 i (by omega)).congr (fun j _ => ?_) fun j _ => ?_
      · rw [show i + 1 + j = (i + j) + 1 by omega]; rfl
      · rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega]; rfl

/-- **Strictness, for every number of pins and every length.**  If there is a path with `k`
joint pins, there is one whose first `k + 3` points do not carry `k + 1` joint pins. -/
theorem strict {k N : ℕ} (kN : k + 2 ≤ N) (h : ∃ X : ℕ → Ω, Path k N X) :
    ∃ X : ℕ → Ω, Path k N X ∧ ¬ Window (k + 1) X 0 := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨a, ⟨Y, hY, rfl⟩, low⟩ :=
    wellFounded_lt.has_min {a : Ω | ∃ Y, Path k N Y ∧ Y 0 = a} ⟨_, X, hX, rfl⟩
  exact ⟨Y, hY, fun more => by
    obtain ⟨Z, hZ, l⟩ := hY.smaller kN more
    exact low _ ⟨Z, hZ, rfl⟩ l⟩

/-! ### Rows of Qi's patterns -/

/-- The Qi row `zs` of step `l`: every entry goes to the one `l` places before it. -/
def Act (zs : List Ω) (l : ℕ) : Prop :=
  0 < l ∧ ∃ n w, zs = (List.range (n + l + 1)).map w ∧ E n w (fun i => w (i + l))

/-- The joint-pin relation is a reflection system for clean Qi patterns. -/
noncomputable def system (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] :
    ReflectionCertificates.CleanRows.Sys Ω where
  Act := Act
  reflect := by
    rintro xs top l ⟨l0, n, w, e, h⟩ F low
    rw [List.range_succ, List.map_append, List.map_singleton] at e
    obtain ⟨rfl, e⟩ := List.append_inj' e rfl
    obtain rfl : top = w (n + l) := by simpa using e
    obtain ⟨f, r⟩ := h.respond F low
    refine ⟨f, r.mono, fun y hy l' => r.fix y hy (l' _ (List.mem_map.mpr
      ⟨0, List.mem_range.mpr (by omega), rfl⟩)), ?_, ?_⟩
    · intro i a b ha hb hF
      rw [List.getElem?_map] at ha hb
      have lt : i + l < n + l := by
        by_contra ge
        rw [List.getElem?_eq_none (by simpa using ge)] at hb
        cases hb
      rw [List.getElem?_range (by omega)] at ha
      rw [List.getElem?_range lt] at hb
      simp only [Option.map_some, Option.some.injEq] at ha hb
      subst ha hb
      exact r.pin i (by omega) hF
    · rintro ys m ⟨m0, k, u, rfl, old⟩ inF
      have mem (i) (hi : i < k + m + 1) : u i ∈ F :=
        inF _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      refine ⟨m0, k, f ∘ u, by rw [List.map_map], ?_⟩
      exact r.keep k _ _ old fun i hi => ⟨mem i (by omega), mem (i + m) (by omega)⟩

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.E.comp
#print axioms LogicUnity.CrossRepo.JointPins.E.incoming
#print axioms LogicUnity.CrossRepo.JointPins.strict
#print axioms LogicUnity.CrossRepo.JointPins.system
