import LogicUnity.CrossRepo.DeepTermCompare6Copy

/-! # Fixed points of the depths: the exact law

`DepthHierarchy.D β` acts on calibrated normal functions. A-R1026 left the fixed points of
`D β (ω^·)` between `FixAll (β+2)` and `FixAll β` and conjectured `FixAll (β+1)`. The exact
law, proved here for every calibrated base `h` (`Calibrates h g`):

* `D_limit_eq_sec`: at a limit `l`, `D l h = Sec l h 1` (the depth is the first section);
  `Lv_D_limit`: its whole hierarchy is the section hierarchy, `Lv (D l) h j = Sec l h j`.
* `Lv_D_eq_sec`: at **every** depth `β` and limit `α`, `Lv (D β) h α = Sec (1+β) h α`.
* `fix_D_iff`: at a non-limit depth `β`, `D β h z = z ↔ FixAll (1+β) h z`.
* `fix_D_limit_iff`: at a limit depth `l`, `D l h z = z ↔ Sec l h 1 z = z`.
* So the conjecture `Fix (D β) = FixAll (β+1)` holds exactly at finite `β` (`fix_D_nat`) and
  fails at every infinite `β` (`conj_fails_succ`, `conj_fails_limit`): the offset `1+β` of
  Schütte's coordinates vanishes from `ω` on.

The proof runs one induction on `β`; its new ingredient is the **base change** law
`sec_deriv`: a section at a positive position does not see the difference between `h` and
the enumeration `deriv h` of its fixed points (`fixAll_deriv`), the transfinite form of
`VeblenLink.Sec_deriv`.

Consequences for the copy-head stems (`lit`, `DeepCalibration`), on calibrated `(h, g)`:

* `lit_limit_val`: `lit γ g s` (γ a limit) is the least point of `FixAll γ h` above `s`;
* `lit_succ_val`: `lit (q+1) g s` is the least value of `Sec q h (ω^ω^s)` above `s`;
* `it_lit_limit`: for `γ ≥ 1` and a limit `α`, `it (lit γ) α g` steps in the range of
  `Sec γ h α`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA hiding O
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.OpusA4 hiding Good
open LogicUnity.CrossRepo.DepthHierarchy (D E D_zero D_succ D_limit E_zero E_succ good_depth
  range_limit)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec Diag FixAll sec_zero_coef sec_normal
  sec_pos mem_range_sec sec_fix diag_normal diag_eq_self_iff)

abbrev O := Ordinal.{0}

/-! ## 0. Helpers -/

/-- Normal functions with the same range are equal. -/
theorem eq_of_range {G H : O → O} (hG : IsNormal G) (hH : IsNormal H)
    (e : ∀ z, z ∈ Set.range G ↔ z ∈ Set.range H) : G = H :=
  (hG.strictMono.range_inj hH.strictMono).1 (Set.ext e)

/-- A normal function with positive value at `0` has no finite fixed point. -/
theorem omega_le_of_fix {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) {z : O} (hz : h z = z) :
    ω ≤ z := by
  have nat : ∀ n : ℕ, (n : O) < h n := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have := hn.strictMono (show (n : O) < (n+1 : ℕ) by exact_mod_cast Nat.lt_succ_self n)
      have h1 : ((n : O) + 1) ≤ h n := Order.add_one_le_of_lt ih
      calc ((n+1 : ℕ) : O) = (n : O) + 1 := by push_cast; rfl
        _ ≤ h n := h1
        _ < h (n+1 : ℕ) := this
  by_contra! hlt
  obtain ⟨n, rfl⟩ := lt_omega0.1 hlt
  exact (nat n).ne' hz

theorem fixAll_iff_range {p : O} {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) {z : O} :
    FixAll p f z ↔ z ∈ Set.range (Sec p f 1) := by
  rw [mem_range_sec p hn hp one_ne_zero]
  constructor
  · intro h b hb
    rw [Order.lt_one_iff.1 hb, sec_zero_coef]
    exact h
  · intro h
    have := h 0 zero_lt_one
    rwa [sec_zero_coef] at this

/-- One more first section over a section is the next section. -/
theorem sec_succ_eq (p : O) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (j : O) :
    Sec p (Sec p f j) 1 = Sec p f (j+1) := by
  have sn := sec_normal p hn hp j
  have sp := sec_pos p hn hp j
  apply eq_of_range (sec_normal p sn sp 1) (sec_normal p hn hp (j+1))
  intro z
  rw [← fixAll_iff_range sn sp, mem_range_sec p hn hp (add_pos_of_right zero_lt_one j).ne']
  constructor
  · intro h b hb
    rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with lt | rfl
    · have mem : z ∈ Set.range (Sec p f j) := ⟨z, h.1⟩
      exact sec_fix p hn hp lt mem
    · exact h
  · intro h
    exact h j (lt_add_one j)

/-- At a limit coefficient the range of a section is the set of common fixed points of the
earlier sections. -/
theorem sec_limit_range (p : O) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) {l : O}
    (hl : IsSuccLimit l) (z : O) :
    z ∈ Set.range (Sec p f l) ↔ ∀ j < l, Sec p f j z = z := by
  rw [mem_range_sec p hn hp hl.ne_bot]
  constructor
  · intro h j hj
    exact (h j hj).1
  · intro h b hb
    have mem : z ∈ Set.range (Sec p f (b+1)) := ⟨z, h (b+1) (hl.add_one_lt hb)⟩
    exact sec_fix p hn hp (lt_add_one b) mem

/-! ## 1. Base change -/

theorem deriv_pos {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) : 0 < deriv h 0 := by
  rw [← veblenWith_one hn]; exact veblenWith_pos hn hp

/-- The diagonal at position `0` does not see `deriv` at infinite arguments. -/
theorem diag0_deriv {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) {z : O} (hz : ω ≤ z) :
    Diag 0 (deriv h) z = Diag 0 h z := by
  change Sec 0 (deriv h) z 0 = Sec 0 h z 0
  rw [TransfiniteVeblenCodeFinite.sec_zero_eq (isNormal_deriv h) (deriv_pos hn hp),
    TransfiniteVeblenCodeFinite.sec_zero_eq hn hp, ← veblenWith_one hn,
    LogicUnity.Lanes.AstraA6.veblenWith_rebase hn, one_add_of_omega0_le hz]

/-- `FixAll` at a positive position, given base change at the positions below. -/
theorem fixAll_deriv_of {p : O} (hp1 : 1 ≤ p)
    (IH : ∀ q, 1 ≤ q → q < p → ∀ {h : O → O}, IsNormal h → 0 < h 0 → ∀ a, a ≠ 0 →
      Sec q (deriv h) a = Sec q h a)
    {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) (z : O) :
    FixAll p h z ↔ FixAll p (deriv h) z := by
  have p0 : (0 : O) < p := zero_lt_one.trans_le hp1
  have diag : ∀ {q}, q < p → ω ≤ z → Diag q (deriv h) z = Diag q h z := by
    intro q hq hz
    rcases eq_or_ne q 0 with rfl | q0
    · exact diag0_deriv hn hp hz
    · change Sec q (deriv h) z 0 = Sec q h z 0
      rw [IH q (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 q0)) hq hn hp z
        (ne_of_gt (omega0_pos.trans_le hz))]
  constructor
  · rintro ⟨hz, hd⟩
    have big := omega_le_of_fix hn hp hz
    refine ⟨?_, fun q hq => (diag hq big).trans (hd q hq)⟩
    -- `z = φ_h(z, 0)` is a fixed point of `φ_h(1, ·) = deriv h`
    have d0 : veblenWith h z 0 = z := by
      have := hd 0 p0
      change Sec 0 h z 0 = z at this
      rwa [TransfiniteVeblenCodeFinite.sec_zero_eq hn hp] at this
    have one : (1 : O) < z := one_lt_omega0.trans_le big
    have := veblenWith_veblenWith_of_lt hn one (0 : O)
    rw [d0, veblenWith_one hn] at this
    exact this
  · rintro ⟨hz, hd⟩
    have hfix : h z = z := by rw [← hz]; exact deriv_fp hn z
    have big := omega_le_of_fix hn hp hfix
    exact ⟨hfix, fun q hq => (diag hq big).symm.trans (hd q hq)⟩

/-- **Base change.** At a positive position, a section over `deriv h` with a positive
coefficient is the section over `h`. -/
theorem sec_deriv : ∀ (p : O), 1 ≤ p → ∀ {h : O → O}, IsNormal h → 0 < h 0 → ∀ a, a ≠ 0 →
    Sec p (deriv h) a = Sec p h a := by
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ihp =>
  intro hp1 h hn hp a
  have dn := isNormal_deriv h
  have dp := deriv_pos hn hp
  have FA := fixAll_deriv_of hp1 (fun q hq1 hq => ihp q hq hq1) hn hp
  induction a using WellFoundedLT.induction with
  | _ a iha =>
  intro ha
  apply eq_of_range (sec_normal p dn dp a) (sec_normal p hn hp a)
  intro z
  rw [mem_range_sec p dn dp ha, mem_range_sec p hn hp ha]
  refine forall₂_congr fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | b0
  · rw [sec_zero_coef, sec_zero_coef]; exact (FA z).symm
  · rw [iha b hb b0]

/-- `FixAll` at a positive position does not see `deriv`. -/
theorem fixAll_deriv {p : O} (hp1 : 1 ≤ p) {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) (z : O) :
    FixAll p h z ↔ FixAll p (deriv h) z :=
  fixAll_deriv_of hp1 (fun q hq1 _ => sec_deriv q hq1) hn hp z

/-! ## 2. Limit depths -/

variable {h g : O → O}

/-- Below a limit position, fixing every depth is fixing `h` and every diagonal (any
calibrated base; `DeepTermCompare6.depths_iff_fixAll` is the case `h = ω^·`). -/
theorem depths_iff_fixAll {P : O} (c : Calibrates h g) (lp : IsSuccLimit P) (z : O) :
    (∀ i < P, D i h z = z) ↔ FixAll P h z := by
  constructor
  · intro hz
    refine ⟨(TransfiniteVeblenCodeBridge.D_fix_closed 0 c z
      (hz 0 (pos_iff_ne_zero.2 lp.ne_bot))).1, fun q hq => ?_⟩
    exact (TransfiniteVeblenCodeBridge.D_fix_closed (q+1) c z
      (hz (q+1) (lp.add_one_lt hq))).2 q (lt_add_one q)
  · rintro ⟨fz, hd⟩ i hi
    have two := TransfiniteVeblenCodeBridge.two_le_of_eps (c.epsilon z fz)
    have fx := TransfiniteVeblenCodeBridge.first_fix (i+1) c.normal c.positive two
      (hd (i+1) (lp.add_one_lt hi))
    exact TransfiniteVeblenCodeBridge.fix_of_le ((good_depth i).cal c).normal
      (TransfiniteVeblenCodeBridge.D_le_sec i c) fx

/-- **At a limit depth the depth is the first section.** -/
theorem D_limit_eq_sec {P : O} (c : Calibrates h g) (lp : IsSuccLimit P) : D P h = Sec P h 1 := by
  apply eq_of_range ((good_depth P).cal c).normal (sec_normal P c.normal c.positive 1)
  intro z
  rw [range_limit lp c, depths_iff_fixAll c lp, fixAll_iff_range c.normal c.positive]

/-- At a limit depth the whole hierarchy of the depth is the section hierarchy. -/
theorem Lv_D_limit {P : O} (c : Calibrates h g) (lp : IsSuccLimit P) :
    ∀ j, Lv (D P) h j = Sec P h j := by
  have G := good_depth P
  intro j
  induction j using Ordinal.limitRecOn with
  | zero => rw [Lv_zero, sec_zero_coef]
  | add_one j ih =>
    rw [Lv_succ, D_limit_eq_sec (calibrationG G c j).1 lp, ih,
      sec_succ_eq P c.normal c.positive j]
  | limit l hl ih =>
    apply eq_of_range (calibrationG G c l).1.normal (sec_normal P c.normal c.positive l)
    intro z
    rw [range_Lv_limit G c hl, sec_limit_range P c.normal c.positive hl]
    exact forall₂_congr fun j hj => by rw [ih j hj]

/-! ## 3. Every depth -/

/-- The fixed-point law at a non-limit depth. -/
def FixLaw (β : O) : Prop :=
  ∀ {h g : O → O}, Calibrates h g → ∀ z, D β h z = z ↔ FixAll (1+β) h z

/-- The hierarchy law at a depth. -/
def LvLaw (β : O) : Prop :=
  ∀ {h g : O → O}, Calibrates h g → ∀ α, IsSuccLimit α → Lv (D β) h α = Sec (1+β) h α

theorem fixLaw_zero : FixLaw 0 := by
  intro h g c z
  rw [add_zero, ← TransfiniteVeblenCodeFinite.diag_zero_eq_D_zero c.normal c.positive]
  constructor
  · intro hz
    refine ⟨(good_depth 0).down c z ?_, fun q hq => ?_⟩
    · rwa [← TransfiniteVeblenCodeFinite.diag_zero_eq_D_zero c.normal c.positive]
    · rwa [Order.lt_one_iff.1 hq]
  · intro hz; exact hz.2 0 zero_lt_one

theorem fixLaw_succ {δ : O} (H : LvLaw δ) : FixLaw (δ+1) := by
  intro h g c z
  have G := good_depth δ
  rw [show 1 + (δ+1) = (1+δ) + 1 from (add_assoc 1 δ 1).symm, D_succ]
  constructor
  · intro hz
    have hf : h z = z := (good_depth (δ+1)).down c z (by rwa [D_succ])
    have ez := c.epsilon z hf
    have zl : IsSuccLimit z := Proofs.N61.epsilon_is_limit ez
    have z0 : 0 < z := Proofs.N61.epsilon_pos ez
    have J := (Sx_fixed_iff G c z).1 hz
    have mem : z ∈ Set.range (Lv (D δ) h z) := (range_Lv_limit G c zl).2 J.2
    rw [H c z zl] at mem
    have dz : Diag (1+δ) h z = z := (diag_eq_self_iff _ c.normal c.positive z0).2 mem
    have low := sec_fix (1+δ) c.normal c.positive z0 mem
    rw [sec_zero_coef] at low
    refine ⟨hf, fun q hq => ?_⟩
    rcases (Order.lt_add_one_iff.1 hq).lt_or_eq with lt | rfl
    · exact low.2 q lt
    · exact dz
  · intro hz
    have ez := c.epsilon z hz.1
    have zl : IsSuccLimit z := Proofs.N61.epsilon_is_limit ez
    have z0 : 0 < z := Proofs.N61.epsilon_pos ez
    have mem : z ∈ Set.range (Sec (1+δ) h z) :=
      (diag_eq_self_iff _ c.normal c.positive z0).1 (hz.2 (1+δ) (lt_add_one _))
    rw [← H c z zl] at mem
    exact (Sx_fixed_iff G c z).2 ⟨z0, (range_Lv_limit G c zl).1 mem⟩

/-- At a non-limit depth with the fixed-point law, the hierarchy keeps the `FixAll` of the
section hierarchy at every stage and equals it at limits. -/
theorem lvLaw_of_fixLaw {β : O} (F : FixLaw β) : LvLaw β := by
  intro h g c
  have G := good_depth β
  set P := 1 + β with hP
  have P1 : 1 ≤ P := le_self_add
  have cal (b : O) := (calibrationG G c b).1
  have R : ∀ b, (IsSuccLimit b → Lv (D β) h b = Sec P h b) ∧
      ∀ z, FixAll P (Lv (D β) h b) z ↔ FixAll P (Sec P h b) z := by
    intro b
    induction b using Ordinal.limitRecOn with
    | zero =>
      refine ⟨fun hl => (hl.ne_bot rfl).elim, fun z => ?_⟩
      rw [Lv_zero, sec_zero_coef]
    | add_one b ih =>
      refine ⟨fun hl => (not_limit_succ b hl).elim, fun z => ?_⟩
      have cb := cal b
      have hD := ((good_depth β).cal cb)
      -- `deriv (D β g') = Sec P g' 1`
      have ed : deriv (D β (Lv (D β) h b)) = Sec P (Lv (D β) h b) 1 := by
        apply eq_of_range (isNormal_deriv _) (sec_normal P cb.normal cb.positive 1)
        intro w
        rw [mem_range_deriv hD.normal, F cb w, fixAll_iff_range cb.normal cb.positive]
      -- the two `P`-closures over `Lv b` and over `Sec P h b` coincide
      have es : Sec P (Lv (D β) h b) 1 = Sec P (Sec P h b) 1 := by
        apply eq_of_range (sec_normal P cb.normal cb.positive 1)
          (sec_normal P (sec_normal P c.normal c.positive b) (sec_pos P c.normal c.positive b) 1)
        intro w
        rw [← fixAll_iff_range cb.normal cb.positive,
          ← fixAll_iff_range (sec_normal P c.normal c.positive b) (sec_pos P c.normal c.positive b)]
        exact ih.2 w
      rw [Lv_succ, fixAll_deriv P1 hD.normal hD.positive, ed, es,
        sec_succ_eq P c.normal c.positive b]
    | limit l hl ih =>
      have eq : Lv (D β) h l = Sec P h l := by
        apply eq_of_range (cal l).normal (sec_normal P c.normal c.positive l)
        intro z
        rw [range_Lv_limit G c hl, mem_range_sec P c.normal c.positive hl.ne_bot]
        constructor
        · intro hz j hj
          have s := hz (j+1) (hl.add_one_lt hj)
          rw [Lv_succ, F (cal j) z] at s
          exact (ih j hj).2 z |>.1 s
        · intro hz j hj
          exact ((ih j hj).2 z |>.2 (hz j hj)).1
      exact ⟨fun _ => eq, fun z => by rw [eq]⟩
  exact fun α hα => (R α).1 hα

theorem lvLaw_limit {β : O} (lb : IsSuccLimit β) : LvLaw β := by
  intro h g c α _
  rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit lb)]
  exact Lv_D_limit c lb α

/-- **The hierarchy law at every depth.** -/
theorem lvLaw : ∀ β, LvLaw β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | lb
  · exact lvLaw_of_fixLaw fixLaw_zero
  · rw [Order.succ_eq_add_one]
    exact lvLaw_of_fixLaw (fixLaw_succ (ih δ (Order.lt_succ δ)))
  · exact lvLaw_limit lb

/-- **`Lv (D β) h α = Sec (1+β) h α` at every limit `α`.** -/
theorem Lv_D_eq_sec (β : O) (c : Calibrates h g) {α : O} (hα : IsSuccLimit α) :
    Lv (D β) h α = Sec (1+β) h α :=
  lvLaw β c α hα

theorem fixLaw_of_not_limit {β : O} (nl : ¬ IsSuccLimit β) : FixLaw β := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | lb
  · exact fixLaw_zero
  · rw [Order.succ_eq_add_one]; exact fixLaw_succ (lvLaw δ)
  · exact (nl lb).elim

/-- **The fixed points of a non-limit depth.** -/
theorem fix_D_iff {β : O} (nl : ¬ IsSuccLimit β) (c : Calibrates h g) (z : O) :
    D β h z = z ↔ FixAll (1+β) h z :=
  fixLaw_of_not_limit nl c z

/-- **The fixed points of a limit depth.** -/
theorem fix_D_limit_iff {l : O} (lb : IsSuccLimit l) (c : Calibrates h g) (z : O) :
    D l h z = z ↔ Sec l h 1 z = z := by
  rw [D_limit_eq_sec c lb]

/-- At a finite depth the conjecture of A-R1026 holds. -/
theorem fix_D_nat (n : ℕ) (c : Calibrates h g) (z : O) :
    D n h z = z ↔ FixAll ((n : O) + 1) h z := by
  have nl : ¬ IsSuccLimit (n : O) := fun hl =>
    (not_le.2 (natCast_lt_omega0 n)) (omega0_le_of_isSuccLimit hl)
  rw [fix_D_iff nl c, show (1 : O) + n = n + 1 by exact_mod_cast Nat.add_comm 1 n]

/-- Every depth lies below the first section at position `1+β` (sharpening
`TransfiniteVeblenCodeBridge.D_le_sec`, position `β+1`, at every infinite depth). -/
theorem D_le_sec_one_add (β : O) (c : Calibrates h g) (x : O) : D β h x ≤ Sec (1+β) h 1 x := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | lb
  · rw [add_zero]
    have := TransfiniteVeblenCodeBridge.D_le_sec 0 c x
    rwa [zero_add] at this
  · rw [Order.succ_eq_add_one]
    have nl : ¬ IsSuccLimit (δ+1) := not_limit_succ δ
    apply TransfiniteVeblenCodeBridge.le_of_range_fixed ((good_depth (δ+1)).cal c).normal
      (sec_normal _ c.normal c.positive 1)
    intro y
    exact (fix_D_iff nl c _).2 ((fixAll_iff_range c.normal c.positive).2 ⟨y, rfl⟩)
  · rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit lb), D_limit_eq_sec c lb]

/-! ### The conjecture fails at every infinite depth -/

theorem diag_strict (p : O) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) :
    StrictMono (Diag p f) := (diag_normal p hn hp).strictMono

/-- At an infinite non-limit depth, the first point of `FixAll β` is fixed by `D β` and not
closed under the diagonal at `β`. -/
theorem conj_fails_succ {β : O} (nl : ¬ IsSuccLimit β) (hβ : ω ≤ β) (c : Calibrates h g) :
    D β h (Sec β h 1 0) = Sec β h 1 0 ∧ ¬ FixAll (β+1) h (Sec β h 1 0) := by
  set z := Sec β h 1 0
  have fz : FixAll β h z := (fixAll_iff_range c.normal c.positive).2 ⟨0, rfl⟩
  refine ⟨(fix_D_iff nl c z).2 (by rwa [one_add_of_omega0_le hβ]), fun hz => ?_⟩
  have one : (1 : O) < z :=
    one_lt_omega0.trans_le (omega_le_of_fix c.normal c.positive fz.1)
  have := diag_strict β c.normal c.positive one
  rw [hz.2 β (lt_add_one β)] at this
  exact (lt_irrefl _) this

/-- At a limit depth, the first fixed point of `Sec l h 1` is fixed by `D l` and not closed
under the diagonal at `l`. -/
theorem conj_fails_limit {l : O} (lb : IsSuccLimit l) (c : Calibrates h g) :
    D l h (deriv (Sec l h 1) 0) = deriv (Sec l h 1) 0 ∧
      ¬ FixAll (l+1) h (deriv (Sec l h 1) 0) := by
  have sn := sec_normal l c.normal c.positive 1
  set z := deriv (Sec l h 1) 0
  have fz : Sec l h 1 z = z := deriv_fp sn 0
  refine ⟨(fix_D_limit_iff lb c z).2 fz, fun hz => ?_⟩
  -- `Sec l h 2 0` is a fixed point of `Sec l h 1`, so it lies above `z`
  have w2 : Sec l h 1 (Sec l h 2 0) = Sec l h 2 0 :=
    (sec_fix l c.normal c.positive one_lt_two ⟨0, rfl⟩).1
  have zw : z ≤ Sec l h 2 0 := by
    obtain ⟨y, hy⟩ := (mem_range_deriv sn).2 w2
    rw [← hy]; exact (isNormal_deriv _).monotone zero_le
  have big : ω ≤ z := by
    have hz1 : h z = z := hz.1
    exact omega_le_of_fix c.normal c.positive hz1
  have two : (2 : O) < z := (Ordinal.lt_omega0.2 ⟨2, rfl⟩).trans_le big
  have := diag_strict l c.normal c.positive two
  change Sec l h 2 0 < Diag l h z at this
  rw [hz.2 l (lt_add_one l)] at this
  exact (lt_irrefl _) (zw.trans_lt this)

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.sec_deriv
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.D_limit_eq_sec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.Lv_D_eq_sec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.fix_D_iff
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.fix_D_limit_iff
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.fix_D_nat
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.D_le_sec_one_add
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.conj_fails_succ
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.conj_fails_limit
