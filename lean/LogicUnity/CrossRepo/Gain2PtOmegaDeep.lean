import LogicUnity.CrossRepo.Gain2PtRankWitness

/-! **Transfinite per-point head counts: the stem calculus** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

A *head map* `M : Map` sends a base stem `Y` and a count `V` to the stem of a copy head
over them. `pdeep τ B` iterates a head map transfinitely, **per point**: the successor
step is the supremum of the finite chains of `B`-heads, each inner head read at its own
point (`pit`), and limits are suprema. So `pdeep 1 B` is the per-point copy-leaf reading
of a head with map `B` (`ptStem` when `B` is a plain head `pStem A`), and `pdeep τ B` is
`τ` trailing per-point chains.

General laws (for a regular head map `B`, `RMap`):

* `pdeep_rmap`: `pdeep τ B` is again a regular head map;
* `pdeep_mono`: monotone in `τ` at every point; `pdeep_push`: continuous along
  suprema of `τ`;
* `pdeep_le`: monotone in the map (`MLe`) and in `τ`;
* **`pdeep_add`**: `pdeep (a + c) B ≤ pdeep c (pdeep a B)` (trailing counts compose);
* `hd A E`: a plain head `pStem A` together with an extra reading `E` (`WMap`); it is
  regular (`hd_rmap`);
* `pv c B`: `pdeep` with the count `c s` read at the point (`pv_wmap`, `pv_le`). -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaDeep

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (pStem pStem_raises)
open LogicUnity.CrossRepo.DeepRequestsBound (Good TGood TLe LeFrom TRefl deepStem_le
  pStem_good pStem_trefl)
open LogicUnity.CrossRepo.DeepRequestsLimit (Reg TReg reg_iSup pStem_reg sub_mono)
open LogicUnity.CrossRepo.Gain2PtRankValue (mx mx_raises mx_good mx_le max_sub)

private abbrev O := Ordinal.{0}

/-- A head map: base stem and count to stem. -/
abbrev Map := Transformer → (O → O) → Transformer

/-- A regular stem. -/
def RS (Y : Transformer) : Prop := Raises Y ∧ TGood Y ∧ TRefl Y ∧ TReg Y

/-- Comparison of head maps from the threshold `σ`. -/
def MLe (σ : O) (M M' : Map) : Prop :=
  ∀ Y Y' V V', RS Y → RS Y' → Monotone V → Monotone V' → TLe σ Y Y' → (∀ x, V x ≤ V' x) →
    TLe σ (M Y V) (M' Y' V')

/-- A regular head map: regular stems to regular stems, monotone, and one head over `Y`
is above `Y`. -/
structure RMap (M : Map) : Prop where
  rs : ∀ Y V, RS Y → Monotone V → RS (M Y V)
  le : ∀ σ, MLe σ M M
  dom : ∀ Y, RS Y → ∀ g, Exp g → ∀ s, Y g s < M Y (fun _ => 0) g s

/-- A weakly regular extra reading (it may be `0`). -/
structure WMap (E : Map) : Prop where
  mono : ∀ Y V, RS Y → Monotone V → ∀ g, Good g → Monotone (E Y V g)
  exc : ∀ Y V, RS Y → Monotone V → ∀ g, Reg g → Monotone (fun y => E Y V g y - y)
  le : ∀ σ, MLe σ E E

/-! ### Suprema of stems -/

theorem rs_iSup {ι : Type _} [Small.{0} ι] [Nonempty ι] (F : ι → Transformer)
    (hF : ∀ j, RS (F j)) : RS (fun g s => ⨆ j, F j g s) := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  refine ⟨fun g hg s => ((hF j0).1 g hg s).trans_le (Ordinal.le_iSup (fun j => F j g s) j0),
    fun g hg => ⟨fun x => (hg.1 x).trans (((hF j0).1 g hg.1 x).trans_le
      (Ordinal.le_iSup (fun j => F j g x) j0)), fun x y hxy => Ordinal.iSup_le fun j =>
        (((hF j).2.1 g hg).2 hxy).trans (Ordinal.le_iSup (fun j => F j g y) j)⟩,
    fun σ g h hg hh gh x hx => Ordinal.iSup_le fun j =>
      ((hF j).2.2.1 σ g h hg hh gh x hx).trans (Ordinal.le_iSup (fun j => F j h x) j),
    fun g hg => reg_iSup (fun j => F j g) fun j => (hF j).2.2.2 g hg⟩

theorem tle_iSup {ι : Type _} [Small.{0} ι] {σ : O} (F G : ι → Transformer)
    (h : ∀ j, TLe σ (F j) (G j)) : TLe σ (fun g s => ⨆ j, F j g s) (fun g s => ⨆ j, G j g s) :=
  fun g h' hg hh gh x hx => Ordinal.iSup_le fun j =>
    (h j g h' hg hh gh x hx).trans (Ordinal.le_iSup (fun j => G j h' x) j)

/-! ### Plain heads with an extra reading -/

/-- A plain head with increment `A`, together with the extra reading `E`. -/
noncomputable def hd (A : O → O) (E : Map) : Map := fun Y V => mx (pStem A Y V) (E Y V)

theorem reg_max_w {a b : Op} (ha : Reg a) (hb1 : Monotone b) (hb2 : Monotone (fun y => b y - y)) :
    Reg (fun y => max (a y) (b y)) := by
  refine ⟨⟨fun y => (ha.1.1 y).trans_le (le_max_left _ _),
    fun x y hxy => max_le_max (ha.1.2 hxy) (hb1 hxy)⟩,
    fun y => (ha.2.1 y).trans (le_max_left _ _), fun x y hxy => ?_⟩
  dsimp only
  rw [max_sub, max_sub]
  exact max_le_max (ha.2.2 hxy) (hb2 hxy)

theorem hd_le {σ : O} {A A' : O → O} {E E' : Map} (AA : ∀ x, A x ≤ A' x) (hE : MLe σ E E') :
    MLe σ (hd A E) (hd A' E') := fun Y Y' V V' hY hY' hV hV' le VV =>
  mx_le (fun g h hg hh gh x hx => deepStem_le (AA x) hY.2.1 hY.1 hY'.1 le (VV x) g h hg hh gh x hx)
    (hE Y Y' V V' hY hY' hV hV' le VV)

theorem hd_rmap {A : O → O} {E : Map} (hA : Monotone A) (hE : WMap E) : RMap (hd A E) where
  rs Y V hY hV := by
    have p1 := pStem_good hY.2.1 hY.1 hY.2.2.1 hA hV
    refine ⟨mx_raises (pStem_raises A hY.1 V) _, mx_good p1 (fun g hg => hE.mono Y V hY hV g hg),
      fun σ => mx_le (pStem_trefl A V hY.2.1 hY.1 hY.2.2.1 σ)
        (hE.le σ Y Y V V hY hY hV hV (hY.2.2.1 σ) (fun _ => le_rfl)),
      fun g hg => reg_max_w (pStem_reg hY.2.2.2 hY.2.1 hY.1 hY.2.2.1 hA hV g hg)
        (hE.mono Y V hY hV g hg.1) (hE.exc Y V hY hV g hg)⟩
  le σ := hd_le (fun _ => le_rfl) (hE.le σ)
  dom Y hY g hg s := (self_lt (A s) hY.1 hg s).trans_le (le_max_left _ _)

theorem hd_ge_left {σ : O} {A : O → O} {E : Map} {Y Y' : Transformer} {V V' : O → O}
    (hY : RS Y) (hY' : RS Y') (le : TLe σ Y Y') (VV : ∀ x, V x ≤ V' x) :
    TLe σ (pStem A Y V) (hd A E Y' V') := fun g h hg hh gh x hx =>
  (deepStem_le le_rfl hY.2.1 hY.1 hY'.1 le (VV x) g h hg hh gh x hx).trans (le_max_left _ _)

theorem hd_ge_right {σ : O} {A : O → O} {E E' : Map} {Y Y' : Transformer} {V V' : O → O}
    (le : TLe σ (E Y V) (E' Y' V')) : TLe σ (E Y V) (hd A E' Y' V') := fun g h hg hh gh x hx =>
  (le g h hg hh gh x hx).trans (le_max_right _ _)

/-- The zero reading. -/
theorem wmap_zero : WMap (fun _ _ _ _ => 0) where
  mono _ _ _ _ _ _ _ _ _ := le_rfl
  exc _ _ _ _ _ _ _ _ _ := by simp
  le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := le_rfl

theorem mle_zero {σ : O} (E : Map) : MLe σ (fun _ _ _ _ => 0) E :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => zero_le

/-! ### Transfinite per-point iteration -/

/-- `τ` trailing per-point chains of `B`-heads. -/
noncomputable def pdeep (τ : O) (B : Map) : Map :=
  Ordinal.limitRecOn τ B
    (fun _ Φ S V g s => ⨆ n : ℕ, ((fun X => Φ X (fun _ => 0))^[n] (Φ S V)) g s)
    (fun l _ ih S V g s => ⨆ μ : Set.Iio l, ih μ.1 μ.2 S V g s)

/-- The finite per-point chains at the successor step. -/
noncomputable def pit (τ : O) (B : Map) (S : Transformer) (V : O → O) (n : ℕ) : Transformer :=
  (fun X => pdeep τ B X (fun _ => 0))^[n] (pdeep τ B S V)

theorem pdeep_zero (B : Map) : pdeep 0 B = B := by unfold pdeep; rw [limitRecOn_zero]

theorem pdeep_succ (τ : O) (B : Map) (S : Transformer) (V : O → O) (g : Op) (s : O) :
    pdeep (τ+1) B S V g s = ⨆ n : ℕ, pit τ B S V n g s := by
  unfold pit pdeep; rw [limitRecOn_add_one]

theorem pdeep_limit {l : O} (hl : IsSuccLimit l) (B : Map) (S : Transformer) (V : O → O) (g : Op)
    (s : O) : pdeep l B S V g s = ⨆ μ : Set.Iio l, pdeep μ.1 B S V g s := by
  unfold pdeep; rw [limitRecOn_limit _ _ _ _ hl]

theorem pit_zero (τ : O) (B : Map) (S : Transformer) (V : O → O) : pit τ B S V 0 = pdeep τ B S V :=
  rfl

theorem pit_succ (τ : O) (B : Map) (S : Transformer) (V : O → O) (n : ℕ) :
    pit τ B S V (n+1) = pdeep τ B (pit τ B S V n) (fun _ => 0) := Function.iterate_succ_apply' ..

theorem pdeep_succ_fun (τ : O) (B : Map) (S : Transformer) (V : O → O) :
    pdeep (τ+1) B S V = fun g s => ⨆ n : ℕ, pit τ B S V n g s :=
  funext fun g => funext fun s => pdeep_succ τ B S V g s

theorem pdeep_limit_fun {l : O} (hl : IsSuccLimit l) (B : Map) (S : Transformer) (V : O → O) :
    pdeep l B S V = fun g s => ⨆ μ : Set.Iio l, pdeep μ.1 B S V g s :=
  funext fun g => funext fun s => pdeep_limit hl B S V g s

section
variable {P : Map} (hP : RMap P)
include hP

theorem iter_rs {Y : Transformer} {V : O → O} (hY : RS Y) (hV : Monotone V) :
    ∀ n, RS ((fun X => P X (fun _ => 0))^[n] (P Y V))
  | 0 => hP.rs Y V hY hV
  | n+1 => by
    rw [Function.iterate_succ_apply']
    exact hP.rs _ _ (iter_rs hY hV n) monotone_const

theorem iter_le {σ : O} {Y Y' : Transformer} {V V' : O → O} (hY : RS Y) (hY' : RS Y')
    (hV : Monotone V) (hV' : Monotone V') (le : TLe σ Y Y') (VV : ∀ x, V x ≤ V' x) :
    ∀ n, TLe σ ((fun X => P X (fun _ => 0))^[n] (P Y V)) ((fun X => P X (fun _ => 0))^[n] (P Y' V'))
  | 0 => hP.le σ Y Y' V V' hY hY' hV hV' le VV
  | n+1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hP.le σ _ _ _ _ (iter_rs hP hY hV n) (iter_rs hP hY' hV' n) monotone_const
      monotone_const (iter_le hY hY' hV hV' le VV n) (fun _ => le_rfl)

end

/-- **`pdeep τ B` is a regular head map.** -/
theorem pdeep_rmap {B : Map} (hB : RMap B) : ∀ τ, RMap (pdeep τ B) := by
  intro τ
  induction τ using Ordinal.limitRecOn with
  | zero => rw [pdeep_zero]; exact hB
  | add_one τ ih =>
    refine ⟨fun Y V hY hV => ?_, fun σ Y Y' V V' hY hY' hV hV' le VV => ?_, fun Y hY g hg s => ?_⟩
    · rw [pdeep_succ_fun]; exact rs_iSup _ (iter_rs ih hY hV)
    · rw [pdeep_succ_fun, pdeep_succ_fun]
      exact tle_iSup _ _ (iter_le ih hY hY' hV hV' le VV)
    · rw [pdeep_succ]
      exact (ih.dom Y hY g hg s).trans_le (Ordinal.le_iSup (fun n => pit τ B Y _ n g s) 0)
  | limit l hl ih =>
    have : Nonempty (Set.Iio l) := ⟨⟨0, pos_iff_ne_zero.2 hl.ne_bot⟩⟩
    refine ⟨fun Y V hY hV => ?_, fun σ Y Y' V V' hY hY' hV hV' le VV => ?_, fun Y hY g hg s => ?_⟩
    · rw [pdeep_limit_fun hl]; exact rs_iSup _ fun μ => (ih μ.1 μ.2).rs Y V hY hV
    · rw [pdeep_limit_fun hl, pdeep_limit_fun hl]
      exact tle_iSup _ _ fun μ => (ih μ.1 μ.2).le σ Y Y' V V' hY hY' hV hV' le VV
    · rw [pdeep_limit hl]
      exact ((ih 0 (pos_iff_ne_zero.2 hl.ne_bot)).dom Y hY g hg s).trans_le
        (Ordinal.le_iSup (fun μ : Set.Iio l => pdeep μ.1 B Y _ g s) ⟨0, pos_iff_ne_zero.2 hl.ne_bot⟩)

section
variable {B : Map} (hB : RMap B) {Y : Transformer} {V : O → O} (hY : RS Y) (hV : Monotone V)
  {g : Op} (hg : Exp g) (s : O)
include hB hY hV hg

theorem pdeep_lt_succ (τ : O) : pdeep τ B Y V g s < pdeep (τ+1) B Y V g s := by
  rw [pdeep_succ]
  have h := (pdeep_rmap hB τ).dom (pit τ B Y V 0) ((pdeep_rmap hB τ).rs Y V hY hV) g hg s
  rw [← pit_succ] at h
  exact h.trans_le (Ordinal.le_iSup (fun n => pit τ B Y V n g s) 1)

/-- **Monotone in the trailing count at every point.** -/
theorem pdeep_mono : ∀ (τ' : O) {τ : O}, τ ≤ τ' → pdeep τ B Y V g s ≤ pdeep τ' B Y V g s := by
  intro τ'
  induction τ' using WellFoundedLT.induction with
  | ind b ih =>
    intro a ab
    rcases ab.lt_or_eq with lt | rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with rfl | ⟨i, rfl⟩ | lb
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at lt ⊢
        exact (ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt)).trans
          (pdeep_lt_succ hB hY hV hg s i).le
      · rw [pdeep_limit lb]
        exact Ordinal.le_iSup (fun μ : Set.Iio b => pdeep μ.1 B Y V g s) ⟨a, lt⟩
    · exact le_rfl

/-- **Continuity in the trailing count.** -/
theorem pdeep_push {τ : O} {y : ℕ → O} (h : τ ≤ ⨆ m, y m) :
    pdeep τ B Y V g s ≤ ⨆ m, pdeep (y m) B Y V g s := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit τ with rfl | ⟨b, rfl⟩ | la
  · exact (pdeep_mono hB hY hV hg s (y 0) zero_le).trans
      (Ordinal.le_iSup (fun m => pdeep (y m) B Y V g s) 0)
  · obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 ((Order.lt_succ b).trans_le h)
    exact (pdeep_mono hB hY hV hg s (y m) (Order.succ_le_of_lt hm)).trans
      (Ordinal.le_iSup (fun m => pdeep (y m) B Y V g s) m)
  · rw [pdeep_limit la]
    apply Ordinal.iSup_le
    intro μ
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 (μ.2.trans_le h)
    exact (pdeep_mono hB hY hV hg s (y m) hm.le).trans
      (Ordinal.le_iSup (fun m => pdeep (y m) B Y V g s) m)

end

/-- Monotone in the map, at a fixed trailing count. -/
theorem pdeep_le_same {σ : O} {B B' : Map} (hB : RMap B) (hB' : RMap B') (le : MLe σ B B') :
    ∀ τ, MLe σ (pdeep τ B) (pdeep τ B') := by
  intro τ
  induction τ using Ordinal.limitRecOn with
  | zero => rw [pdeep_zero, pdeep_zero]; exact le
  | add_one τ ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV
    have it : ∀ n, TLe σ (pit τ B Y V n) (pit τ B' Y' V' n) := by
      intro n
      induction n with
      | zero => exact ih Y Y' V V' hY hY' hV hV' leY VV
      | succ n ihn =>
        rw [pit_succ, pit_succ]
        exact ih _ _ _ _ (iter_rs (pdeep_rmap hB τ) hY hV n) (iter_rs (pdeep_rmap hB' τ) hY' hV' n)
          monotone_const monotone_const ihn (fun _ => le_rfl)
    rw [pdeep_succ_fun, pdeep_succ_fun]
    exact tle_iSup _ _ it
  | limit l hl ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV
    rw [pdeep_limit_fun hl, pdeep_limit_fun hl]
    exact tle_iSup _ _ fun μ => ih μ.1 μ.2 Y Y' V V' hY hY' hV hV' leY VV

/-- **Monotone in the map and in the trailing count.** -/
theorem pdeep_le {σ : O} {B B' : Map} (hB : RMap B) (hB' : RMap B') (le : MLe σ B B')
    {τ τ' : O} (h : τ ≤ τ') : MLe σ (pdeep τ B) (pdeep τ' B') :=
  fun Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx =>
    (pdeep_le_same hB hB' le τ Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx).trans
      (pdeep_mono hB' hY' hV' hg' x τ' h)

/-- **Trailing counts compose**: `a + c` trailing chains are at most `c` trailing chains of
`a`-chains. -/
theorem pdeep_add {B : Map} (hB : RMap B) (a : O) (σ : O) :
    ∀ c, MLe σ (pdeep (a + c) B) (pdeep c (pdeep a B)) := by
  have hA := pdeep_rmap hB a
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => rw [add_zero, pdeep_zero]; exact hA.le σ
  | add_one c ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV
    have it : ∀ n, TLe σ (pit (a+c) B Y V n) (pit c (pdeep a B) Y' V' n) := by
      intro n
      induction n with
      | zero => exact ih Y Y' V V' hY hY' hV hV' leY VV
      | succ n ihn =>
        rw [pit_succ, pit_succ]
        exact ih _ _ _ _ (iter_rs (pdeep_rmap hB (a+c)) hY hV n)
          (iter_rs (pdeep_rmap hA c) hY' hV' n) monotone_const monotone_const ihn (fun _ => le_rfl)
    rw [← add_assoc, pdeep_succ_fun, pdeep_succ_fun]
    exact tle_iSup _ _ it
  | limit l hl ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx
    have hal : IsSuccLimit (a + l) := (isNormal_add_right a).map_isSuccLimit hl
    rw [pdeep_limit hal]
    apply Ordinal.iSup_le
    rintro ⟨μ, hμ⟩
    dsimp only
    rcases lt_or_ge μ a with hμa | hμa
    · -- below `a`: one `a`-chain already dominates
      calc pdeep μ B Y V g x ≤ pdeep a B Y V g x := pdeep_mono hB hY hV hg.1 x a hμa.le
        _ = pdeep 0 (pdeep a B) Y V g x := by rw [pdeep_zero]
        _ ≤ pdeep 0 (pdeep a B) Y' V' g' x :=
            (pdeep_rmap hA 0).le σ Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx
        _ ≤ pdeep l (pdeep a B) Y' V' g' x := pdeep_mono hA hY' hV' hg' x l zero_le
    · have e : a + (μ - a) = μ := Ordinal.add_sub_cancel_of_le hμa
      have hlt : μ - a < l := by
        rw [← e] at hμ; exact (add_lt_add_iff_left a).1 hμ
      have h1 := ih (μ - a) hlt Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx
      rw [e] at h1
      exact h1.trans (pdeep_mono hA hY' hV' hg' x l hlt.le)

/-! ### Trailing counts read at the point -/

/-- `pdeep` with the trailing count `c s` read at the point `s`. -/
noncomputable def pv (c : O → O) (B : Map) : Map := fun S V g s => pdeep (c s) B S V g s

theorem pv_le {σ : O} {c c' : O → O} {B B' : Map} (hB : RMap B) (hB' : RMap B')
    (cc : ∀ x, c x ≤ c' x) (le : MLe σ B B') : MLe σ (pv c B) (pv c' B') :=
  fun Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx =>
    pdeep_le hB hB' le (cc x) Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx

theorem pv_wmap {c : O → O} {B : Map} (hB : RMap B) (hc : Monotone c) : WMap (pv c B) where
  mono Y V hY hV g hg x y hxy :=
    ((((pdeep_rmap hB (c x)).rs Y V hY hV).2.1 g hg).2 hxy).trans
      (pdeep_mono hB hY hV hg.1 y (c y) (hc hxy))
  exc Y V hY hV g hg x y hxy :=
    ((((pdeep_rmap hB (c x)).rs Y V hY hV).2.2.2 g hg).2.2 hxy).trans
      (sub_mono (pdeep_mono hB hY hV hg.1.1 y (c y) (hc hxy)) y)
  le σ := pv_le hB hB (fun _ => le_rfl) (hB.le σ)

end LogicUnity.CrossRepo.Gain2PtOmegaDeep

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.pdeep_rmap
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.pdeep_push
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.pdeep_le
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.pdeep_add
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.hd_rmap
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaDeep.pv_wmap
