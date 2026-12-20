import LogicUnity.CrossRepo.ImageCoreHighLoss
import LogicUnity.CrossRepo.ImageCorePositiveLimit

/-!
# Two-step `posNext` escape band, unparameterized proper-limit signed core, and `(D, S, C)` laws

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
after `A-R1689` (`ImageCorePositiveLimit`), `A-R1692` (`ImageCoreUnaryCriterion`),
`A-R1693` (`ImageCoreBoundedEscape`), and `A-R1694` (`ImageCoreHighLoss`).

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Two-step `posNext` escape band (`closedHead_of_posNext_two_lt`, `escapeAt_posNext_two_eq`):**
   - For every `p < D`, if `posNext (posNext p) < D`, then `ClosedHead D p` and `¬ EscapeAt D p`.
   - Contrapositively, any escaping head `p < D` satisfies `posNext (posNext p) = D` (so `D` is
     reached in at most two `posNext` steps from `p`) and lies at or above every `positive reg m`
     with `positive reg (m + 2) < D`.
   - Every reply entry `z ∈ ys` to any suitable request starting at `p < D` is uniformly bounded
     below `posNext p` (`escapeAt_reply_uniform_bound`, `reply_mem_lt_posNext`).
   - Sharpens `A-R1694`'s `signed_gap` to `signed_gap_sharp`.

2. **Unparameterized proper-limit signed-core criterion (`proper_limit_eq_signed_iff`):**
   - When `∀ n, positive reg n < D` (proper limit of positive stages), `D = C` holds **iff**
     `CofinalSignedCopy reg D`: every finite `G ⊆ Ici D` has a signed copy in `(b, D)` for every
     `b < D` — removing both the low parameter set `F` and `TerminalType F` from `A-R1692`'s
     `least_eq_signed`, and removing `S = D` from `A-R1689`'s `signed_limit`.
   - Equivalently, at a proper limit, `D < C` iff some `G ⊆ Ici D` has `NoSignedCopyIn reg b D G`
     for some `b < D`, which immediately yields singleton-parameter `HighLoss D {b} G`.
   - Generalizes `A-R1689`'s `signed_limit` to `proper_limit_covers_stageOne_of_limitOfTops`
     (`LimitOfTopsI reg D → Covers D S`), and proves `proper_limit_split_copy_below_stageOne`
     (when `D ≤ S`, every `L ∪ R` with `L < D` and `R ≥ S` copies signedly below `S` fixing `L`).

3. **Exact `(D, S, C)` comparison laws:**
   - `stageOneI_le_leastPosCoreI_iff : S ≤ D ↔ Covers (botI reg) D`.
   - `not_highLoss_empty_of_stageOneI_le`: `S ≤ D → ¬ HighLoss D ∅ G`.
   - `stageOneI_lt_leastPosCoreI_consequences`: `S < D → S < C ∧ P < D ∧ positive reg 1 < positive reg 2`.
   - `leastPosCoreI_lt_stageOneI_witness`: `D < S → D < C ∧ ∃ H, (∃ f, PosCopy (botI reg) H f ∧ ∀ x ∈ H, f x < D) ∧ ∀ f, PosCopy (botI reg) H f → (∀ x ∈ H, f x < D) → Adds H f`.
-/

namespace LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg

/-! ### 1. Two-step `posNext` escape band -/

section EscapeBand

include reg

theorem posNext_countable_of_lt_D (hp : p < D) : (Set.Iio (posNext p)).Countable :=
  (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans_le (posNext_le_leastPosCoreI reg hp.le))

theorem lt_posNext_of_lt_D (hp : p < D) : p < posNext p := by
  have cp : (Set.Iio p).Countable := (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hp)
  exact (posNext_spec reg cp).1.lt_of_ne
    (fun heq => hp.not_ge (leastPosCoreI_le reg ((posNext_eq_iff reg cp).mp heq.symm)))

/-- If `p < D` and `posNext (posNext p) < D`, then every recurring terminal row starting at `p`
holds at `D` itself (`ClosedHead D p`). -/
theorem closedHead_of_posNext_two_lt (hp : p < D) (h2 : posNext (posNext p) < D) :
    ClosedHead D p := by
  intro xs l hhead hr
  by_cases hs : Suitable (xs ++ [D]) l
  · have cp : (Set.Iio p).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hp)
    have ca : (Set.Iio (posNext p)).Countable := posNext_countable_of_lt_D reg hp
    have hplt : p < posNext p := lt_posNext_of_lt_D reg hp
    have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl hplt
    obtain ⟨y, hyD, h2y, hfact⟩ := hr.above h2
    have hsy : Suitable (xs ++ [y]) l := ⟨by simpa using hs.1, hs.2⟩
    have hxs_lt : ∀ x ∈ xs, x < posNext p := hsafe hhead hfact hsy
    have hcov_b : PosCovers (posNext p) (posNext (posNext p)) := (posNext_spec reg ca).2.1
    have hcov_D : PosCovers (posNext p) D := posCovers_mono_right h2.le hcov_b
    have hcov_y : PosCovers (posNext p) y := posCovers_mono_right h2y.le hcov_b
    exact change hcov_D hcov_y hsafe hhead hxs_lt hfact
  · exact hr.nonsuitable hs

/-- If `p < D` and `posNext (posNext p) < D`, then no suitable completion request starting at `p`
can have escaping answers below `D`. -/
theorem not_escapeAt_of_posNext_two_lt (hp : p < D) (h2 : posNext (posNext p) < D) :
    ¬ EscapeAt D p := by
  rw [escape_iff (leastPosCoreI_posCoreI reg) hp]
  exact not_not.mpr (closedHead_of_posNext_two_lt reg hp h2)

/-- Any escaping head `p < D` must reach `D` in at most two `posNext` steps:
`posNext (posNext p) = D`. -/
theorem escapeAt_posNext_two_eq (hp : p < D) (hesc : EscapeAt D p) :
    posNext (posNext p) = D := by
  have hle : posNext (posNext p) ≤ D :=
    posNext_le_leastPosCoreI reg (posNext_le_leastPosCoreI reg hp.le)
  exact hle.eq_or_lt.resolve_right (fun hlt => not_escapeAt_of_posNext_two_lt reg hp hlt hesc)

/-- Every head below `positive reg m` is closed (and non-escaping) whenever `positive reg (m + 2) < D`. -/
theorem closedHead_of_lt_positive_add_two (hm : positive reg (m + 2) < D) (hp : p < positive reg m) :
    ClosedHead D p := by
  have hpD : p < D := hp.trans ((positive_mono reg (by omega : m ≤ m + 2)).trans_lt hm)
  have h1 : posNext p ≤ positive reg (m + 1) := by
    rw [positive_succ]
    exact posNext_mono reg (positive_countable reg m) hp.le
  have h2 : posNext (posNext p) ≤ positive reg (m + 2) := by
    rw [positive_succ]
    exact posNext_mono reg (positive_countable reg (m + 1)) h1
  exact closedHead_of_posNext_two_lt reg hpD (h2.trans_lt hm)

theorem not_escapeAt_of_lt_positive_add_two (hm : positive reg (m + 2) < D)
    (hp : p < positive reg m) : ¬ EscapeAt D p := by
  have hpD : p < D := hp.trans ((positive_mono reg (by omega : m ≤ m + 2)).trans_lt hm)
  rw [escape_iff (leastPosCoreI_posCoreI reg) hpD]
  exact not_not.mpr (closedHead_of_lt_positive_add_two reg hm hp)

/-- Any escaping head `p < D` lies at or above every `positive reg m` with `positive reg (m + 2) < D`. -/
theorem positive_le_of_escapeAt (hesc : EscapeAt D p)
    (hm : positive reg (m + 2) < D) : positive reg m ≤ p := by
  by_contra hlt
  exact not_escapeAt_of_lt_positive_add_two reg hm (not_le.mp hlt) hesc

/-- Every entry `z` of a reply `ys` to any suitable request starting at `p < D` lies strictly
below `posNext p`. -/
theorem reply_mem_lt_posNext (hp : p < D) (hhead : xs.head? = some p)
    (hs : Suitable (xs ++ [d]) l) (hrep : Reply c xs l us ys) (hz : z ∈ ys) :
    z < posNext p := by
  have cp : (Set.Iio p).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hp)
  have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl (lt_posNext_of_lt_D reg hp)
  have hn : xs.length = 2 * l := by simpa using hs.1
  have hexp_head : (expand xs us ys l).head? = some p :=
    expand_head (by have := hs.2; omega) hhead
  have hexp_suit : Suitable (expand xs us ys l ++ [c]) (l + us.length) :=
    ⟨by simp [expand_len hn hrep.1.1], hs.2.trans (Nat.le_add_right ..)⟩
  exact hsafe hexp_head hrep.2 hexp_suit z (List.mem_append_right _ hz)

/-- Uniform reply bound depending ONLY on the head `p < D`: there is a single `r < posNext p`
bounding every entry `z ∈ ys` of every reply to every suitable request starting at `p`. -/
theorem reply_uniform_bound_lt_posNext (hp : p < D) :
    ∃ r < posNext p, p ≤ r ∧
      ∀ {c d : Ω} {xs us ys : List Ω} {l : ℕ},
        xs.head? = some p → Suitable (xs ++ [d]) l → Reply c xs l us ys →
        ∀ z ∈ ys, z ≤ r := by
  have cp : (Set.Iio p).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hp)
  obtain ⟨r, hr_lt, hpr, htb⟩ := uniform_suitable reg cp (lt_posNext_of_lt_D reg hp)
  refine ⟨r, hr_lt, hpr, ?_⟩
  intro c d xs us ys l hhead hs hrep z hz
  have hn : xs.length = 2 * l := by simpa using hs.1
  have hexp_head : (expand xs us ys l).head? = some p :=
    expand_head (by have := hs.2; omega) hhead
  have hexp_suit : Suitable (expand xs us ys l ++ [c]) (l + us.length) :=
    ⟨by simp [expand_len hn hrep.1.1], hs.2.trans (Nat.le_add_right ..)⟩
  obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp hexp_head
  have hhead0 : (expand xs us ys l ++ [c])[0]'(by have := hexp_suit.1; omega) = p := by
    simp [htail]
  have hmem : z ∈ (expand xs us ys l ++ [c]).dropLast := by
    rw [List.dropLast_concat]
    exact List.mem_append_right _ hz
  exact htb hrep.2 hexp_suit (hhead0.symm ▸ le_rfl) (hhead0.symm ▸ le_rfl) z hmem

/-- Sharpened `A-R1694` (`signed_gap`): if `D < C`, either high loss occurs or positive
iteration stabilizes in finitely many steps at `D` with an escaping head `p < D` satisfying
`posNext (posNext p) = D`. -/
theorem signed_gap_sharp (h : D < C) :
    (∃ F G, HighLoss D F G) ∨
      ((∃ n, positive reg n = D) ∧ ∃ p < D, EscapeAt D p ∧ posNext (posNext p) = D) := by
  rcases signed_gap reg h with hloss | ⟨hn, p, hp, hesc⟩
  · exact Or.inl hloss
  · exact Or.inr ⟨hn, p, hp, hesc, escapeAt_posNext_two_eq reg hp hesc⟩

end EscapeBand

/-! ### 2. Unparameterized proper-limit signed-core criterion and singleton `HighLoss` -/

section ProperLimit

/-- Unparameterized cofinal signed copying of high finite sets below `d`: no low parameters `F`
and no `TerminalType F` matching. -/
def CofinalSignedCopy (reg : Reg Ω) (d : Ω) : Prop :=
  ∀ G : Finset Ω, (∀ y ∈ G, d ≤ y) → ∀ b < d,
    ∃ g, Copy (botI reg) G g ∧ ∀ y ∈ G, b < g y ∧ g y < d

/-- Negation of cofinal signed copying at a single bound `b < d` and finite `G ⊆ Ici d`. -/
def NoSignedCopyIn (reg : Reg Ω) (b d : Ω) (G : Finset Ω) : Prop :=
  ∀ g, Copy (botI reg) G g → (∀ y ∈ G, b < g y ∧ g y < d) → False

include reg

theorem coreI_of_proper_limit_and_cofinal (hlim : ∀ n, positive reg n < D)
    (hcof : CofinalSignedCopy reg D) : CoreI D := by
  classical
  rw [coreI_iff_covers]
  intro H
  let L := H.filter (· < D)
  let R := H.filter (D ≤ ·)
  have hLR : L ∪ R = H := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun w => w.elim And.left And.left,
      fun w => (lt_or_ge x D).imp (And.intro w) (And.intro w)⟩
  have hL : ∀ x ∈ L, x < D := fun _ hx => (Finset.mem_filter.mp hx).2
  have hR : ∀ y ∈ R, D ≤ y := fun _ hy => (Finset.mem_filter.mp hy).2
  let M := insert (botI reg) L
  have hMne : M.Nonempty := ⟨botI reg, Finset.mem_insert_self _ _⟩
  have hMlt : M.max' hMne < D :=
    (Finset.mem_insert.mp (M.max'_mem hMne)).elim
      (fun heq => heq ▸ (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
      (hL _)
  obtain ⟨m, hm⟩ := cofinal reg hMlt
  have hL_lt_a : ∀ x ∈ L, x < positive reg m := fun x hx =>
    (Finset.le_max' M x (Finset.mem_insert_of_mem hx)).trans_lt hm
  have hb_lt_D : positive reg (m + 1) < D := hlim (m + 1)
  have hcov : PosCovers (positive reg m) (positive reg (m + 1)) := by
    rw [positive_succ]
    exact (posNext_spec reg (positive_countable reg m)).2.1
  obtain ⟨g, hcopy, hg⟩ := hcof R hR (positive reg (m + 1)) hb_lt_D
  rw [← hLR]
  refine ⟨fun x => if x < D then x else g x,
    (positive_blocks reg m).splice reg hcov hb_lt_D.le hL_lt_a hR hcopy
      (fun y hy => (hg y hy).1.le), ?_⟩
  intro x hx
  dsimp only
  rcases Finset.mem_union.mp hx with hxL | hxR
  · rw [if_pos (hL x hxL)]
    exact hL x hxL
  · rw [if_neg (hR x hxR).not_gt]
    exact (hg x hxR).2

/-- **Unparameterized proper-limit signed-core criterion:**
whenever `D` is a proper limit of the positive stages (`∀ n, positive reg n < D`),
`D = C` holds **iff** every finite `G ⊆ Ici D` has cofinally many signed copies below `D`.
Removes both `F` and `TerminalType F` from `A-R1692` (`least_eq_signed`). -/
theorem proper_limit_eq_signed_iff (hlim : ∀ n, positive reg n < D) :
    D = C ↔ CofinalSignedCopy reg D := by
  constructor
  · intro heq G hG b hbD
    have hcore : CoreI D := heq.symm ▸ (leastCoreI_spec reg).2.2.1
    obtain ⟨g, hg, hglt⟩ := hcore (insert b G)
    have hb_mem : b ∈ insert b G := Finset.mem_insert_self _ _
    have hsub : G ⊆ insert b G := Finset.subset_insert _ _
    have hgG := copy_mono_subset hg hsub
    refine ⟨g, ⟨hgG.1, fun x hx hxb => hgG.2.1 x hx (hxb.trans_le (botI_le reg D)), hgG.2.2⟩, ?_⟩
    intro y hy
    have hby : b < y := hbD.trans_le (hG y hy)
    have hgb : g b = b := hg.2.1 b hb_mem hbD
    exact ⟨hgb ▸ hg.1 b hb_mem y (hsub hy) hby, hglt y (hsub hy)⟩
  · intro hcof
    have hcore := coreI_of_proper_limit_and_cofinal reg hlim hcof
    exact le_antisymm (leastPosCoreI_le_leastCoreI reg) ((leastCoreI_spec reg).2.2.2.2 D hcore)

/-- Exact characterization of a proper-limit gap `D < C`: some finite `G ⊆ Ici D` has no
signed copy in `(b, D)` for some `b < D`. -/
theorem proper_limit_gap_iff_noSignedCopyIn (hlim : ∀ n, positive reg n < D) :
    D < C ↔ ∃ (b : Ω) (G : Finset Ω), b < D ∧ (∀ y ∈ G, D ≤ y) ∧ NoSignedCopyIn reg b D G := by
  constructor
  · intro hlt
    have hnot : ¬ CofinalSignedCopy reg D := fun hcof =>
      hlt.ne ((proper_limit_eq_signed_iff reg hlim).mpr hcof)
    unfold CofinalSignedCopy at hnot
    push Not at hnot
    obtain ⟨G, hG, b, hbD, hno⟩ := hnot
    refine ⟨b, G, hbD, hG, fun g hc hg => ?_⟩
    obtain ⟨y, hy, hby⟩ := hno g hc
    exact (hby (hg y hy).1).not_gt (hg y hy).2
  · rintro ⟨b, G, hbD, hG, hno⟩
    exact (leastPosCoreI_le_leastCoreI reg).lt_of_ne (fun heq => by
      obtain ⟨g, hcopy, hg⟩ := (proper_limit_eq_signed_iff reg hlim).mp heq G hG b hbD
      exact hno g hcopy hg)

/-- Any `NoSignedCopyIn reg b D G` immediately yields singleton-parameter `HighLoss D {b} G`. -/
theorem highLoss_singleton_of_noSignedCopyIn (hbD : b < D) (hG : ∀ y ∈ G, D ≤ y)
    (hno : NoSignedCopyIn reg b D G) : HighLoss D {b} G := by
  refine ⟨by simpa using hbD, hG, ?_⟩
  intro f hpc hflt
  by_contra hnotAdds
  have hsub : G ⊆ {b} ∪ G := Finset.subset_union_right
  have hpcG : PosCopy D G f := ImageCorePosStageOne.posCopy_mono_subset hpc hsub
  have hcopyG : Copy D G f := (no_add_iff hpcG).mp hnotAdds
  have hcopyBot : Copy (botI reg) G f :=
    ⟨hcopyG.1, fun x hx hxb => hcopyG.2.1 x hx (hxb.trans_le (botI_le reg D)), hcopyG.2.2⟩
  have hb_mem : b ∈ ({b} : Finset Ω) ∪ G := Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hfb : f b = b := hpc.2.1 b hb_mem hbD
  apply hno f hcopyBot
  intro y hy
  have hby : b < y := hbD.trans_le (hG y hy)
  exact ⟨hfb ▸ hpc.1 b hb_mem y (hsub hy) hby, hflt y (hsub hy)⟩

/-- Sharpens `A-R1694` at a proper limit: `D < C` forces singleton-parameter `HighLoss D {b} G`. -/
theorem proper_limit_gap_implies_singleton_highLoss (hlim : ∀ n, positive reg n < D)
    (hlt : D < C) :
    ∃ (b : Ω) (G : Finset Ω), b < D ∧ (∀ y ∈ G, D ≤ y) ∧ HighLoss D {b} G := by
  obtain ⟨b, G, hbD, hG, hno⟩ := (proper_limit_gap_iff_noSignedCopyIn reg hlim).mp hlt
  exact ⟨b, G, hbD, hG, highLoss_singleton_of_noSignedCopyIn reg hbD hG hno⟩

/-- Generalizes `A-R1689`'s `signed_limit` from `S = D` to `LimitOfTopsI reg D`:
if `D` is a proper limit of positive stages and `LimitOfTopsI reg D` holds, then `Covers D S`. -/
theorem proper_limit_covers_stageOne_of_limitOfTops (hlim : ∀ n, positive reg n < D)
    (htops : LimitOfTopsI reg D) : Covers D S := by
  have hbotD : botI reg < D :=
    (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)
  have hroom : Room D := (room_iff reg hbotD).mpr ⟨rfl, hlim⟩
  have hrel : SignedRelCutAtNext (botI reg) S D := restart reg hroom hbotD
  exact covers_next_of_signedRelCutAtNext reg (Iio_botI_countable reg) hrel htops

/-- At a proper limit with `D ≤ S`, every split finite set `L ∪ R` with `L < D` and `R ≥ S`
admits a signed copy below `S` fixing `L`. Thus the middle band `[D, S)` is the sole obstacle
to `Covers D S`. -/
theorem proper_limit_split_copy_below_stageOne (hlim : ∀ n, positive reg n < D)
    (hDS : D ≤ S) {L R : Finset Ω} (hL : ∀ x ∈ L, x < D) (hR : ∀ y ∈ R, S ≤ y) :
    ∃ φ, Copy D (L ∪ R) φ ∧ ∀ x ∈ L ∪ R, φ x < S := by
  classical
  let M := insert (botI reg) L
  have hMne : M.Nonempty := ⟨botI reg, Finset.mem_insert_self _ _⟩
  have hMlt : M.max' hMne < D :=
    (Finset.mem_insert.mp (M.max'_mem hMne)).elim
      (fun heq => heq ▸ (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
      (hL _)
  obtain ⟨m, hm⟩ := cofinal reg hMlt
  have hL_lt_a : ∀ x ∈ L, x < positive reg m := fun x hx =>
    (Finset.le_max' M x (Finset.mem_insert_of_mem hx)).trans_lt hm
  have hb_lt_D : positive reg (m + 1) < D := hlim (m + 1)
  have hb_lt_S : positive reg (m + 1) < S := hb_lt_D.trans_le hDS
  have hcov : PosCovers (positive reg m) (positive reg (m + 1)) := by
    rw [positive_succ]
    exact (posNext_spec reg (positive_countable reg m)).2.1
  obtain ⟨w, g, _, hwS, hg_copy, hbgw, hglt⟩ :=
    exists_standIn_copy_below_stageOneI reg (limitOfTopsI_stageOneI reg) hb_lt_S R
  have hsub : R ⊆ insert w R := Finset.subset_insert _ _
  have hgR : Copy (botI reg) R g := copy_mono_subset hg_copy hsub
  have hg_up : ∀ y ∈ R, positive reg (m + 1) ≤ g y := by
    intro y hy
    have hwy : w < y := hwS.trans_le (hR y hy)
    exact (hbgw.trans (hg_copy.1 w (Finset.mem_insert_self _ _) y (hsub hy) hwy)).le
  refine ⟨fun x => if x < D then x else g x,
    (positive_blocks reg m).splice reg hcov hb_lt_D.le hL_lt_a
      (fun y hy => hDS.trans (hR y hy)) hgR hg_up, ?_⟩
  intro x hx
  dsimp only
  rcases Finset.mem_union.mp hx with hxL | hxR
  · rw [if_pos (hL x hxL)]
    exact (hL x hxL).trans_le hDS
  · rw [if_neg (hDS.trans (hR x hxR)).not_gt]
    exact hglt x (hsub hxR)

end ProperLimit

/-! ### 3. Exact `(D, S, C)` comparison laws and empty-parameter `HighLoss` -/

section StageComparison

include reg

/-- `S ≤ D` holds iff every finite set has a signed copy below `D`. -/
theorem stageOneI_le_leastPosCoreI_iff : S ≤ D ↔ Covers (botI reg) D := by
  have hspec := next_spec reg (Iio_botI_countable reg)
  constructor
  · intro hle H
    obtain ⟨f, hf, hlt⟩ := hspec.2.1 H
    exact ⟨f, hf, fun x hx => (hlt x hx).trans_le hle⟩
  · intro hcov
    exact hspec.2.2.2 D (botI_le reg D) hcov

/-- When `S ≤ D`, empty-parameter `HighLoss D ∅ G` is impossible for every `G ⊆ Ici D`. -/
theorem not_highLoss_empty_of_stageOneI_le (hSD : S ≤ D) (G : Finset Ω) :
    ¬ HighLoss D ∅ G := by
  rintro ⟨_, hG, hloss⟩
  have hcov : Covers (botI reg) D := (stageOneI_le_leastPosCoreI_iff reg).mp hSD
  obtain ⟨f, hcopy, hflt⟩ := hcov G
  have hpc : PosCopy D (∅ ∪ G) f := by
    rw [Finset.empty_union]
    exact ⟨hcopy.1, fun x hx hxD => ((hG x hx).not_gt hxD).elim,
      fun xs l hmem hf => (hcopy.2.2 xs l hmem).mp hf⟩
  have hflt' : ∀ x ∈ (∅ : Finset Ω) ∪ G, f x < D := by
    simpa using hflt
  have hadds : Adds G f := hloss f hpc hflt'
  have hpcG : PosCopy (botI reg) G f := posCopy_of_copy hcopy
  exact ((no_add_iff hpcG).mpr hcopy) hadds

/-- If `S < D`, then `S < C` and positive stage 1 does not yet reach `D` (`P < D`,
hence `positive reg 1 < positive reg 2`). -/
theorem stageOneI_lt_leastPosCoreI_consequences (hSD : S < D) :
    S < C ∧ P < D ∧ positive reg 1 < positive reg 2 := by
  have hSC : S < C := hSD.trans_le (leastPosCoreI_le_leastCoreI reg)
  have hPS : P ≤ S := posStageOneI_le_stageOneI reg
  have hPD : P < D := hPS.trans_lt hSD
  have h1lt2 : positive reg 1 < positive reg 2 := by
    rw [positive_succ]
    exact lt_posNext_of_lt_D reg hPD
  exact ⟨hSC, hPD, h1lt2⟩

/-- If `D < S`, then `D < C` and some finite `H` has a positive copy below `D` while every
positive copy of `H` below `D` adds a false fact on `H`. -/
theorem leastPosCoreI_lt_stageOneI_witness (hDS : D < S) :
    D < C ∧ ∃ H : Finset Ω,
      (∃ f, PosCopy (botI reg) H f ∧ ∀ x ∈ H, f x < D) ∧
      (∀ f, PosCopy (botI reg) H f → (∀ x ∈ H, f x < D) → Adds H f) := by
  have hDC : D < C := hDS.trans_le (stageOneI_le_leastCoreI reg)
  have hncov : ¬ Covers (botI reg) D := fun hcov =>
    hDS.not_ge ((stageOneI_le_leastPosCoreI_iff reg).mpr hcov)
  unfold Covers at hncov
  push Not at hncov
  obtain ⟨H, hnoCopy⟩ := hncov
  obtain ⟨f0, hpc0, hlt0⟩ := leastPosCoreI_posCoreI reg H
  have hpc0' : PosCopy (botI reg) H f0 :=
    ⟨hpc0.1, fun x hx hxb => hpc0.2.1 x hx (hxb.trans_le (botI_le reg D)), hpc0.2.2⟩
  refine ⟨hDC, H, ⟨f0, hpc0', hlt0⟩, ?_⟩
  intro f hpc hflt
  by_contra hnotAdds
  obtain ⟨p, hpH, hDp⟩ := hnoCopy f ((no_add_iff hpc).mp hnotAdds)
  exact hDp.not_gt (hflt p hpH)

end StageComparison

end LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit

#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.closedHead_of_posNext_two_lt
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.not_escapeAt_of_posNext_two_lt
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.escapeAt_posNext_two_eq
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.closedHead_of_lt_positive_add_two
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.not_escapeAt_of_lt_positive_add_two
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.positive_le_of_escapeAt
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.reply_mem_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.reply_uniform_bound_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.signed_gap_sharp
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.coreI_of_proper_limit_and_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.proper_limit_eq_signed_iff
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.proper_limit_gap_iff_noSignedCopyIn
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.highLoss_singleton_of_noSignedCopyIn
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.proper_limit_gap_implies_singleton_highLoss
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.proper_limit_covers_stageOne_of_limitOfTops
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.proper_limit_split_copy_below_stageOne
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.stageOneI_le_leastPosCoreI_iff
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.not_highLoss_empty_of_stageOneI_le
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.stageOneI_lt_leastPosCoreI_consequences
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit.leastPosCoreI_lt_stageOneI_witness
