import LogicUnity.CrossRepo.ImageCoreCrestBlockExact

/-!
# Iterated crest restarts and global descent through the `ω²`-limit

Given a first cut `r` above `D := leastPosCoreI reg` with `UnitLoss reg T r`
(where `T := stepUp reg D`), define the iterated crests
`crestIter reg r k := (crest reg)^[k] r`.

`ImageCoreCrestBlockExact` left open whether positive reach restarts at the
second crest `crest reg (crest reg r)`. This file resolves that question and
iterates the full crest-block structure across all finite `k` and up to the
`ω²`-limit `w := sup_k crestIter reg r k`:

1. **Local compression from a triple**: From `Fact [c, c1, c2] 1` with
   `c ⋖ c1 ⋖ c2`, we prove `Local c c1 c2` and hence `Local c c c2`.
   Consequently `DescendsTo D r z c` propagates across `[c, c2]` to
   `DescendsTo D r z c1` and `DescendsTo D r z c2`.
2. **Guarded-floor descent**: Generalizing `Floor` to `GuardedFloor b y z t`
   (allowing finite guards below the source roof `y` rather than `≤ t`), we
   prove `NextCut.descends_guarded`. When `run reg c 2 < y`, the triple
   `[c, run reg c 1, run reg c 2]` together with the `CeilingGuard` below `c`
   forces `c ≤ f c` and `run reg c 1 ≤ f (run reg c 1)` for every `PosCopy T A f`,
   bridging the active crest gap where ordinary `Floor` fails.
3. **Full finite crest iteration**: By induction on `k`, for every `k : ℕ`:
   - `c_{k+1} := crestIter reg r (k + 1)` is an active `EmptyBelow` cut
     strictly below `P := posNext T` with `¬UnitLoss reg T c_{k+1}`,
     `Pin c_{k+1} (stepUp reg c_{k+1})`, unique triple
     `Fact [c_{k+1}, run reg c_{k+1} 1, run reg c_{k+1} 2] 1`,
     exact next unit loss `UnitLoss reg T (run reg c_{k+1} 2)`,
     `NextCut c_{k+1} (run reg c_{k+1} 2)`, and `Local c_{k+1} c_{k+1} (run reg c_{k+1} 2)`.
   - `DescendsTo D r z p` holds for every `p` with `r ≤ p ≤ crestIter reg r (k + 1)`.
   - Every `run reg c_{k+1} (n + 3)` and `c_{k+1}` are `Initial reg U` in any
     coherent exact-high ultrafilter limit separating `D` from `r`.
4. **The `ω²`-limit**: The least upper bound `w` of `{crestIter reg r k | k : ℕ}`
   satisfies `w ≤ P`, `Cut w`, `DescendsTo D r z w`, `Active w`,
   `¬UnitLoss reg T w`, `Pin w (stepUp reg w)`,
   `Fact [w, run reg w 1, run reg w 2] 1`, `Initial reg U w`, and
   **`¬EmptyBelow w`** (showing why the `EmptyBelow` / `no_triple_succ` argument
   for `UnitLoss reg T (run reg w 2)` stops precisely at `ω²`).
-/
namespace LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open LogicUnity.CrossRepo.ImageCoreCrestBlockExact
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open Filter

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m k : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)

local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

/-- The `k`-th iterated crest above `r`. -/
noncomputable def crestIter (r : Ω) (k : ℕ) : Ω := (crest reg)^[k] r

theorem crestIter_zero (r : Ω) : crestIter reg r 0 = r := rfl

theorem crestIter_succ (r : Ω) (k : ℕ) :
    crestIter reg r (k + 1) = crest reg (crestIter reg r k) :=
  Function.iterate_succ_apply' (crest reg) k r

theorem crestIter_strictMono (r : Ω) : StrictMono (crestIter reg r) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [crestIter_succ]
  exact lt_crest reg _

theorem crestIter_ge (r : Ω) (k : ℕ) : r ≤ crestIter reg r k :=
  (crestIter_strictMono reg r).monotone (Nat.zero_le k)

/-! ## Section 1: Local compression from an exact triple -/

/-- A triple `[c, c1, c2]` with `c ⋖ c1 ⋖ c2` compresses `< c2` below `c1`
    while fixing every point `< c`. -/
theorem local_step_of_triple {c1 c2 : Ω} (h : Fact [c, c1, c2] 1)
    (hc1 : c ⋖ c1) (hc2 : c1 ⋖ c2) : Local c c1 c2 := by
  intro F hF
  let F' : Finset Ω := insert c1 F
  have hF' : ∀ w ∈ F', w < c2 := fun w hw =>
    (Finset.mem_insert.mp hw).elim (fun e => e ▸ hc2.1) (hF w)
  have hrefl : Refl (BelowR Fact c2) [c, c1] c2 1 := by
    have ⟨hb, _⟩ := fact_unfold (c := c2) (by simp) h
    simpa [List.dropLast_concat] using hb.2.1
  have hlow : ∀ w ∈ ([c, c1] : List Ω), w < c2 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hc1.1.trans hc2.1
    · exact hc2.1
  obtain ⟨f, _, hmono, hfix, hpin, hfact⟩ := bounded_refl hlow hrefl hF'
  have hfc1 : f c1 = c := hpin 0 c c1 (by simp) (by simp) (Finset.mem_insert_self _ _)
  have hsub : F ⊆ F' := Finset.subset_insert _ _
  refine ⟨f, ⟨fun w hw u hu hwu => hmono w (hsub hw) u (hsub hu) hwu,
    fun w hw hwc => hfix w (hsub hw) (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hwc
      · exact hwc.trans hc1.1),
    fun ys m hys hf => hfact ys m hf (fun w hw => hsub (hys w hw))⟩, ?_⟩
  intro w hw
  have hwle : w ≤ c1 := le_of_not_gt fun hgt => hc2.2 hgt (hF w hw)
  rcases hwle.lt_or_eq with hlt | rfl
  · exact ((hmono w (hsub hw) c1 (Finset.mem_insert_self _ _) hlt).trans_eq hfc1).trans hc1.1
  · exact hfc1.trans_lt hc1.1

/-- Combining `Pin.reach` (`Local c c c1`) with `local_step_of_triple` (`Local c c1 c2`)
    gives `Local c c c2`. -/
theorem local_two_of_triple {c1 c2 : Ω} (h : Fact [c, c1, c2] 1)
    (hc1 : c ⋖ c1) (hc2 : c1 ⋖ c2) : Local c c c2 := by
  have hpin : Pin c c1 := ⟨c2, h⟩
  exact hpin.reach.2.trans (local_step_of_triple h hc1 hc2)

/-- `DescendsTo d r z c` propagates upward to any `p ≥ c` with `Local c c p`. -/
theorem descendsTo_of_local (hcut : Cut c) (hrc : r ≤ c) (hcp : c ≤ p)
    (hloc : Local c c p) (hdesc : DescendsTo d r z c) :
    DescendsTo d r z p := by
  intro y hpy hyz xs l hlo hv
  have hfc : Fact (xs ++ [c]) l := hdesc y (hcp.trans hpy) hyz xs l hlo hv
  have htr : Transfers d c c p := fun ys m hne hylo hrefl =>
    Local.refl (fun w hw => (hylo w hw).2) hne le_rfl hloc (Local.of_le hcp) hrefl
  exact htr.down hcut hcp (fun w hw => ⟨(hlo w hw).1, (hlo w hw).2.trans_le hrc⟩) hfc

/-! ## Section 2: Guarded-floor downward transfer -/

/-- A floor for `t` whose finite guard is allowed to lie anywhere strictly below `y`
    (rather than `≤ t`). -/
def GuardedFloor (b y z t : Ω) : Prop :=
  ∃ A : Finset Ω, (∀ a ∈ A, a < y) ∧ t ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → t ≤ f t

theorem Floor.guarded (h : Floor b z t) (hty : t < y) : GuardedFloor b y z t := by
  obtain ⟨A, hAle, htA, hfix⟩ := h
  exact ⟨A, fun a ha => (hAle a ha).trans_lt hty, htA, hfix⟩

/-- Simultaneous guarded floor support for all `t ∈ F` with `x ≤ t`. -/
theorem guarded_floor_support (hF : ∀ t ∈ F, t < y)
    (hfl : ∀ t ∈ F, x ≤ t → GuardedFloor b y z t) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ a ∈ G, a < y) ∧
      ∀ f, PosCopy b G f → (∀ a ∈ G, f a < z) → ∀ t ∈ F, x ≤ t → t ≤ f t := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert t F _ ih =>
    have hsub := Finset.subset_insert t F
    have ht := Finset.mem_insert_self t F
    obtain ⟨G, hFG, hGy, hGfix⟩ := ih (fun w hw => hF w (hsub hw)) (fun w hw => hfl w (hsub hw))
    have hAt : ∃ A : Finset Ω, t ∈ A ∧ (∀ a ∈ A, a < y) ∧
        ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → x ≤ t → t ≤ f t := by
      rcases lt_or_ge t x with hlt | hge
      · exact ⟨{t}, by simp, by simp [hF t ht], fun _ _ _ hxt => (hlt.not_ge hxt).elim⟩
      · obtain ⟨A, hAy, htA, hfix⟩ := hfl t ht hge
        exact ⟨A, htA, hAy, fun f hf hfz _ => hfix f hf hfz⟩
    obtain ⟨A, htA, hAy, hAfix⟩ := hAt
    have hleft : A ⊆ A ∪ G := Finset.subset_union_left
    have hright : G ⊆ A ∪ G := Finset.subset_union_right
    refine ⟨A ∪ G, ?_, fun a ha => (Finset.mem_union.mp ha).elim (hAy a) (hGy a), ?_⟩
    · intro w hw
      exact (Finset.mem_insert.mp hw).elim (fun e => e ▸ hleft htA) (fun hw' => hright (hFG hw'))
    · intro f hf hfz w hw hxw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hAfix f (posCopy_mono_subset hf hleft) (fun a ha => hfz a (hleft ha)) hxw
      · exact hGfix f (posCopy_mono_subset hf hright) (fun a ha => hfz a (hright ha)) w hw' hxw

/-- `NextCut.transfer` using `GuardedFloor` instead of `Floor`. -/
theorem NextCut.transfer_guarded (s : NextCut d x) (xp : x ≤ p) (py : p ≤ y)
    (xy : x < y) (yz : y ≤ z)
    (fl : ∀ t, x ≤ t → t < p → GuardedFloor (stepUp reg d) y z t)
    (ih : ∀ t, x ≤ t → t < p → DescendsTo d x z t) :
    Transfers (stepUp reg d) x y p := by
  intro xs l ne lo r F lim
  obtain ⟨A, bnd, ia, v⟩ := s.confined_support reg F
  obtain ⟨G, sub, small, k⟩ := guarded_floor_support (fun t ht => (lim t ht).trans_le py)
    (fun t ht hxt => fl t hxt (lim t ht))
  let H := A ∪ G
  have sa : A ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have sf := sub.trans sg
  have low : ∀ t ∈ H, t < y := fun t jt => (Finset.mem_union.mp jt).elim
    (fun q => (bnd t q).trans_lt xy) (fun q => small t q)
  obtain ⟨g, u, m, w, j, t⟩ := bounded_refl
    (fun a ha => (lo a ha).2.trans_le (xp.trans py)) r low
  have k' : PosCopy (stepUp reg d) H g :=
    ⟨m, fun a ha h => w a ha (fun b hb => h.trans_le (lo b hb).1), fun ys n a b => t ys n b a⟩
  have gz : ∀ a ∈ H, g a < z := fun a ha => (u a ha).trans_le yz
  have fixed := k'.2.1 d (sa ia) (cov_step reg d).1
  have down := v _ _ (posCopy_mono_subset k' sa) _ s.right (fixed.trans_lt s.lt)
  have bound : ∀ a ∈ H, d ≤ a → d ≤ g a := by
    intro a ha hda
    rcases hda.eq_or_lt with rfl | hda
    · exact fixed.ge
    · exact (fixed.symm.trans_lt (m d (sa ia) a ha hda)).le
  have gt := k g (posCopy_mono_subset k' sg) (fun a ha => gz a (sg ha))
  have yes := Cut.preserve_high s.right s.left s.lt.le
    (posCopy_mono_param (cov_step reg d).1.le k') sf down bound (fun a ha hxa =>
      ih a hxa (lim a ha) (g a) (gt a ha hxa) (gz a (sf ha)).le)
  let f (a : Ω) := if a < x then g a else a
  have below : ∀ a ∈ F, f a < p := by
    intro a ha
    dsimp only [f]
    split
    · next hax => exact (down a ha hax).trans_le xp
    · exact lim a ha
  refine ⟨f, yes.1, ?_, ?_, fun ys n old o => ⟨yes.2.2 ys n o old.1, ?_⟩⟩
  · intro a ha h
    have b' := List.head_mem ne
    exact (if_pos ((h _ b').trans (lo _ b').2)).trans (w a (sf ha) h)
  · intro n a c ia ic q
    exact (if_pos (lo _ (List.mem_of_getElem? ic)).2).trans (j n a c ia ic (sf q))
  · intro a ha
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp (List.mem_of_getLast? ha)
    exact below w' (o w' hw')

/-- Well-founded guarded descent: at each `q ∈ [x, p]`, either `DescendsTo d x z q`
    is supplied directly (e.g., via `Local` at an active crest gap), or every
    `t ∈ [x, q)` has a `GuardedFloor` below every `y > q`. -/
theorem NextCut.descends_guarded (s : NextCut d x) (xp : x ≤ p)
    (step_fl : ∀ q, x ≤ q → q ≤ p →
      (∀ y, q < y → y ≤ z → ∀ t, x ≤ t → t < q → GuardedFloor (stepUp reg d) y z t) ∨
      DescendsTo d x z q) :
    DescendsTo d x z p := by
  induction p using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h p ih =>
    rcases step_fl p xp le_rfl with hfl | hdirect
    · intro y py yz xs l lo v
      rcases py.eq_or_lt with rfl | lt
      · exact v
      by_cases e : ∀ a ∈ xs, stepUp reg d ≤ a
      · exact (NextCut.transfer_guarded reg s xp py (xp.trans_lt lt) yz (hfl y lt yz)
          (fun t xt tp => ih t tp xt (fun q xq qt => step_fl q xq (qt.trans tp.le)))).down
          s.right xp (fun a ha => ⟨e a ha, (lo a ha).2⟩) v
      rcases lt_or_ge (xs ++ [y]).length (l + 2) with n | n
      · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
          (shape_smaller (fact_shape v) (fun a ha => (lo a ha).2.trans_le xp))
      push Not at e
      obtain ⟨a, ha, hat⟩ := e
      have da := (lo a ha).1.eq_of_not_lt fun o => (cov_step reg d).2 o hat
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
      have ll : l < xs.length := by simp at n; omega
      have first : xs[0] = d :=
        le_antisymm ((low_of_at (List.pairwise_append.mp (fact_shape v).1).1 hidx
          (Nat.zero_le _) le_rfl).trans da.ge) (lo _ (List.getElem_mem _)).1
      have sp := Cut.sparse s.left
      rw [← first] at sp
      have hcov := (sparse_row v n List.getLast?_concat
        (by rwa [List.getElem_append_left (show 0 < xs.length by omega)])).2
      rw [List.getElem_append_left ll] at hcov
      exact (hcov.2 ((lo _ (List.getElem_mem ll)).2.trans_le xp) lt).elim
    · exact hdirect

/-- Guarded floor at an active crest `c := crest reg b` and its successor `run reg c 1`
    whenever `UnitLoss reg T b`, `Fact [c, run reg c 1, run reg c 2] 1`, and
    `run reg c 2 < y`. -/
theorem crest_guarded_floors (ub : UnitLoss reg T b)
    (htriple : Fact [crest reg b, run reg (crest reg b) 1, run reg (crest reg b) 2] 1)
    (hy : run reg (crest reg b) 2 < y) :
    GuardedFloor T y z (crest reg b) ∧ GuardedFloor T y z (run reg (crest reg b) 1) := by
  set c := crest reg b
  set c1 := run reg c 1
  set c2 := run reg c 2
  have hc_c1 : c ⋖ c1 := by change c ⋖ run reg c 1; rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2; rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hbc : b < c := lt_crest reg b
  obtain ⟨G, hGle, hbG, hGfix⟩ := ub.guard reg
  let A : Finset Ω := insert c (insert c1 (insert c2 G))
  have hGA : G ⊆ A := fun w hw => by simp [A, hw]
  have hAy : ∀ w ∈ A, w < y := by
    intro w hw
    simp only [A, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact (hc_c1.1.trans hc1_c2.1).trans hy
    · exact hc1_c2.1.trans hy
    · exact hy
    · exact ((hGle w hw).trans_lt hbc).trans ((hc_c1.1.trans hc1_c2.1).trans hy)
  have hfc_ge : ∀ f, PosCopy T A f → c ≤ f c := by
    intro f hf
    by_contra! hlt
    have hbfb : b ≤ f b := hGfix f (posCopy_mono_subset hf hGA)
    have hbfc : b < f c := hbfb.trans_lt (hf.1 b (hGA hbG) c (by simp [A]) hbc)
    have hfact' : Fact [f c, f c1, f c2] 1 := hf.2.2 [c, c1, c2] 1 (by simp [A]) htriple
    obtain ⟨n, hn⟩ := before_crest hlt
    obtain ⟨q, hq⟩ := run_limit reg hbfc hn
    exact no_triple_succ hq (f c1) (f c2) hfact'
  refine ⟨⟨A, hAy, by simp [A], fun f hf _ => hfc_ge f hf⟩,
    ⟨A, hAy, by simp [A], fun f hf _ => ?_⟩⟩
  have hge := hfc_ge f hf
  have hlt : c < f c1 := hge.trans_lt (hf.1 c (by simp [A]) c1 (by simp [A]) hc_c1.1)
  exact le_of_not_gt fun hgt => hc_c1.2 hlt hgt

/-! ## Section 3: Inductive block structure for all finite iterated crests -/

/-- Exact structural invariant at the `(k + 1)`-th iterated crest `c := crestIter reg r (k + 1)`. -/
structure CrestBlock (r : Ω) (k : ℕ) : Prop where
  cut : Cut (crestIter reg r (k + 1))
  active : Active (crestIter reg r (k + 1))
  not_loss : ¬ UnitLoss reg T (crestIter reg r (k + 1))
  pin : Pin (crestIter reg r (k + 1)) (stepUp reg (crestIter reg r (k + 1)))
  triple : Fact [crestIter reg r (k + 1), run reg (crestIter reg r (k + 1)) 1,
    run reg (crestIter reg r (k + 1)) 2] 1
  two_loss : UnitLoss reg T (run reg (crestIter reg r (k + 1)) 2)
  two_cut : Cut (run reg (crestIter reg r (k + 1)) 2)
  next_cut : NextCut (crestIter reg r (k + 1)) (run reg (crestIter reg r (k + 1)) 2)
  local_two : Local (crestIter reg r (k + 1)) (crestIter reg r (k + 1))
    (run reg (crestIter reg r (k + 1)) 2)
  lt_P : crestIter reg r (k + 1) < P

/-- Helper: given `Active c`, `Cut c`, `D < c`, and `UnitLoss reg T b` with `c = crest reg b`,
    build the full `CrestBlock` data at `c`. -/
theorem crest_block_from_active (hcut : Cut (crest reg b)) (hact : Active (crest reg b))
    (hDb : D < b) (ub : UnitLoss reg T b) :
    ¬ UnitLoss reg T (crest reg b) ∧
    Pin (crest reg b) (stepUp reg (crest reg b)) ∧
    Fact [crest reg b, run reg (crest reg b) 1, run reg (crest reg b) 2] 1 ∧
    UnitLoss reg T (run reg (crest reg b) 2) ∧
    Cut (run reg (crest reg b) 2) ∧
    NextCut (crest reg b) (run reg (crest reg b) 2) ∧
    Local (crest reg b) (crest reg b) (run reg (crest reg b) 2) ∧
    crest reg b < P := by
  set c := crest reg b
  set c1 := run reg c 1
  set c2 := run reg c 2
  have hc_c1 : c ⋖ c1 := by change c ⋖ run reg c 1; rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2; rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hDc : D < c := hDb.trans (lt_crest reg b)
  have hnot_loss : ¬ UnitLoss reg T c := fun hu => hu.inactive reg hDc hact
  have hpin : Pin c (stepUp reg c) := Cut.first_pin reg hcut hact
  have htriple : Fact [c, c1, c2] 1 := by
    have hfact := hpin.at_succ (cov_step reg (stepUp reg c))
    simpa only [c, c1, c2, run, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hfact
  have hc1_not_cut : ¬ Cut c1 := by
    intro hc1c
    have h1 := hc1c htriple (by simp) ⟨c, by simp, hc_c1.1⟩ c1 (by simp)
    exact lt_irrefl _ h1
  have htwo_loss : UnitLoss reg T c2 := by
    intro hloc
    obtain ⟨G, hGle, hbG, hGfix⟩ := ub.guard reg
    let F : Finset Ω := insert c (insert c1 (insert c2 G))
    have hGF : G ⊆ F := fun w hw => by simp [F, hw]
    have hlow : ∀ w ∈ F, w < stepUp reg c2 := by
      intro w hw
      simp only [F, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | rfl | hw
      · exact (hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1
      · exact hc1_c2.1.trans (cov_step reg c2).1
      · exact (cov_step reg c2).1
      · exact ((hGle w hw).trans_lt (lt_crest reg b)).trans
          ((hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1)
    obtain ⟨f, hf, hflt⟩ := hloc F hlow
    have hbfb : b ≤ f b := hGfix f (posCopy_mono_subset hf hGF)
    have hbfc : b < f c := hbfb.trans_lt (hf.1 b (hGF hbG) c (by simp [F]) (lt_crest reg b))
    have hfact' : Fact [f c, f c1, f c2] 1 := hf.2.2 [c, c1, c2] 1 (by simp [F]) htriple
    have hfc2_le : f c2 ≤ c1 := le_of_not_gt fun hgt => hc1_c2.2 hgt (hflt c2 (by simp [F]))
    have hfc1_lt : f c1 < c1 := (triple_shape hfact').2.trans_le hfc2_le
    have hfc1_le : f c1 ≤ c := le_of_not_gt fun hgt => hc_c1.2 hgt hfc1_lt
    have hfc_lt : f c < c := (triple_shape hfact').1.trans_le hfc1_le
    obtain ⟨n, hn⟩ := before_crest hfc_lt
    obtain ⟨q, hq⟩ := run_limit reg hbfc hn
    exact no_triple_succ hq (f c1) (f c2) hfact'
  have htwo_cut : Cut c2 := htwo_loss.cut_above reg hcut hDc (run_ge reg c 2)
  have hnext : NextCut c c2 := by
    refine ⟨hcut, htwo_cut, hc_c1.1.trans hc1_c2.1, ?_⟩
    intro t hct htc
    by_contra! ht2
    have ht_ge : c1 ≤ t := le_of_not_gt fun hlt => hc_c1.2 hct hlt
    have ht_le : t ≤ c1 := le_of_not_gt fun hgt => hc1_c2.2 hgt ht2
    exact hc1_not_cut ((le_antisymm ht_le ht_ge) ▸ htc)
  have hloc2 : Local c c c2 := local_two_of_triple htriple hc_c1 hc1_c2
  have hltP : c < P := (hc_c1.1.trans hc1_c2.1).trans (htwo_loss.bound reg (after_D_countable reg))
  exact ⟨hnot_loss, hpin, htriple, htwo_loss, htwo_cut, hnext, hloc2, hltP⟩

/-- Every `t` with `r ≤ t < crestIter reg r (k + 1)` lies in a unique block `[c_j, c_{j+1})`. -/
theorem mem_crestIter_block (r : Ω) (k : ℕ) (hrt : r ≤ t) (ht : t < crestIter reg r (k + 1)) :
    ∃ j ≤ k, crestIter reg r j ≤ t ∧ t < crestIter reg r (j + 1) := by
  induction k with
  | zero => exact ⟨0, le_rfl, hrt, ht⟩
  | succ k ih =>
    rcases lt_or_ge t (crestIter reg r (k + 1)) with hlt | hge
    · obtain ⟨j, hjk, h1, h2⟩ := ih hlt
      exact ⟨j, hjk.trans (Nat.le_succ k), h1, h2⟩
    · exact ⟨k + 1, le_rfl, hge, ht⟩

/-- Helper: for a block `j` with `CrestBlock reg r j` (and `UnitLoss` below `c_{j+1}`),
    every `t ∈ [c_{j+1}, c_{j+2})` has a `GuardedFloor T y z t` whenever `run reg c_{j+1} 2 < y`. -/
theorem block_guarded_floor (u : UnitLoss reg T r)
    (hb : ∀ j ≤ k, CrestBlock reg r j) {j : ℕ} (hjk : j ≤ k)
    (ht1 : crestIter reg r (j + 1) ≤ t) (ht2 : t < crestIter reg r (j + 2))
    (hty : t < y) (hy : run reg (crestIter reg r (j + 1)) 2 < y) :
    GuardedFloor T y z t := by
  set c := crestIter reg r (j + 1)
  set c1 := run reg c 1
  set c2 := run reg c 2
  have hc_c1 : c ⋖ c1 := by change c ⋖ run reg c 1; rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2; rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hbj := hb j hjk
  rcases lt_or_ge t c2 with hlt | hge
  · -- Either `t = c` or `t = c1`.
    have hprev : ∃ b, crest reg b = c ∧ UnitLoss reg T b := by
      cases j with
      | zero => exact ⟨r, by simp [c, crestIter_succ, crestIter_zero], u⟩
      | succ j' =>
        have hbj' := hb j' (Nat.le_of_succ_le hjk)
        refine ⟨run reg (crestIter reg r (j' + 1)) 2, ?_, hbj'.two_loss⟩
        rw [crest_run_eq, ← crestIter_succ]
    obtain ⟨b, hbc, hub⟩ := hprev
    have htr : Fact [crest reg b, run reg (crest reg b) 1, run reg (crest reg b) 2] 1 :=
      hbc.symm ▸ hbj.triple
    have hy' : run reg (crest reg b) 2 < y := hbc.symm ▸ hy
    have hgf := crest_guarded_floors reg (z := z) hub htr hy'
    rcases ht1.eq_or_lt with rfl | hct
    · exact hbc ▸ hgf.1
    · have ht_ge : c1 ≤ t := le_of_not_gt fun h => hc_c1.2 hct h
      have ht_le : t ≤ c1 := le_of_not_gt fun h => hc1_c2.2 h hlt
      have rfl_t : t = c1 := le_antisymm ht_le ht_ge
      rw [rfl_t]
      change GuardedFloor T y z (run reg c 1)
      exact hbc ▸ hgf.2
  · -- `c2 ≤ t < crest reg c = crest reg c2`, so ordinary `Floor` applies.
    have hlt_cr : t < crest reg c2 := by
      rw [crest_run_eq, ← crestIter_succ]
      exact ht2
    exact Floor.guarded ((hbj.two_loss.floor reg z).before_crest reg hge hlt_cr) hty

/-- Main strong induction: for every `k : ℕ`, `DescendsTo D r z p` holds for all
    `r ≤ p ≤ crestIter reg r (k + 1)`, and `CrestBlock reg r j` holds for all `j ≤ k`. -/
theorem crestIter_strong (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ) :
    (∀ z p, r ≤ p → p ≤ crestIter reg r (k + 1) → DescendsTo D r z p) ∧
    (∀ j ≤ k, CrestBlock reg r j) := by
  induction k with
  | zero =>
    have hdesc : ∀ z p, r ≤ p → p ≤ crestIter reg r 1 → DescendsTo D r z p := by
      intro z p hrp hp1
      rw [crestIter_succ, crestIter_zero] at hp1
      exact s.later reg u hrp hp1
    have hcut : Cut (crest reg r) := u.crest_cut reg s.right s.lt
    have hact : Active (crest reg r) := u.restart reg s
    obtain ⟨hnl, hpin, htr, h2l, h2c, hnc, hloc, hltP⟩ :=
      crest_block_from_active reg hcut hact s.lt u
    refine ⟨hdesc, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨hcut, hact, hnl, hpin, htr, h2l, h2c, hnc, hloc, hltP⟩
  | succ k ih =>
    obtain ⟨hdesc_prev, hblocks⟩ := ih
    set ck := crestIter reg r (k + 1)
    set ck1 := run reg ck 1
    set ck2 := run reg ck 2
    set cnext := crestIter reg r (k + 2)
    have hbk := hblocks k le_rfl
    have hck_c1 : ck ⋖ ck1 := by change ck ⋖ run reg ck 1; rw [run_step_eq]; exact cov_step reg ck
    have hc1_c2 : ck1 ⋖ ck2 := by
      change run reg ck 1 ⋖ run reg ck 2; rw [run_step_eq]; exact cov_step reg (run reg ck 1)
    have hcnext_eq : cnext = crest reg ck := crestIter_succ reg r (k + 1)
    have hcr_ck2 : crest reg ck2 = cnext := by rw [crest_run_eq, ← hcnext_eq]
    -- Step A: `DescendsTo D r z p` for all `r ≤ p ≤ cnext`.
    have hdesc_next : ∀ z p, r ≤ p → p ≤ cnext → DescendsTo D r z p := by
      intro z p hrp hpc
      refine NextCut.descends_guarded reg s hrp fun q hrq hqp => ?_
      have hqc : q ≤ cnext := hqp.trans hpc
      rcases le_or_gt q ck with hqle | hqgt
      · exact Or.inr (hdesc_prev z q hrq hqle)
      · rcases lt_or_ge q ck2 with hqlt2 | hqge2
        · -- `q = ck1`
          have hq1 : q = ck1 := le_antisymm
            (le_of_not_gt fun h => hc1_c2.2 h hqlt2)
            (le_of_not_gt fun h => hck_c1.2 hqgt h)
          rw [hq1]
          exact Or.inr (descendsTo_of_local hbk.cut (crestIter_ge reg r (k + 1)) hck_c1.1.le
            hbk.pin.reach.2 (hdesc_prev z ck (crestIter_ge reg r (k + 1)) le_rfl))
        · rcases hqge2.eq_or_lt with rfl | hqgt2
          · -- `q = ck2`
            exact Or.inr (descendsTo_of_local hbk.cut (crestIter_ge reg r (k + 1))
              (hck_c1.1.trans hc1_c2.1).le hbk.local_two
              (hdesc_prev z ck (crestIter_ge reg r (k + 1)) le_rfl))
          · -- `ck2 < q ≤ cnext`: every `t ∈ [r, q)` has `GuardedFloor T y z t` for any `y > q`.
            refine Or.inl fun y hqy hyz t hrt htq => ?_
            have hty : t < y := htq.trans hqy
            have htc : t < cnext := htq.trans_le hqc
            obtain ⟨j, hjk1, hj1, hj2⟩ := mem_crestIter_block reg r (k + 1) hrt htc
            cases j with
            | zero =>
              rw [crestIter_zero] at hj1
              rw [crestIter_succ, crestIter_zero] at hj2
              exact Floor.guarded ((u.floor reg z).before_crest reg hj1 hj2) hty
            | succ j' =>
              have hj'k : j' ≤ k := Nat.le_of_succ_le_succ hjk1
              have hrun2_lt_y : run reg (crestIter reg r (j' + 1)) 2 < y := by
                rcases hj'k.eq_or_lt with rfl | hlt
                · exact hqgt2.trans hqy
                · have h1 : run reg (crestIter reg r (j' + 1)) 2 < crestIter reg r (j' + 2) := by
                    rw [crestIter_succ reg r (j' + 1)]; exact run_lt_crest reg _ 2
                  have h2 : crestIter reg r (j' + 2) ≤ ck :=
                    (crestIter_strictMono reg r).monotone (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt))
                  exact (h1.trans_le h2).trans (hqgt.trans hqy)
              exact block_guarded_floor reg u hblocks hj'k hj1 hj2 hty hrun2_lt_y
    -- Step B: `Cut cnext`
    have hcut_next : Cut cnext := by
      rw [← hcr_ck2]
      exact hbk.two_loss.crest_cut reg hbk.two_cut
        (s.lt.trans_le ((crestIter_ge reg r (k + 1)).trans (run_ge reg ck 2)))
    -- Step C: No triple `[x, y, cnext]` with `r ≤ x`.
    have hno_triple : ∀ x y, r ≤ x → ¬ Fact [x, y, cnext] 1 := by
      intro x y hrx hfact
      have hxlt : x < cnext := (triple_shape hfact).1.trans (triple_shape hfact).2
      obtain ⟨j, hjk1, hj1, hj2⟩ := mem_crestIter_block reg r (k + 1) hrx hxlt
      rcases hj1.eq_or_lt with rfl | hlt
      · cases j with
        | zero =>
          rw [crestIter_zero] at hfact
          exact u.inactive reg s.lt ⟨y, (triple_shape hfact).1, (show Pin r y from ⟨cnext, hfact⟩).reach⟩
        | succ j' =>
          have hcut_j : Cut (crestIter reg r (j' + 1)) :=
            (hblocks j' (Nat.le_of_succ_le_succ hjk1)).cut
          have hcov := (Cut.sparse hcut_j).triple_covBy hfact
          rw [hcnext_eq] at hcov
          exact crest_limit reg ck y hcov
      · rw [crestIter_succ] at hj2
        obtain ⟨n, hn⟩ := before_crest hj2
        obtain ⟨q', hq'⟩ := run_limit reg hlt hn
        exact no_triple_succ hq' y cnext hfact
    -- Step D: `Active cnext`
    have hact_next : Active cnext := by
      by_contra hno
      have hDcnext : D < cnext := s.lt.trans_le (crestIter_ge reg r (k + 2))
      obtain ⟨F, _, hi, hv⟩ := inactive_high reg hDcnext hno
      have hF_cr : ∀ w ∈ F, w < crest reg ck := hcnext_eq ▸ hv.1
      obtain ⟨n, hn⟩ := crest_bound hF_cr
      have hb : ∀ w ∈ F, w < run reg ck (n + 1) := fun w hw =>
        (hn w hw).trans_lt (run_cov reg ck n).1
      have hlt_cnext : run reg ck (n + 1) < cnext := by
        rw [hcnext_eq]; exact run_lt_crest reg ck (n + 1)
      apply hv.2 (run reg ck (n + 1)) hlt_cnext hb
      intro xs l hxs
      refine ⟨hxs.1, ?_⟩
      rcases lt_or_ge l xs.length with hl | hl
      · have hloD : ∀ w ∈ xs, D ≤ w := fun w hw => hi w (hxs.1 w hw)
        have hpiv := pivot_triple hxs.2 (by simp; omega) (c := cnext) List.getLast?_concat
        rw [List.getElem_append_left (by omega), List.getElem_append_left hl] at hpiv
        have hx0_lt_r : xs[0] < r := lt_of_not_ge fun hge => hno_triple _ _ hge hpiv
        have hlo_r : ∀ w ∈ xs, w < r := by
          have hcut_r := s.right hxs.2 (by simp; omega)
            ⟨xs[0], List.mem_append_left _ (List.getElem_mem _), hx0_lt_r⟩
          rwa [List.dropLast_concat] at hcut_r
        have hr_le : r ≤ run reg ck (n + 1) :=
          (crestIter_ge reg r (k + 1)).trans (run_ge reg ck (n + 1))
        exact hdesc_next cnext (run reg ck (n + 1)) hr_le hlt_cnext.le cnext
          hlt_cnext.le le_rfl xs l (fun w hw => ⟨hloD w hw, hlo_r w hw⟩) hxs.2
      · exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr
          (shape_smaller (fact_shape hxs.2) (fun w hw => hb w (hxs.1 w hw)))
    -- Step E: Build `CrestBlock reg r (k + 1)` using `crest_block_from_active` at `b = ck2`.
    have hcut_cr : Cut (crest reg ck2) := hcr_ck2.symm ▸ hcut_next
    have hact_cr : Active (crest reg ck2) := hcr_ck2.symm ▸ hact_next
    have hDck2 : D < ck2 := s.lt.trans_le ((crestIter_ge reg r (k + 1)).trans (run_ge reg ck 2))
    obtain ⟨hnl, hpin, htr, h2l, h2c, hnc, hloc, hltP⟩ :=
      crest_block_from_active reg hcut_cr hact_cr hDck2 hbk.two_loss
    have hblock_next : CrestBlock reg r (k + 1) := by
      have hcr_eq : crest reg ck2 = crestIter reg r (k + 1 + 1) := hcr_ck2
      exact ⟨hcut_next, hact_next, hcr_eq ▸ hnl, hcr_eq ▸ hpin, hcr_eq ▸ htr,
        hcr_eq ▸ h2l, hcr_eq ▸ h2c, hcr_eq ▸ hnc, hcr_eq ▸ hloc, hcr_eq ▸ hltP⟩
    refine ⟨hdesc_next, fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact hblock_next
    · exact hblocks j (Nat.lt_succ_iff.mp hlt)

/-- Direct corollary: `CrestBlock reg r k` holds for every `k : ℕ`. -/
theorem crestIter_block (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ) :
    CrestBlock reg r k :=
  (crestIter_strong reg u s k).2 k le_rfl

/-- Direct corollary: `DescendsTo D r z p` holds for every `p` with `r ≤ p ≤ crestIter reg r (k + 1)`. -/
theorem crestIter_descends (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ)
    (hrp : r ≤ p) (hpc : p ≤ crestIter reg r (k + 1)) :
    DescendsTo D r z p :=
  (crestIter_strong reg u s k).1 z p hrp hpc

/-- Resolution of the open blocking lemma from `ImageCoreCrestBlockExact`:
    positive reach restarts at the second crest `crest reg (crest reg r)`. -/
theorem crest_crest_active (u : UnitLoss reg T r) (s : NextCut D r) :
    Active (crest reg (crest reg r)) := by
  have h := (crestIter_block reg u s 1).active
  simpa only [crestIter_succ, crestIter_zero] using h

/-- Exact unique triple and pin at every finite iterated crest `crestIter reg r (k + 1)`. -/
theorem crestIter_triple_unique (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ) :
    Fact [crestIter reg r (k + 1), y, z] 1 ↔
      y = run reg (crestIter reg r (k + 1)) 1 ∧ z = run reg (crestIter reg r (k + 1)) 2 := by
  set c := crestIter reg r (k + 1)
  have hbk := crestIter_block reg u s k
  constructor
  · intro hfact
    have hcy : c < y := (triple_shape hfact).1
    have hc_c1 : c ⋖ run reg c 1 := by rw [run_step_eq]; exact cov_step reg c
    have hc1_c2 : run reg c 1 ⋖ run reg c 2 := by rw [run_step_eq]; exact cov_step reg (run reg c 1)
    have hc_lt_c2 : c < run reg c 2 := hc_c1.1.trans hc1_c2.1
    have hy_lt_c2 : y < run reg c 2 :=
      hbk.two_cut hfact (by simp) ⟨c, by simp, hc_lt_c2⟩ y (by simp)
    have hy_eq : y = run reg c 1 := le_antisymm
      (le_of_not_gt fun hgt => hc1_c2.2 hgt hy_lt_c2)
      (le_of_not_gt fun hlt => hc_c1.2 hcy hlt)
    subst hy_eq
    have hcov_yz : run reg c 1 ⋖ z := (Cut.sparse hbk.cut).triple_covBy hfact
    have hz_eq : z = run reg c 2 := le_antisymm
      (le_of_not_gt fun hgt => hcov_yz.2 hc1_c2.1 hgt)
      (le_of_not_gt fun hlt => hc1_c2.2 hcov_yz.1 hlt)
    exact ⟨rfl, hz_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact hbk.triple

/-- Every `crestIter reg r (k + 1)` has `EmptyBelow` and is `Initial reg U` in any coherent
    exact-high ultrafilter limit separating `D` from `r`. -/
theorem crestIter_initial_in_limit (u : UnitLoss reg T r) (s : NextCut D r)
    (h : Coherent D U) (e : ExactHigh D U) (sep : ¬ SameComponent reg U D r) (k : ℕ) :
    (∀ n, Initial reg U (run reg (crestIter reg r (k + 1)) (n + 3))) ∧
    Initial reg U (crestIter reg r (k + 2)) := by
  set c := crestIter reg r (k + 1)
  have hbk := crestIter_block reg u s k
  have hrc2 : r ≤ run reg c 2 := (crestIter_ge reg r (k + 1)).trans (run_ge reg c 2)
  have hDc2 : D ≤ run reg c 2 := s.lt.le.trans hrc2
  have sep2 : ¬ SameComponent reg U D (run reg c 2) :=
    fun v => sep (v.convex reg h s.lt.le hrc2)
  have htail : ∀ n, Initial reg U (run reg c (n + 3)) := by
    intro n
    have hstep := hbk.two_loss.starts reg h e hDc2 sep2 n
    rwa [run_add] at hstep
  have hlim : Initial reg U (crestIter reg r (k + 2)) := by
    rw [crestIter_succ]
    intro b hb hsame
    obtain ⟨n, hn⟩ := before_crest hb
    have hb_lt : b < run reg c (n + 3) := by
      have h1 : run reg c n < run reg c (n + 3) :=
        (run_cov reg c n).1.trans ((run_cov reg c (n + 1)).1.trans (run_cov reg c (n + 2)).1)
      exact hn.trans_lt h1
    exact htail n b hb_lt (hsame.convex reg h hb_lt.le (run_lt_crest reg c (n + 3)).le)
  exact ⟨htail, hlim⟩

/-! ## Section 4: The `ω²`-limit `w := sup_k crestIter reg r k` -/

/-- Existence and exact characterization of the `ω²`-limit `w := sup_k crestIter reg r k`:
    it is an active cut `≤ P` with global descent `DescendsTo D r z w`, `¬UnitLoss reg T w`,
    `Pin w (stepUp reg w)`, `Fact [w, run reg w 1, run reg w 2] 1`, `¬EmptyBelow w`,
    and `Initial reg U w` in any coherent exact-high ultrafilter limit separating `D` from `r`. -/
theorem crestOmega_structure (u : UnitLoss reg T r) (s : NextCut D r) :
    ∃ w : Ω,
      (∀ k, crestIter reg r k < w) ∧
      (∀ z < w, ∃ k, z < crestIter reg r k) ∧
      w ≤ P ∧
      Cut w ∧
      (∀ z, DescendsTo D r z w) ∧
      Active w ∧
      ¬ UnitLoss reg T w ∧
      Pin w (stepUp reg w) ∧
      Fact [w, run reg w 1, run reg w 2] 1 ∧
      ¬ EmptyBelow w ∧
      (∀ (U : Ultrafilter (Ω → Ω)), Coherent D U → ExactHigh D U →
        ¬ SameComponent reg U D r → Initial reg U w) := by
  let S : Set Ω := {w | ∀ k, crestIter reg r k < w}
  have hS_ne : S.Nonempty := by
    refine ⟨P, fun k => ?_⟩
    cases k with
    | zero => exact u.bound reg (after_D_countable reg)
    | succ k' => exact (crestIter_block reg u s k').lt_P
  let w : Ω := WellFounded.min wellFounded_lt S hS_ne
  have hw_mem : w ∈ S := WellFounded.min_mem wellFounded_lt S hS_ne
  have hw_le : ∀ z ∈ S, w ≤ z := fun z hz =>
    le_of_not_gt (WellFounded.not_lt_min wellFounded_lt S hz)
  have hw_lt : ∀ k, crestIter reg r k < w := hw_mem
  have hw_cofinal : ∀ z < w, ∃ k, z < crestIter reg r k := by
    intro z hzw
    by_contra! hall
    have hzS : z ∈ S := fun k =>
      ((crestIter_strictMono reg r) (Nat.lt_succ_self k)).trans_le (hall (k + 1))
    exact hzw.not_ge (hw_le z hzS)
  have hw_le_P : w ≤ P := hw_le P (by
    intro k
    cases k with
    | zero => exact u.bound reg (after_D_countable reg)
    | succ k' => exact (crestIter_block reg u s k').lt_P)
  have hrw : r < w := hw_lt 0
  have hDw : D < w := s.lt.trans hrw
  -- `Cut w`:
  have hcut_w : Cut w := by
    rintro zs m hfact hm ⟨a, ha, haw⟩ b hb
    obtain ⟨k, hak⟩ := hw_cofinal a haw
    have hck : Cut (crestIter reg r (k + 1)) := (crestIter_block reg u s k).cut
    have hak1 : a < crestIter reg r (k + 1) :=
      hak.trans ((crestIter_strictMono reg r) (Nat.lt_succ_self k))
    exact (hck hfact hm ⟨a, ha, hak1⟩ b hb).trans (hw_lt (k + 1))
  -- `DescendsTo D r z w` for every `z`:
  have hdesc_w : ∀ z, DescendsTo D r z w := by
    intro z
    refine NextCut.descends_guarded reg s hrw.le fun q hrq hqw => ?_
    rcases hqw.eq_or_lt with rfl | hlt
    · refine Or.inl fun y hwy hyz t hrt htw => ?_
      obtain ⟨k, htk⟩ := hw_cofinal t htw
      have htk1 : t < crestIter reg r (k + 1) :=
        htk.trans ((crestIter_strictMono reg r) (Nat.lt_succ_self k))
      obtain ⟨j, hjk, hj1, hj2⟩ := mem_crestIter_block reg r k hrt htk1
      have hty : t < y := htw.trans hwy
      cases j with
      | zero =>
        rw [crestIter_zero] at hj1
        rw [crestIter_succ, crestIter_zero] at hj2
        exact Floor.guarded ((u.floor reg z).before_crest reg hj1 hj2) hty
      | succ j' =>
        have hrun2_lt_y : run reg (crestIter reg r (j' + 1)) 2 < y := by
          have h1 : run reg (crestIter reg r (j' + 1)) 2 < crestIter reg r (j' + 2) := by
            rw [crestIter_succ reg r (j' + 1)]; exact run_lt_crest reg _ 2
          exact h1.trans ((hw_lt (j' + 2)).trans hwy)
        exact block_guarded_floor reg u (crestIter_strong reg u s k).2
          (Nat.le_of_succ_le hjk) hj1 hj2 hty hrun2_lt_y
    · obtain ⟨k, hqk⟩ := hw_cofinal q hlt
      have hqk1 : q ≤ crestIter reg r (k + 1) :=
        (hqk.trans ((crestIter_strictMono reg r) (Nat.lt_succ_self k))).le
      exact Or.inr (crestIter_descends reg u s k hrq hqk1)
  -- No triple `[x, y, w]` with `r ≤ x`:
  have hno_triple_w : ∀ x y, r ≤ x → ¬ Fact [x, y, w] 1 := by
    intro x y hrx hfact
    have hxw : x < w := (triple_shape hfact).1.trans (triple_shape hfact).2
    obtain ⟨k, hxk⟩ := hw_cofinal x hxw
    have hxk1 : x < crestIter reg r (k + 1) :=
      hxk.trans ((crestIter_strictMono reg r) (Nat.lt_succ_self k))
    obtain ⟨j, hjk, hj1, hj2⟩ := mem_crestIter_block reg r k hrx hxk1
    rcases hj1.eq_or_lt with rfl | hlt
    · cases j with
      | zero =>
        rw [crestIter_zero] at hfact
        exact u.inactive reg s.lt ⟨y, (triple_shape hfact).1, (show Pin r y from ⟨w, hfact⟩).reach⟩
      | succ j' =>
        have hcut_j : Cut (crestIter reg r (j' + 1)) := (crestIter_block reg u s j').cut
        have hcov := (Cut.sparse hcut_j).triple_covBy hfact
        obtain ⟨m, hym⟩ := hw_cofinal y hcov.1
        exact hcov.2 hym (hw_lt m)
    · rw [crestIter_succ] at hj2
      obtain ⟨n, hn⟩ := before_crest hj2
      obtain ⟨q', hq'⟩ := run_limit reg hlt hn
      exact no_triple_succ hq' y w hfact
  -- `Active w`:
  have hact_w : Active w := by
    by_contra hno
    obtain ⟨F, _, hi, hv⟩ := inactive_high reg hDw hno
    -- Find `k` such that every `a ∈ F` satisfies `a < crestIter reg r (k + 1)`.
    have hF_bnd_all : ∀ G : Finset Ω, (∀ a ∈ G, a < w) →
        ∃ k, ∀ a ∈ G, a < crestIter reg r (k + 1) := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert a G _ ih =>
        intro hG
        obtain ⟨k1, hk1⟩ := ih (fun b hb => hG b (Finset.mem_insert_of_mem hb))
        obtain ⟨k2, hk2⟩ := hw_cofinal a (hG a (Finset.mem_insert_self _ _))
        refine ⟨max k1 k2, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hk2.trans ((crestIter_strictMono reg r) (Nat.lt_succ_of_le (le_max_right k1 k2)))
        · exact (hk1 b hb').trans_le ((crestIter_strictMono reg r).monotone
            (Nat.succ_le_succ (le_max_left k1 k2)))
    obtain ⟨k, hk⟩ := hF_bnd_all F hv.1
    apply hv.2 (crestIter reg r (k + 1)) (hw_lt (k + 1)) hk
    intro xs l hxs
    refine ⟨hxs.1, ?_⟩
    rcases lt_or_ge l xs.length with hl | hl
    · have hloD : ∀ a ∈ xs, D ≤ a := fun a ha => hi a (hxs.1 a ha)
      have hpiv := pivot_triple hxs.2 (by simp; omega) (c := w) List.getLast?_concat
      rw [List.getElem_append_left (by omega), List.getElem_append_left hl] at hpiv
      have hx0_lt_r : xs[0] < r := lt_of_not_ge fun hge => hno_triple_w _ _ hge hpiv
      have hlo_r : ∀ a ∈ xs, a < r := by
        have hcut_r := s.right hxs.2 (by simp; omega)
          ⟨xs[0], List.mem_append_left _ (List.getElem_mem _), hx0_lt_r⟩
        rwa [List.dropLast_concat] at hcut_r
      exact crestIter_descends reg u s k (crestIter_ge reg r (k + 1)) le_rfl w
        (hw_lt (k + 1)).le le_rfl xs l (fun a ha => ⟨hloD a ha, hlo_r a ha⟩) hxs.2
    · exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr
        (shape_smaller (fact_shape hxs.2) (fun a ha => hk a (hxs.1 a ha)))
  -- Consequences of `Active w` + `Cut w`:
  have hnot_loss_w : ¬ UnitLoss reg T w := fun hu => hu.inactive reg hDw hact_w
  have hpin_w : Pin w (stepUp reg w) := Cut.first_pin reg hcut_w hact_w
  have htriple_w : Fact [w, run reg w 1, run reg w 2] 1 := by
    have hfact := hpin_w.at_succ (cov_step reg (stepUp reg w))
    simpa only [run, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hfact
  -- `¬ EmptyBelow w`: every `b < w` has some `c_{k+1} > b` with triple below `w`.
  have hnot_empty_w : ¬ EmptyBelow w := by
    rintro ⟨b, hbw, hno⟩
    obtain ⟨k, hbk⟩ := hw_cofinal b hbw
    have hbk1 : b < crestIter reg r (k + 1) :=
      hbk.trans ((crestIter_strictMono reg r) (Nat.lt_succ_self k))
    have htr := (crestIter_block reg u s k).triple
    have hz_le : run reg (crestIter reg r (k + 1)) 2 ≤ w := by
      have h1 : run reg (crestIter reg r (k + 1)) 2 < crestIter reg r (k + 2) := by
        rw [crestIter_succ reg r (k + 1)]; exact run_lt_crest reg _ 2
      exact (h1.trans (hw_lt (k + 2))).le
    exact hno _ hbk1 _ _ hz_le htr
  -- `Initial reg U w` in any coherent exact-high ultrafilter limit separating `D` from `r`:
  have hinit_w : ∀ (U : Ultrafilter (Ω → Ω)), Coherent D U → ExactHigh D U →
      ¬ SameComponent reg U D r → Initial reg U w := by
    intro U hU eU sepU b hbw hsame
    obtain ⟨k, hbk⟩ := hw_cofinal b hbw
    have hbk2 : b < crestIter reg r (k + 2) :=
      hbk.trans ((crestIter_strictMono reg r) (by omega))
    have hinit_k2 := (crestIter_initial_in_limit reg u s hU eU sepU k).2
    exact hinit_k2 b hbk2 (hsame.convex reg hU hbk2.le (hw_lt (k + 2)).le)
  exact ⟨w, hw_lt, hw_cofinal, hw_le_P, hcut_w, hdesc_w, hact_w, hnot_loss_w,
    hpin_w, htriple_w, hnot_empty_w, hinit_w⟩

end LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart

#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.local_step_of_triple
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.local_two_of_triple
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.descendsTo_of_local
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.NextCut.transfer_guarded
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.NextCut.descends_guarded
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crest_guarded_floors
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestIter_strong
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestIter_block
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestIter_descends
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crest_crest_active
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestIter_triple_unique
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestIter_initial_in_limit
#print axioms LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart.crestOmega_structure
