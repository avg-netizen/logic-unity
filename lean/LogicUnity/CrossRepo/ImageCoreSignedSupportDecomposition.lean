import LogicUnity.CrossRepo.ImageCoreSupportReduction
import LogicUnity.CrossRepo.ImageCoreEscapeDichotomy

/-!
# Negative support, positive/negative `VaryingSupport` decomposition, 4-point cardinality laws, and raised reach-threshold collapse

Advances Active #2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side: `ImageCore`, `D = C` / `S_I = C_I`)
directly on top of `ImageCoreSupportReduction` and `ImageCoreEscapeDichotomy`:

1. **Negative support and exact pos/neg decomposition of `VaryingSupport`**:
   Defines `NegativeSupport d F x` and `SelfNegativeSupport d N` (dual to `PositiveSupport` and
   `SelfPositiveSupport`) and decomposes every `VaryingSupport d F` into `F = H ∪ N` with
   `SelfPositiveSupport d H` and `SelfNegativeSupport d N`.
2. **Sharp 4-point cardinality, escaping minimum, and top-band localization for `SelfNegativeSupport`**:
   Every nonempty `SelfNegativeSupport D N` satisfies `4 ≤ N.card`, has minimum element `m := N.min' ne`
   satisfying `EscapeAt D m`, `J ≤ E m`, `(crest reg)^[3] m ≤ E m`, `∃ b ∈ N, Fact [m, b, D] 1 ∧
   crest reg m < b ∧ crest reg (crest reg b) ≤ E m`, and (when `∀ x ∈ N, x < D`) forces finite
   positive stabilization `∃ n, positive reg n = D`, `posNext (posNext m) = D`, and top-band
   localization `positive reg k ≤ x` for all `x ∈ N` whenever `positive reg (k + 1) < D`.
3. **Sharp 4-point vs `crest reg J` dichotomy for `SelfPositiveSupport`**:
   Every nonempty `SelfPositiveSupport D H` either reaches `crest reg J ≤ H.max' ne` or has
   `4 ≤ H.card` with every `Holes D xs l` row in `H` satisfying `Suitable (xs ++ [D]) l` and
   `J ≤ xs[l]`.
4. **Positive-only `TerminalType` collapse and raised reach-threshold `D = C` reduction**:
   Under `∀ x ∈ F, ¬ EscapeAt D x` (e.g. proper limit `∀ n, positive reg n < D` or
   `E x < (crest reg)^[3] x`), `TerminalType F y = TerminalType F D` collapses to `Tests F D y`
   on a tail below `D`. Below `stepUp reg (crest reg J)`, every `VaryingSupport D F` is purely
   `SelfNegativeSupport D F`, raising the reach-threshold criterion for `D = C ↔ CofinalSignedCopy reg D`
   from `E a < J` to `E a < stepUp reg (crest reg J)` (in the absence of escaping heads).
-/

namespace LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreHighLossCompression ImageCoreCofinalLift
open ImageCoreSupportReduction ImageCoreEscapeDichotomy

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H N : Finset Ω} {f g h k : Ω → Ω}

/-! ## 1. `NegativeSupport`, `SelfNegativeSupport`, and exact `VaryingSupport` decomposition -/

def NegativeSupport (d : Ω) (F : Finset Ω) (x : Ω) : Prop :=
  ∃ xs l, (∀ y ∈ xs, y ∈ F) ∧ RecurringFailure d xs l ∧ x ∈ xs

def SelfNegativeSupport (d : Ω) (N : Finset Ω) : Prop :=
  ∀ x ∈ N, NegativeSupport d N x

theorem used_iff_pos_or_neg :
    Used d F x ↔ PositiveSupport d F x ∨ NegativeSupport d F x := by
  constructor
  · rintro ⟨xs, l, all, h | h, mem⟩
    · exact .inl ⟨xs, l, all, h, mem⟩
    · exact .inr ⟨xs, l, all, h, mem⟩
  · rintro (⟨xs, l, all, h, mem⟩ | ⟨xs, l, all, h, mem⟩)
    · exact ⟨xs, l, all, .inl h, mem⟩
    · exact ⟨xs, l, all, .inr h, mem⟩

theorem SelfNegativeSupport.varyingSupport (h : SelfNegativeSupport d N) :
    VaryingSupport d N := by
  intro x hx
  obtain ⟨xs, l, all, rf, mem⟩ := h x hx
  exact ⟨xs, l, all, .inr rf, mem⟩

theorem negative_support_self (d : Ω) (F : Finset Ω) :
    ∃ N ⊆ F, SelfNegativeSupport d N ∧ (∀ x, x ∈ N ↔ NegativeSupport d F x) ∧
      ∀ xs l, (∀ x ∈ xs, x ∈ F) → RecurringFailure d xs l → ∀ x ∈ xs, x ∈ N := by
  classical
  let N := F.filter (NegativeSupport d F)
  have keep : ∀ xs l, (∀ x ∈ xs, x ∈ F) → RecurringFailure d xs l → ∀ x ∈ xs, x ∈ N :=
    fun xs l k v x i => Finset.mem_filter.mpr ⟨k x i, xs, l, k, v, i⟩
  refine ⟨N, Finset.filter_subset _ _, ?_, ?_, keep⟩
  · intro x hx
    obtain ⟨xs, l, k, v, j⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨xs, l, keep xs l k v, v, j⟩
  · intro x
    refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨?_, hx⟩⟩
    obtain ⟨_, _, k, _, j⟩ := hx
    exact k _ j

theorem varyingSupport_decomp (h : VaryingSupport d F) :
    ∃ H N, H ⊆ F ∧ N ⊆ F ∧ H ∪ N = F ∧
      SelfPositiveSupport d H ∧ SelfNegativeSupport d N ∧
      (∀ xs l, (∀ x ∈ xs, x ∈ F) → Holes d xs l → ∀ x ∈ xs, x ∈ H) ∧
      (∀ xs l, (∀ x ∈ xs, x ∈ F) → RecurringFailure d xs l → ∀ x ∈ xs, x ∈ N) := by
  classical
  obtain ⟨H, hHF, hHself, hHiff, hHkeep⟩ := positive_support_self d F
  obtain ⟨N, hNF, hNself, hNiff, hNkeep⟩ := negative_support_self d F
  refine ⟨H, N, hHF, hNF, ?_, hHself, hNself, hHkeep, hNkeep⟩
  ext x
  simp only [Finset.mem_union, hHiff, hNiff]
  constructor
  · rintro (hx | hx)
    · exact hHF ((hHiff x).mpr hx)
    · exact hNF ((hNiff x).mpr hx)
  · intro hx
    exact used_iff_pos_or_neg.mp (h x hx)


/-! ## 2. Sharp 4-point cardinality, escaping minimum, and top-band localization for `SelfNegativeSupport` -/

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg
local notation "C" => leastCoreI reg

private theorem list_nodup_of_fact (h : Fact (xs ++ [d]) l) : xs.Nodup := by
  have hp : (xs ++ [d]).Pairwise (· < ·) := (fact_shape h).1
  have hxs : xs.Pairwise (· < ·) := (List.pairwise_append.mp hp).1
  exact hxs.imp (fun hlt => ne_of_lt hlt)

private theorem card_ge_four_of_suitable (hsub : ∀ x ∈ xs, x ∈ F)
    (hfact : Fact (xs ++ [d]) l) (hsuit : Suitable (xs ++ [d]) l) :
    4 ≤ F.card := by
  classical
  have hnodup : xs.Nodup := list_nodup_of_fact hfact
  have hlen : xs.length = 2 * l := by simpa using hsuit.1
  have hl : 2 ≤ l := hsuit.2
  have hsub' : xs.toFinset ⊆ F := fun x hx => hsub x (List.mem_toFinset.mp hx)
  have hcard : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnodup
  have hle : xs.toFinset.card ≤ F.card := Finset.card_le_card hsub'
  omega

theorem NegativeSupport.interval (h : NegativeSupport D F x) :
    ∃ a ∈ F, ∃ b ∈ F, EscapeAt D a ∧ J ≤ E a ∧ (crest reg)^[3] a ≤ E a ∧
      Fact [a, b, D] 1 ∧ crest reg a < b ∧ crest reg (crest reg b) ≤ E a ∧
      a ≤ x ∧ x < E a := by
  obtain ⟨xs, l, all, rf, mem⟩ := h
  have hlong := rf.long
  have hne : xs ≠ [] := by
    intro hempty
    rw [hempty] at hlong
    simp at hlong
  let a := xs.head hne
  have hd : xs.head? = some a := List.head?_eq_some_head hne
  have ha : a ∈ F := all a (List.head_mem hne)
  let b := xs[l]'hlong
  have hbidx : xs[l]? = some b := List.getElem?_eq_getElem hlong
  have hb : b ∈ F := all b (List.getElem_mem hlong)
  have hesc : EscapeAt D a := rf.escapes reg hd
  have htrip : (crest reg)^[3] a ≤ E a := recurringFailure_triple_crest reg rf hd
  have hpivot : Fact [a, b, D] 1 := recurring_pivot rf.1 hd hbidx
  have hgap : crest reg a < b := by
    have hmem_take : a ∈ xs.take l := by
      have h0 : 0 < l := by
        have := rf.suitable.2
        omega
      have htake0 : (xs.take l)[0]'(by simp; omega) = a := by
        simp [a, List.head_eq_getElem]
      rw [← htake0]
      exact List.getElem_mem _
    exact rf.left_gap reg hbidx hmem_take
  have hsec : crest reg (crest reg b) ≤ E a := rf.second_limit reg hd hbidx
  have hvar : Varies D xs l := .inr rf
  have hJ : J ≤ E a := (hvar.terminal reg hd).1
  obtain ⟨hax, hxE⟩ := hvar.interval reg hd mem
  exact ⟨a, ha, b, hb, hesc, hJ, htrip, hpivot, hgap, hsec, hax, hxE⟩

theorem SelfNegativeSupport.min_escape (h : SelfNegativeSupport D N) (ne : N.Nonempty) :
    ∃ b ∈ N, EscapeAt D (N.min' ne) ∧ J ≤ E (N.min' ne) ∧
      (crest reg)^[3] (N.min' ne) ≤ E (N.min' ne) ∧
      Fact [N.min' ne, b, D] 1 ∧ crest reg (N.min' ne) < b ∧
      crest reg (crest reg b) ≤ E (N.min' ne) := by
  obtain ⟨a, ha, b, hb, hesc, hJ, htrip, hpivot, hgap, hsec, ham, _⟩ :=
    (h _ (N.min'_mem ne)).interval reg
  have heq : a = N.min' ne := le_antisymm ham (N.min'_le a ha)
  subst heq
  exact ⟨b, hb, hesc, hJ, htrip, hpivot, hgap, hsec⟩

theorem SelfNegativeSupport.card_ge_four (h : SelfNegativeSupport D N) (ne : N.Nonempty) :
    4 ≤ N.card := by
  obtain ⟨xs, l, all, rf, _⟩ := h _ (N.min'_mem ne)
  obtain ⟨y, _, hfact⟩ := rf.1.first
  have hsuit : Suitable (xs ++ [y]) l := ⟨by simpa using rf.suitable.1, rf.suitable.2⟩
  exact card_ge_four_of_suitable all hfact hsuit

theorem SelfNegativeSupport.stabilizes_and_posNext_two (h : SelfNegativeSupport D N)
    (ne : N.Nonempty) (low : ∀ x ∈ N, x < D) :
    (∃ n, positive reg n = D) ∧ posNext (posNext (N.min' ne)) = D := by
  obtain ⟨_, _, hesc, _, _, _, _, _⟩ := h.min_escape reg ne
  have hlt : N.min' ne < D := low _ (N.min'_mem ne)
  exact ⟨escape_stabilizes reg hlt hesc, escapeAt_posNext_two_eq reg hlt hesc⟩

theorem SelfNegativeSupport.above_positive (h : SelfNegativeSupport D N) (ne : N.Nonempty)
    (hm : positive reg (m + 1) < D) :
    ∀ x ∈ N, positive reg m ≤ x := by
  obtain ⟨_, _, hesc, _, _, _, _, _⟩ := h.min_escape reg ne
  have hle : positive reg m ≤ N.min' ne := positive_le_of_escapeAt_one reg hesc hm
  exact fun x hx => hle.trans (N.min'_le x hx)

theorem selfNegativeSupport_empty_of_no_escape (h : SelfNegativeSupport D N)
    (no : ∀ x ∈ N, ¬ EscapeAt D x) : N = ∅ := by
  by_contra hne
  have ne : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨_, _, hesc, _, _, _, _, _⟩ := h.min_escape reg ne
  exact no _ (N.min'_mem ne) hesc

theorem selfNegativeSupport_empty_of_triple_crest_gt (h : SelfNegativeSupport D N)
    (gt : ∀ x ∈ N, E x < (crest reg)^[3] x) : N = ∅ :=
  selfNegativeSupport_empty_of_no_escape reg h (fun x hx hesc =>
    (gt x hx).not_ge (escapeAt_triple_crest reg hesc))

theorem selfNegativeSupport_empty_of_proper_limit (h : SelfNegativeSupport D N)
    (low : ∀ x ∈ N, x < D) (hlim : ∀ n, positive reg n < D) : N = ∅ := by
  by_contra hne
  have ne : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨⟨n, hn⟩, _⟩ := h.stabilizes_and_posNext_two reg ne low
  exact (hlim n).ne hn


/-! ## 3. Sharp 4-point vs `crest reg J` dichotomy for `SelfPositiveSupport` -/

theorem SelfPositiveSupport.card_ge_four_of_lt_crest (h : SelfPositiveSupport D H)
    (ne : H.Nonempty) (small : ∀ y ∈ H, y < crest reg J) :
    4 ≤ H.card := by
  obtain ⟨xs, l, all, hv, _⟩ := h _ (H.min'_mem ne)
  have hsuit : Suitable (xs ++ [D]) l := hv.suitable reg (fun y hy => small y (all y hy))
  exact card_ge_four_of_suitable all hv.1 hsuit

theorem SelfPositiveSupport.dichotomy (h : SelfPositiveSupport D H) (ne : H.Nonempty) :
    crest reg J ≤ H.max' ne ∨
      (4 ≤ H.card ∧
        ∀ xs l, (∀ y ∈ xs, y ∈ H) → (hv : Holes D xs l) →
          Suitable (xs ++ [D]) l ∧ J ≤ xs[l]'(hv.nontrivial reg)) := by
  by_cases hbig : crest reg J ≤ H.max' ne
  · exact .inl hbig
  · push Not at hbig
    have small : ∀ y ∈ H, y < crest reg J := fun y hy => (H.le_max' y hy).trans_lt hbig
    refine .inr ⟨SelfPositiveSupport.card_ge_four_of_lt_crest reg h ne small, fun xs l all hv => ?_⟩
    have hsuit : Suitable (xs ++ [D]) l := hv.suitable reg (fun y hy => small y (all y hy))
    exact ⟨hsuit, hv.suitable_pivot reg hsuit⟩

/-! ## 4. Positive-only `TerminalType` collapse and raised reach-threshold `D = C` reduction -/

private theorem no_recurringFailure_of_no_escape
    (no : ∀ x ∈ F, ¬ EscapeAt D x) (all : ∀ x ∈ xs, x ∈ F) (rf : RecurringFailure D xs l) :
    False := by
  have hlong := rf.long
  have hne : xs ≠ [] := by
    intro hempty
    rw [hempty] at hlong
    simp at hlong
  have hd : xs.head? = some (xs.head hne) := List.head?_eq_some_head hne
  exact no _ (all _ (List.head_mem hne)) (rf.escapes reg hd)

theorem terminalType_iff_tests_of_no_escape
    (no : ∀ x ∈ F, ¬ EscapeAt D x) (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ y, b < y → y < D →
      (TerminalType F y = TerminalType F D ↔ Tests F D y) := by
  obtain ⟨b₁, hb₁D, hpb₁, hv⟩ := varies_tail F pd
  obtain ⟨b₂, hb₂D, hpb₂, hh⟩ := holes_tail F pd
  refine ⟨max b₁ b₂, max_lt hb₁D hb₂D, le_max_of_le_left hpb₁, fun y hby hyD => ?_⟩
  have h1 : b₁ < y := (le_max_left b₁ b₂).trans_lt hby
  have h2 : b₂ < y := (le_max_right b₁ b₂).trans_lt hby
  rw [← hv y h1 hyD, ← hh y h2 hyD]
  constructor
  · intro h xs l all hole
    exact (h xs l all (.inl hole)).mpr hole.1
  · intro h xs l all var
    rcases var with hole | rf
    · exact ⟨fun _ => hole.1, fun _ => h xs l all hole⟩
    · exact (no_recurringFailure_of_no_escape reg no all rf).elim

theorem terminalType_iff_tests_of_proper_limit
    (low : ∀ x ∈ F, x < D) (hlim : ∀ n, positive reg n < D) (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ y, b < y → y < D →
      (TerminalType F y = TerminalType F D ↔ Tests F D y) :=
  terminalType_iff_tests_of_no_escape reg
    (fun x hx hesc => by
      obtain ⟨n, hn⟩ := escape_stabilizes reg (low x hx) hesc
      exact (hlim n).ne hn) pd

theorem terminalType_iff_tests_of_triple_crest_gt
    (gt : ∀ x ∈ F, E x < (crest reg)^[3] x) (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ y, b < y → y < D →
      (TerminalType F y = TerminalType F D ↔ Tests F D y) :=
  terminalType_iff_tests_of_no_escape reg
    (fun x hx hesc => (gt x hx).not_ge (escapeAt_triple_crest reg hesc)) pd

theorem varyingSupport_selfNegative_of_reachMax_lt_stepUp (h : VaryingSupport D F)
    (lt : ∀ x ∈ F, E x < stepUp reg (crest reg J)) :
    SelfNegativeSupport D F := by
  obtain ⟨H, N, hHF, hNF, hunion, hHself, hNself, _, _⟩ := varyingSupport_decomp h
  have hH : H = ∅ :=
    selfPositiveSupport_empty_of_reachMax_lt reg hHself (fun x hx => lt x (hHF hx))
  have hNF_eq : N = F := by
    rw [hH, Finset.empty_union] at hunion
    exact hunion
  exact hNF_eq ▸ hNself

theorem varyingSupport_empty_of_reachMax_lt_stepUp_and_no_escape (h : VaryingSupport D F)
    (lt : ∀ x ∈ F, E x < stepUp reg (crest reg J))
    (no : ∀ x ∈ F, ¬ EscapeAt D x) : F = ∅ :=
  selfNegativeSupport_empty_of_no_escape reg
    (varyingSupport_selfNegative_of_reachMax_lt_stepUp reg h lt) no

theorem terminalType_eventually_eq_of_reachMax_lt_stepUp_and_no_escape
    (lt : ∀ x ∈ F, E x < stepUp reg (crest reg J))
    (no : ∀ x ∈ F, ¬ EscapeAt D x) (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ y, b < y → y < D → TerminalType F y = TerminalType F D := by
  obtain ⟨S, hsub, hvar, hkeep⟩ := support_exists D F
  have hS : S = ∅ :=
    varyingSupport_empty_of_reachMax_lt_stepUp_and_no_escape reg hvar
      (fun x hx => lt x (hsub hx)) (fun x hx => no x (hsub hx))
  obtain ⟨b, hbD, hpb, htail⟩ := varies_tail F pd
  refine ⟨b, hbD, hpb, fun y hby hyD => (htail y hby hyD).mp ?_⟩
  intro xs l hall hvar_row
  have hne : xs ≠ [] := by
    have hlen := hvar_row.long reg
    intro hempty
    rw [hempty] at hlen
    simp at hlen
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
  have hxS : x ∈ S := hkeep xs l hall hvar_row x hx
  rw [hS] at hxS
  exact (Finset.notMem_empty x hxS).elim

theorem signed_eq_iff_cofinal_of_reachMax_lt_stepUp_and_no_escape
    (lt : ∀ a < D, E a < stepUp reg (crest reg J))
    (no : ∀ a < D, ¬ EscapeAt D a) :
    D = C ↔ CofinalSignedCopy reg D := by
  rw [signed_support_iff reg]
  constructor
  · intro h G hG p hpD
    obtain ⟨f, hc, hm⟩ := h ∅ G (by simp [VaryingSupport]) (by simp) hG p hpD
    exact ⟨f, hc, fun y hy => ⟨(hm y hy).1, (hm y hy).2.1⟩⟩
  · intro hcof F G hvar hlow hhigh p hpD
    have hF : F = ∅ :=
      varyingSupport_empty_of_reachMax_lt_stepUp_and_no_escape reg hvar
        (fun x hx => lt x (hlow x hx)) (fun x hx => no x (hlow x hx))
    subst hF
    obtain ⟨f, hc, hm⟩ := hcof G hhigh p hpD
    refine ⟨f, hc, fun y hy => ⟨(hm y hy).1, (hm y hy).2, ?_⟩⟩
    funext xs l
    apply propext
    constructor <;> rintro ⟨hall, hfact⟩
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega

theorem signed_eq_iff_cofinal_of_second_limit_ge_and_no_escape
    (ge : D ≤ stepUp reg (crest reg J))
    (no : ∀ a < D, ¬ EscapeAt D a) :
    D = C ↔ CofinalSignedCopy reg D :=
  signed_eq_iff_cofinal_of_reachMax_lt_stepUp_and_no_escape reg
    (fun _ ha => (reachMax_lt_D reg ha).trans_le ge) no

theorem signed_support_iff_selfNegative_of_reachMax_lt_stepUp
    (lt : ∀ a < D, E a < stepUp reg (crest reg J)) :
    D = C ↔
      ∀ N G : Finset Ω, SelfNegativeSupport D N → (∀ x ∈ N, x < D) → (∀ y ∈ G, D ≤ y) →
        ∀ p < D, ∃ f : Ω → Ω, Copy (botI reg) G f ∧
          ∀ y ∈ G, p < f y ∧ f y < D ∧ TerminalType N (f y) = TerminalType N D := by
  rw [signed_support_iff reg]
  constructor
  · intro h N G hneg hlow hhigh p hpD
    exact h N G hneg.varyingSupport hlow hhigh p hpD
  · intro h F G hvar hlow hhigh p hpD
    exact h F G
      (varyingSupport_selfNegative_of_reachMax_lt_stepUp reg hvar (fun x hx => lt x (hlow x hx)))
      hlow hhigh p hpD

theorem gap_selfNegative_of_reachMax_lt_stepUp_and_cofinal
    (lt : ∀ a < D, E a < stepUp reg (crest reg J))
    (hcof : CofinalSignedCopy reg D) (hne : D ≠ C) :
    ∃ N G : Finset Ω, ∃ ne : N.Nonempty,
      SelfNegativeSupport D N ∧ 4 ≤ N.card ∧ (∀ x ∈ N, x < D) ∧ (∀ y ∈ G, D ≤ y) ∧
      EscapeAt D (N.min' ne) ∧ (crest reg)^[3] (N.min' ne) ≤ E (N.min' ne) ∧
      (∃ n, positive reg n = D) ∧ posNext (posNext (N.min' ne)) = D ∧
      ∃ p < D, ¬ ∃ f : Ω → Ω, Copy (botI reg) G f ∧
        ∀ y ∈ G, p < f y ∧ f y < D ∧ TerminalType N (f y) = TerminalType N D := by
  have hnot := (signed_support_iff_selfNegative_of_reachMax_lt_stepUp reg lt).not.mp hne
  simp only [not_forall] at hnot
  obtain ⟨N, G, hneg, hlow, hhigh, p, hpD, hfail⟩ := hnot
  rcases N.eq_empty_or_nonempty with rfl | ne
  · exfalso
    obtain ⟨f, hc, hm⟩ := hcof G hhigh p hpD
    refine hfail ⟨f, hc, fun y hy => ⟨(hm y hy).1, (hm y hy).2, ?_⟩⟩
    funext xs l
    apply propext
    constructor <;> rintro ⟨hall, hfact⟩
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega
  · obtain ⟨_, _, hesc, _, htrip, _, _, _⟩ := hneg.min_escape reg ne
    obtain ⟨hstab, hpn2⟩ := hneg.stabilizes_and_posNext_two reg ne hlow
    exact ⟨N, G, ne, hneg, hneg.card_ge_four reg ne, hlow, hhigh, hesc, htrip, hstab, hpn2,
      p, hpD, hfail⟩

end LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition

#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.used_iff_pos_or_neg
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfNegativeSupport.varyingSupport
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.negative_support_self
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.varyingSupport_decomp
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.NegativeSupport.interval
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfNegativeSupport.min_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfNegativeSupport.card_ge_four
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfNegativeSupport.stabilizes_and_posNext_two
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfNegativeSupport.above_positive
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.selfNegativeSupport_empty_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.selfNegativeSupport_empty_of_triple_crest_gt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.selfNegativeSupport_empty_of_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfPositiveSupport.card_ge_four_of_lt_crest
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.SelfPositiveSupport.dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.terminalType_iff_tests_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.terminalType_iff_tests_of_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.terminalType_iff_tests_of_triple_crest_gt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.varyingSupport_selfNegative_of_reachMax_lt_stepUp
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.varyingSupport_empty_of_reachMax_lt_stepUp_and_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.terminalType_eventually_eq_of_reachMax_lt_stepUp_and_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.signed_eq_iff_cofinal_of_reachMax_lt_stepUp_and_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.signed_eq_iff_cofinal_of_second_limit_ge_and_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.signed_support_iff_selfNegative_of_reachMax_lt_stepUp
#print axioms LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition.gap_selfNegative_of_reachMax_lt_stepUp_and_cofinal
