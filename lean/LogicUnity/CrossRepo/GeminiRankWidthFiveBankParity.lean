import LogicUnity.CrossRepo.DotRankWidthCompressionBank
import LogicUnity.CrossRepo.RankWidthSeed

/-!
# Width-5 Bank Replay, Necessary Width Spikes, and Raw Width/Parity Dynamics

This module establishes two clusters of unconditional results for **RANK (W)**
at the threshold width `W = 5`:

1. **Exact width and length-parity dynamics on raw operations**:
   - `dropLast`, `copied`, `Estep`, `Eiter`, and `E` preserve every row-width
     bound `Bounded n` (for `3 ≤ n`) as well as the parity predicate
     `NoEvenGeSix P := ∀ r ∈ P, r.1.length ≤ 5 ∨ r.1.length % 2 = 1`.
   - Conversely, `comp p i T` on any suitable row `s` with `T ≠ []` necessarily
     introduces an even-length row of length `s.length + 1 ≥ 6` (for `r = 0`)
     and terminates with an odd-length row of length `s.length + 2 * T.length ≥ 7`.
   - Hence `fullcomp` (inside `M`) is the unique raw operation that can increase
     row width above `5` or break `NoEvenGeSix`. In particular, `NoEvenGeSix` is
     **not** cone-invariant under `M`, as witnessed explicitly by
     `RankWidth.seed` (width `5`, valid, stable), whose single `M` child
     `RankWidth.first` contains `nodeRow 4 5` of even length `6`.

2. **Lowering Dot's width-6 bank/compression spike constructions to width 5**:
   - Replacing the length-6 driver `drive x = ([3, 4, x, x+1, x+2, x+3], 2)` in
     `DotRankWidthCompressionBank` with the length-5 driver
     `drive5 x := ([4, x, x+1, x+2, x+3], 2)` yields a valid, stable tape
     `input5 n D` of width `≤ 5` (whenever `Bounded 5 D`) whose `copied` output
     and `M` child are **literally identical** to `DotRankWidthCompressionBank.input n D`.
   - Consequently, `HasRankRaw (input5 n D) a ↔ HasRankRaw (input n D) a`
     unconditionally for every `Bank n D`, and all four width-6 spike theorems
     (`unbounded_one_move`, `unbounded_live`, `necessary_spike`, and
     `actual_bank_replay`) drop unconditionally from width `6` to width `5`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity

open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open DotRankWidthUpperLive (rail headTape pre pre_len pre_valid pre_stable pre_prefix Bounded bridge wake)
open DotRankWidthCompressionBank (Bank ready b before input child wide registerMove
  ready_len before_len before_valid before_stable copy_input input_tag move)
open DotRankWidthCompressionNecessary (width_necessary)
open DotRankWidthCompressionLiveBound (liveExternal)
open DotRankWidthCompressionInternal (imageRow)

/-! ## Section 1: Exact Width and Parity Dynamics on Raw Operations -/

/-- No row has even length ≥ 6 (equivalently, every row has length ≤ 5 or odd length). -/
def NoEvenGeSix (P : Pat) : Prop :=
  ∀ r ∈ P, r.1.length ≤ 5 ∨ r.1.length % 2 = 1

theorem bounded_five_imp_noEvenGeSix {P : Pat} (h : Bounded 5 P) : NoEvenGeSix P :=
  fun r hr => Or.inl (h r hr)

private theorem optMap_mem_iff {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases h
    intro y hy
    cases hy
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some ys0 =>
        simp [hx, hxs] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy0
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨x', hx', hfx'⟩ := ih hxs y hy0
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem optMap_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some ys0 =>
        simp [hx, hxs] at h
        subst h
        simp [ih hxs]

/-- `ap` preserves row length whenever it succeeds. -/
theorem ap_length_eq {s t u : Row} {l : ℕ} (h : ap s t l = some u) :
    u.length = s.length := by
  unfold ap at h
  split at h
  · contradiction
  · exact optMap_length h

/-- Any row-length property `Φ : ℕ → Prop` satisfied by all rows of `P` is preserved by `dropLast`. -/
theorem dropLast_preserves_rowLen {Φ : ℕ → Prop} {P : Pat}
    (h : ∀ r ∈ P, Φ r.1.length) : ∀ r ∈ P.dropLast, Φ r.1.length :=
  fun r hr => h r (List.dropLast_subset P hr)

/-- Any row-length property `Φ : ℕ → Prop` satisfied by all rows of `P` is preserved by `copied`. -/
theorem copied_preserves_rowLen {Φ : ℕ → Prop} {P Q : Pat}
    (h : ∀ r ∈ P, Φ r.1.length) (hc : copied P = some Q) :
    ∀ r ∈ Q, Φ r.1.length := by
  unfold copied at hc
  split at hc
  · contradiction
  · cases hlast : P.getLast? with
    | none => simp [hlast] at hc
    | some tl =>
      rcases tl with ⟨t, l⟩
      simp only [hlast] at hc
      unfold copiedWith at hc
      split at hc
      · contradiction
      · obtain ⟨ys, hopt, hQ⟩ := Option.map_eq_some_iff.mp hc
        subst hQ
        intro r hr
        rcases List.mem_append.mp hr with hr1 | hr2
        · exact h r (List.dropLast_subset P hr1)
        · obtain ⟨x, hx, hfx⟩ := optMap_mem_iff hopt r hr2
          obtain ⟨u, hap, rfl⟩ := Option.map_eq_some_iff.mp hfx
          have hxP : x ∈ P := List.mem_of_mem_drop (List.mem_of_mem_take hx)
          simpa [ap_length_eq hap] using h x hxP

theorem dropLast_bounded {n : ℕ} {P : Pat} (h : Bounded n P) : Bounded n P.dropLast :=
  dropLast_preserves_rowLen (Φ := fun k => k ≤ n) h

theorem copied_bounded {n : ℕ} {P Q : Pat} (h : Bounded n P) (hc : copied P = some Q) :
    Bounded n Q :=
  copied_preserves_rowLen (Φ := fun k => k ≤ n) h hc

theorem copied_noEvenGeSix {P Q : Pat} (h : NoEvenGeSix P) (hc : copied P = some Q) :
    NoEvenGeSix Q :=
  copied_preserves_rowLen (Φ := fun k => k ≤ 5 ∨ k % 2 = 1) h hc

theorem Estep_bounded {n a : ℕ} {P Q : Pat} (hn : 3 ≤ n) (h : Bounded n P)
    (he : Estep a P = some Q) : Bounded n Q := by
  apply copied_bounded _ he
  intro r hr
  rcases List.mem_append.mp hr with hrP | hrNew
  · exact h r hrP
  · obtain rfl := List.mem_singleton.mp hrNew
    simpa using hn

theorem Estep_noEvenGeSix {a : ℕ} {P Q : Pat} (h : NoEvenGeSix P)
    (he : Estep a P = some Q) : NoEvenGeSix Q := by
  apply copied_noEvenGeSix _ he
  intro r hr
  rcases List.mem_append.mp hr with hrP | hrNew
  · exact h r hrP
  · obtain rfl := List.mem_singleton.mp hrNew
    exact Or.inl (by simp)

theorem Eiter_bounded {n a m : ℕ} {P Q : Pat} (hn : 3 ≤ n) (h : Bounded n P)
    (he : Eiter a m P = some Q) : Bounded n Q := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter, Option.some.injEq] at he
    exact he ▸ h
  | succ m ih =>
    simp only [Eiter] at he
    cases hstep : Estep a P with
    | none => simp [hstep] at he
    | some P' =>
      simp only [hstep, Option.bind_some] at he
      exact ih (Estep_bounded hn h hstep) he

theorem Eiter_noEvenGeSix {a m : ℕ} {P Q : Pat} (h : NoEvenGeSix P)
    (he : Eiter a m P = some Q) : NoEvenGeSix Q := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter, Option.some.injEq] at he
    exact he ▸ h
  | succ m ih =>
    simp only [Eiter] at he
    cases hstep : Estep a P with
    | none => simp [hstep] at he
    | some P' =>
      simp only [hstep, Option.bind_some] at he
      exact ih (Estep_noEvenGeSix h hstep) he

theorem E_bounded {n m : ℕ} {P Q : Pat} (hn : 3 ≤ n) (h : Bounded n P)
    (he : E P m = some Q) : Bounded n Q := by
  unfold E at he
  cases hlast : P.getLast? with
  | none => simp [hlast] at he
  | some tl =>
    simp only [hlast] at he
    exact Eiter_bounded hn (dropLast_bounded h) he

theorem E_noEvenGeSix {m : ℕ} {P Q : Pat} (h : NoEvenGeSix P)
    (he : E P m = some Q) : NoEvenGeSix Q := by
  unfold E at he
  cases hlast : P.getLast? with
  | none => simp [hlast] at he
  | some tl =>
    simp only [hlast] at he
    exact Eiter_noEvenGeSix (dropLast_preserves_rowLen (Φ := fun k => k ≤ 5 ∨ k % 2 = 1) h) he

/-- Exact length and parity law for `comp p i T`: whenever `p[i-1]? = some (s, l)` with
`suitable s = true`, `l < s.length`, and `T ≠ []`, `comp p i T` necessarily produces:
1. an intermediate row (`r = 0`) of **even** length `s.length + 1 ≥ 6`, and
2. a terminal completion row of **odd** length `s.length + 2 * T.length ≥ 7`.
In particular, `¬ NoEvenGeSix (comp p i T)` and `¬ Bounded 5 (comp p i T)`. -/
theorem comp_introduces_even_and_odd {p : Pat} {i : ℕ} {T : List ℕ} {s : Row} {l : ℕ}
    (hp : p[i - 1]? = some (s, l))
    (hs : suitable s = true)
    (hl : l < s.length)
    (hT : T ≠ []) :
    (∃ r ∈ comp p i T, r.1.length = s.length + 1 ∧ 6 ≤ r.1.length ∧ r.1.length % 2 = 0) ∧
    (∃ r ∈ comp p i T, r.1.length = s.length + 2 * T.length ∧ 7 ≤ r.1.length ∧ r.1.length % 2 = 1) := by
  have hs_props : 3 < s.length ∧ s.length % 2 = 1 := by
    simpa [suitable, Bool.and_eq_true, decide_eq_true_eq] using hs
  have hS_len : (T.insertionSort (· ≤ ·)).length = T.length :=
    (List.perm_insertionSort ..).length_eq
  have hu_pos : 0 < (T.insertionSort (· ≤ ·)).length := by
    rw [hS_len]
    exact List.length_pos_of_ne_nil hT
  have hu_ne : (T.insertionSort (· ≤ ·)).length ≠ 0 := Nat.ne_of_gt hu_pos
  have hdrop : (s.drop l).dropLast.length = s.length - l - 1 := by
    simp [List.length_dropLast, List.length_drop]
  constructor
  · let r0 : Row × ℕ :=
      (s.take l ++ (T.insertionSort (· ≤ ·)).take 1 ++ (s.drop l).dropLast ++ List.range' (i + 1) 1,
        l + 0 + 1)
    refine ⟨r0, ?_, ?_, ?_, ?_⟩
    · unfold comp
      dsimp only
      rw [if_neg hu_ne, hp]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr hu_pos, rfl⟩
    · simp only [r0, List.length_append, List.length_take, List.length_range', hdrop]
      omega
    · simp only [r0, List.length_append, List.length_take, List.length_range', hdrop]
      omega
    · simp only [r0, List.length_append, List.length_take, List.length_range', hdrop]
      omega
  · let rLast : Row × ℕ :=
      (s.take l ++ T.insertionSort (· ≤ ·) ++ (s.drop l).dropLast ++
        List.range' (i + 1) ((T.insertionSort (· ≤ ·)).length + 1),
        l + (T.insertionSort (· ≤ ·)).length)
    refine ⟨rLast, ?_, ?_, ?_, ?_⟩
    · unfold comp
      dsimp only
      rw [if_neg hu_ne, hp]
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_singleton_self _
    · simp only [rLast, List.length_append, List.length_take, List.length_range', hdrop, hS_len]
      omega
    · simp only [rLast, List.length_append, List.length_take, List.length_range', hdrop, hS_len]
      omega
    · simp only [rLast, List.length_append, List.length_take, List.length_range', hdrop, hS_len]
      omega

theorem comp_breaks_noEvenGeSix {p : Pat} {i : ℕ} {T : List ℕ} {s : Row} {l : ℕ}
    (hp : p[i - 1]? = some (s, l))
    (hs : suitable s = true)
    (hl : l < s.length)
    (hT : T ≠ []) :
    ¬ NoEvenGeSix (comp p i T) := by
  intro hno
  obtain ⟨⟨r, hr, _, h6, heven⟩, _⟩ := comp_introduces_even_and_odd hp hs hl hT
  rcases hno r hr with h5 | hodd <;> omega

/-- Explicit refutation of `NoEvenGeSix` (and `Bounded 5`) cone-invariance under `M`:
`RankWidth.seed` is valid, stable, of width 5 (hence `NoEvenGeSix`), and steps in
one `M` move to `RankWidth.first`, which contains `nodeRow 4 5` of even length 6. -/
theorem seed_refutes_noEvenGeSix_invariance :
    Valid RankWidth.seed ∧ Stable RankWidth.seed ∧
      Bounded 5 RankWidth.seed ∧ NoEvenGeSix RankWidth.seed ∧
      case RankWidth.seed = .M ∧ M RankWidth.seed = some RankWidth.first ∧
      ¬ NoEvenGeSix RankWidth.first := by
  refine ⟨RankWidth.seed_valid, RankWidth.seed_stable, RankWidth.seed_width,
    bounded_five_imp_noEvenGeSix RankWidth.seed_width,
    RankWidth.seed_steps.1, RankWidth.seed_steps.2.1, ?_⟩
  intro hno
  have hmem : nodeRow 4 5 ∈ RankWidth.first := by
    simp [RankWidth.first]
  rcases hno (nodeRow 4 5) hmem with h5 | hodd
  · revert h5; decide
  · revert hodd; decide

/-! ## Section 2: Width-5 Driver `drive5` and Lowering Dot's Bank/Spike Constructions to Width 5 -/

/-- Width-5 replacement for `DotRankWidthUpperLive.drive x = ([3, 4, x, x+1, x+2, x+3], 2)`. -/
def drive5 (x : ℕ) : Row × ℕ := ([4, x, x + 1, x + 2, x + 3], 2)

/-- Width-5 bank input tape: identical prefix `before n D`, with `drive5` in place of `drive`. -/
def input5 (n : ℕ) (D : Pat) : Pat := before n D ++ [drive5 (b n D)]

/-- `pre n` already has width at most `5` (not just `6`). -/
theorem pre_width_five (n : ℕ) : Bounded 5 (pre n) := by
  induction n with
  | zero =>
    unfold Bounded
    decide
  | succ n ih =>
    intro r hr
    rcases List.mem_append.mp hr with hrPre | hrRail
    · exact ih r hrPre
    · obtain rfl := List.mem_singleton.mp hrRail
      simp [rail]

theorem input5_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (input5 n D) := by
  apply valid_snoc (before_valid K)
  refine ⟨?_, by simp [drive5], ?_, ?_, by simp [drive5, StepAllowed]⟩
  · simp [drive5, Increasing, List.pairwise_cons, b]; omega
  · simp [drive5, fromEnd, before_len]
  · simp [drive5, fromEnd, before_len]

private theorem before_pred_local {n : ℕ} {D Q : Pat} (K : before n D <+: Q) :
    predecessor Q (b n D + 1) = 4 + n := by
  have F : b n D + 1 - 1 < (before n D).length := by rw [before_len]; omega
  obtain ⟨Z, E⟩ := K
  unfold predecessor
  rw [← E, List.getD_append _ _ _ _ F,
    show b n D + 1 - 1 = (ready n D ++ [bridge (b n D)]).length by simp [b, ready_len]; omega]
  simp [before, rail, fromEnd, b]

/-- Even though `drive5` has odd length `5` (`suitable = true`), its predecessor chain
from `b n D + 1` drops immediately to `4 + n < b n D = lo`, so `inserted = []` and
`input5 n D` is strictly `Stable`. -/
theorem input5_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (input5 n D) := by
  intro T r hr hs
  rcases List.mem_append.mp hr with hrBefore | hrLast
  · simpa only [input5, List.append_assoc] using
      before_stable K ([drive5 (b n D)] ++ T) r hrBefore hs
  · obtain rfl := List.mem_singleton.mp hrLast
    let Q := input5 n D ++ T
    have hpre : before n D <+: Q :=
      (List.prefix_append (before n D) [drive5 (b n D)]).trans (List.prefix_append ..)
    have hpred : predecessor Q (b n D + 1) = 4 + n := before_pred_local hpre
    have hb_pos : 0 < b n D := by unfold b; omega
    have hlt : ¬ b n D < 4 + n := by unfold b; omega
    have hstep2 : chainXs Q (b n D) (b n D) (4 + n) = [4 + n] := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb_pos) with ⟨k, hk⟩
      conv_lhs => arg 3; rw [hk]
      change (if b n D < 4 + n then (4 + n) :: chainXs Q (b n D) k (predecessor Q (4 + n)) else [4 + n]) = _
      rw [if_neg hlt]
    change ((chainXs Q (b n D) (b n D + 1) (b n D + 1)).drop 1).dropLast = []
    have hstep1 : chainXs Q (b n D) (b n D + 1) (b n D + 1) = [b n D + 1, 4 + n] := by
      change (if b n D < b n D + 1 then (b n D + 1) :: chainXs Q (b n D) (b n D) (predecessor Q (b n D + 1)) else [b n D + 1]) = _
      rw [if_pos (by omega), hpred, hstep2]
    rw [hstep1]
    rfl

theorem input5_width {n : ℕ} {D : Pat} (N : Bounded 5 D) : Bounded 5 (input5 n D) := by
  intro t M
  simp only [input5, before, ready, List.mem_append, List.mem_singleton] at M
  rcases M with (((M | M) | rfl) | rfl) | rfl
  · exact pre_width_five n _ M
  · exact N _ M
  · simp [bridge]
  · simp [rail]
  · simp [drive5]

/-- `input5 n D` produces the exact same `copied` tape as `DotRankWidthCompressionBank.input n D`. -/
theorem copy_input5 (n : ℕ) (D : Pat) :
    copied (input5 n D) = some (before n D ++ [wake (b n D)]) := by
  have G : 5 ≤ b n D := by unfold b; omega
  have L := before_len n D
  rw [input5, copied_concat (by omega)]
  have E : ((drive5 (b n D)).1, (drive5 (b n D)).2) = drive5 (b n D) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((drive5 (b n D)).1.length < (drive5 (b n D)).2 + 2 ∨
      fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 2) < 1) := by
    simp [drive5, fromEnd]; omega
  rw [if_neg N]
  have X : fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 2) = b n D := rfl
  have Y : fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 1) = b n D + 1 := rfl
  rw [X, Y, show b n D + 1 - b n D = 1 by omega]
  change (optMap (fun r : Row × ℕ => (ap r.1 (drive5 (b n D)).1 2).map (fun z => (z, r.2)))
    (((before n D ++ [drive5 (b n D)]).drop (b n D - 1)).take 1)).map
      (fun z => (before n D ++ [drive5 (b n D)]).dropLast ++ z) = _
  have K : ((before n D ++ [drive5 (b n D)]).drop (b n D - 1)).take 1 = [bridge (b n D)] := by
    rw [show b n D - 1 = (ready n D).length by rw [ready_len]]
    simp [before, List.append_assoc]
  rw [K, List.dropLast_concat]
  simp (disch := omega) [drive5, ap, fromEnd, optMap, apEntry, bridge, wake,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show b n D ≠ 0 by omega,
    show 4 < b n D by omega,
    show ¬ b n D < 4 by omega,
    show ¬ b n D + 1 < 4 by omega,
    show ¬ b n D + 1 < b n D by omega]
  omega

theorem input5_tag (n : ℕ) (D : Pat) : case (input5 n D) = .M := by
  have L := before_len n D
  unfold case
  have A : (input5 n D).length ≠ 2 := by simp [input5, before_len, b]
  rw [if_neg A, copy_input5 n D, if_neg (by simp), input5,
    kind_concat (by rw [before_len]; unfold b; omega)]
  simp [drive5]

/-- `input5 n D` has the exact same `M` child as `DotRankWidthCompressionBank.input n D`. -/
theorem move5 {n : ℕ} {D : Pat} (K : Bank n D) :
    M (input5 n D) = some (child n D) := by
  have hc : copied (input5 n D) = copied (input n D) :=
    (copy_input5 n D).trans (copy_input n D).symm
  have hm : M (input5 n D) = M (input n D) := by
    unfold M
    rw [hc]
  exact hm.trans (move K)

private theorem hasRankRaw_M_iff {p q : Pat} {a : Ordinal.{0}}
    (hc : case p = .M) (hm : M p = some q) :
    HasRankRaw p a ↔ HasRankRaw q a := by
  constructor
  · intro h
    cases h with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans _ hm' hq =>
      have e : q = _ := Option.some.inj (hm.symm.trans hm')
      exact e ▸ hq
  · intro hq
    exact HasRankRaw.trans hc hm hq

/-- Unconditional exact rank equivalence between the width-5 driver `input5 n D`
and Dot's width-6 driver `input n D` for every `Bank n D`. -/
theorem input5_rank_iff {n : ℕ} {D : Pat} (K : Bank n D) (a : Ordinal.{0}) :
    HasRankRaw (input5 n D) a ↔ HasRankRaw (input n D) a :=
  (hasRankRaw_M_iff (input5_tag n D) (move5 K)).trans
    (hasRankRaw_M_iff (input_tag n D) (move K)).symm

/-! ## Section 3: Lowering the Unbounded Width, Live-Name, Necessary-Spike, and Bank-Replay Theorems to Width 5 -/

private theorem emptyBank (n : ℕ) : Bank n [] where
  valid := by simpa using pre_valid n
  stable := by simpa using pre_stable n
  support := by intro s hs; cases hs

private theorem genBank (n : ℕ) : Bank n (DotRankWidthCompressionGenerated.bank n) where
  valid := DotRankWidthCompressionGenerated.ready_valid n
  stable := DotRankWidthCompressionGenerated.ready_stable n
  support := by
    intro s hs x hx _
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    simp only [DotRankWidthCompressionGenerated.bankRow, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> right <;> right <;> omega

private theorem genBank_bounded_five (n : ℕ) :
    Bounded 5 (DotRankWidthCompressionGenerated.bank n) := by
  intro r hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  simp [DotRankWidthCompressionGenerated.bankRow]

private theorem genBank_b (n : ℕ) :
    b n (DotRankWidthCompressionGenerated.bank n) = DotRankWidthCompressionGenerated.b n := by
  simp [b, DotRankWidthCompressionGenerated.b]
  omega

private theorem genBank_before (n : ℕ) :
    before n (DotRankWidthCompressionGenerated.bank n) = DotRankWidthCompressionGenerated.before n := by
  simp only [before, DotRankWidthCompressionGenerated.before, ready,
    DotRankWidthCompressionGenerated.ready, genBank_b]

private theorem genBank_child (n : ℕ) :
    child n (DotRankWidthCompressionGenerated.bank n) = DotRankWidthCompressionGenerated.child n := by
  simp only [child, DotRankWidthCompressionGenerated.child,
    DotRankWidthCompressionBank.req, DotRankWidthCompressionGenerated.req,
    genBank_before, genBank_b]

/-- Width-5 version of `DotRankWidthUpperLive.unbounded_one_move`:
even starting from valid, stable tapes of **width at most 5**, a single raw `M` move
produces rows of arbitrarily large width (`7 + 2 * w`). -/
theorem unbounded_one_move_five (w : ℕ) :
    ∃ P Q, Valid P ∧ Stable P ∧ Bounded 5 P ∧ case P = .M ∧
      M P = some Q ∧ ∃ r ∈ Q, w < r.1.length := by
  have K := emptyBank w
  refine ⟨input5 w [], child w [], input5_valid K, input5_stable K,
    input5_width (by intro r hr; cases hr), input5_tag w [], move5 K, ?_⟩
  obtain ⟨Z, hZ⟩ := DotRankWidthCompressionBank.child_last w []
  refine ⟨wide w [], ?_, ?_⟩
  · rw [hZ]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp [wide]; omega

/-- Width-5 version of `DotRankWidthCompressionGenerated.unbounded_live`:
the number of live external registers needed by the next literal copy grows without bound
in one `M` move from a valid, stable tape of **width at most 5**. -/
theorem unbounded_live_five (w : ℕ) :
    ∃ P Q D r, Valid P ∧ Stable P ∧ Bounded 5 P ∧ case P = .M ∧ M P = some Q ∧
      Q = D ++ [r] ∧ w < (liveExternal D r).toFinset.card ∧
      (∃ T, copied Q = some T) := by
  let n := w + 1
  have K := genBank n
  obtain ⟨D, hD⟩ := DotRankWidthCompressionGenerated.child_last n
  have hM : M (input5 n (DotRankWidthCompressionGenerated.bank n)) =
      some (DotRankWidthCompressionGenerated.child n) := by
    rw [← genBank_child n]
    exact move5 K
  exact ⟨input5 n (DotRankWidthCompressionGenerated.bank n),
    DotRankWidthCompressionGenerated.child n,
    D, DotRankWidthCompressionGenerated.wide n,
    input5_valid K, input5_stable K,
    input5_width (genBank_bounded_five n),
    input5_tag n _, hM, hD,
    lt_of_lt_of_le (Nat.lt_succ_self _) (DotRankWidthCompressionGenerated.live_spike hD),
    DotRankWidthCompressionGenerated.wide_copyable_succ w⟩

/-- Width-5 version of `DotRankWidthCompressionGenerated.necessary_spike`:
given any width threshold `w`, an initially **width-5** valid, stable tape reaches in one `M`
move a copied call for which *every* same-cut, same-copy replacement exceeds width `w`. -/
theorem necessary_spike_five (w : ℕ) :
    ∃ P D r T, Valid P ∧ Stable P ∧ Bounded 5 P ∧ case P = .M ∧
      M P = some (D ++ [r]) ∧ copied (D ++ [r]) = some T ∧
      ∀ s, RowAt (D.length + 1) s → cutLo s = cutLo r → cutHi s = cutHi r →
        copied (D ++ [s]) = some T → w < s.1.length := by
  obtain ⟨P, Q, D, r, VP, SP, W, Kc, hM, hE, hL, ⟨T, hC⟩⟩ := unbounded_live_five w
  subst Q
  have V := M_valid VP hM
  have A : RowAt (D.length + 1) r := by simpa using V.rows D.length (by simp)
  have B : 2 ≤ D.length := by
    have H := V.base_len
    simp only [List.length_append, List.length_singleton] at H
    by_contra! H'
    have Z : (D ++ [r]).length = 2 := by simp; omega
    simp only [copied, Z] at hC
    contradiction
  refine ⟨P, D, r, T, VP, SP, W, Kc, hM, hC, ?_⟩
  intro s S X Y C'
  have U := width_necessary B A S X Y hC C'
  omega

/-- Width-5 version of `DotRankWidthCompressionBank.actual_bank_replay`:
starting from a valid, stable tape `input5 (n + 1) D` of **width at most 5**
(for any width-5 donor bank `Bank (n + 1) D`), one `M` move generates the wide caller
`wide (n + 1) D` whose next literal copy replays `D` verbatim with the exact
`registerMove (n + 1) D` register action. -/
theorem actual_bank_replay_five {n : ℕ} {D : Pat} (K : Bank (n + 1) D) (N : Bounded 5 D) :
    Valid (input5 (n + 1) D) ∧ Stable (input5 (n + 1) D) ∧ Bounded 5 (input5 (n + 1) D) ∧
      case (input5 (n + 1) D) = .M ∧ M (input5 (n + 1) D) = some (child (n + 1) D) ∧
      ∃ Z Q, child (n + 1) D = Z ++ [wide (n + 1) D] ∧ copied (child (n + 1) D) = some Q ∧
        Q = Z ++ [imageRow (wide (n + 1) D) (rail (4 + n) (5 + n))] ++
          D.map (fun s => (s.1.map (registerMove (n + 1) D), s.2)) ++
          [imageRow (wide (n + 1) D) (bridge (b (n + 1) D))] :=
  ⟨input5_valid K, input5_stable K, input5_width N,
    input5_tag (n + 1) D, move5 K,
    DotRankWidthCompressionBank.actual_bank_replay K⟩

end LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity

#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.ap_length_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copied_bounded
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copied_noEvenGeSix
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.E_bounded
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.E_noEvenGeSix
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.comp_introduces_even_and_odd
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.comp_breaks_noEvenGeSix
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.seed_refutes_noEvenGeSix_invariance
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.pre_width_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_valid
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_stable
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_width
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copy_input5
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.move5
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_rank_iff
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.unbounded_one_move_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.unbounded_live_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.necessary_spike_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.actual_bank_replay_five
