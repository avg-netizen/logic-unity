import LogicUnity.CrossRepo.RawValidCallOrder

/-!
# Active-Completion Rank-Zero Collapse Laws (`NoMid` and `NoSuccRow`)

For RANK (W) (Active 2, components 4, 6, 8), we prove two general,
unconditional rank-zero collapse laws that remain valid in the presence of
arbitrarily wide rows, arbitrarily many suitable (odd length `≥ 5`) rows,
limit rows, and active non-trivial `fullcomp` completions:

1. **Length-floor invariant (`NoMid k`, `6 ≤ k`)**: for any raw pattern `P`
   (no `Valid` or `Stable` hypothesis needed) whose rows satisfy
   `(r.1.length ≤ 4 ∨ k ≤ r.1.length) ∧ r.2 < r.1.length`, the invariant
   `NoMid k` is preserved by `.del`, `M` (including all `fullcomp` calls),
   and `E`. Consequently, `HasRankRaw P a → a = 0`. In particular (`k = 6`),
   any valid ranked tape with no length-5 row has rank `0`.

2. **Length-5 third-entry threshold (`MinFiveEntry2 c`, `3 ≤ c`) and
   no-syntactic-successor-row collapse (`NoSuccRow`)**: on any valid tape `P`
   (allowing arbitrary length-5 transient suitable rows as well as wider
   rows), `MinFiveEntry2 c P := ∀ r ∈ P, r.1.length = 5 → c ≤ r.1.getD 2 0`
   is preserved by `.del`, `M`, and `E`. For `3 ≤ c`, `HasRankRaw P a → a = 0`.
   At the sharp boundary `c = 3`, `Valid P → (NoSuccRow P ↔ MinFiveEntry2 3 P)`,
   so every valid ranked tape with positive rank `0 < a` must already contain
   a syntactic successor row `(s, l)` with `s.take 3 = [0, 1, 2] ∧ s.length = 5`.

No display, stability, linkedness, or rank-existence hypothesis is used.
-/

namespace LogicUnity.CrossRepo.GeminiRankNoSuccCollapse

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawCallOrder

private abbrev O := Ordinal.{0}

/-! ### 1. Basic length and entry-monotonicity lemmas for `optMap`, `ap`, and `comp` -/

theorem optMap_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, optMap f xs = some ys → ys.length = xs.length
  | [], _, h => by simp [optMap] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [optMap_length hxs]

theorem optMap_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {y : β},
      optMap f xs = some ys → y ∈ ys → ∃ x ∈ xs, f x = some y
  | [], _, _, h, hy => by simp [optMap] at h; subst h; cases hy
  | x :: xs, ys, y, h, hy => by
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨x', hx', fx'⟩ := optMap_mem hxs hy'
          exact ⟨x', List.mem_cons_of_mem _ hx', fx'⟩

theorem optMap_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, optMap f xs = some ys →
      ∀ (k : ℕ) (hk : k < xs.length) (hk' : k < ys.length), f xs[k] = some ys[k]
  | [], _, _, _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | x :: xs, ys, h, k, hk, hk' => by
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        cases k with
        | zero => exact hx
        | succ k =>
          exact optMap_getElem hxs k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk')

theorem ap_length {s t s' : Row} {l : ℕ} (h : ap s t l = some s') : s'.length = s.length := by
  unfold ap at h
  split_ifs at h with hcond
  exact optMap_length h

theorem apEntry_ge {t : Row} {l x y : ℕ}
    (inc : Increasing t) (hl : 0 < l) (hfit : l + 2 ≤ t.length)
    (h : apEntry t l x = some y) : x ≤ y := by
  unfold apEntry at h
  by_cases h1 : fromEnd t (l + 1) < x
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : x < t.headD 0
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      exact h.le
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : x < fromEnd t (l + 2)
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : x ∈ t
        · simp only [h4, ↓reduceIte, Option.some.injEq] at h
          have hidx_lt : t.idxOf x < t.length := List.idxOf_lt_length_of_mem h4
          have hlo_lt : t.length - (l + 2) < t.length := by omega
          have hlo_eq : fromEnd t (l + 2) = t[t.length - (l + 2)] := by
            unfold fromEnd
            exact List.getD_eq_getElem t 0 hlo_lt
          have hx_eq : t[t.idxOf x] = x := List.getElem_idxOf hidx_lt
          have hidx_lt_lo : t.idxOf x < t.length - (l + 2) := by
            by_contra hge
            have hle : t.length - (l + 2) ≤ t.idxOf x := Nat.le_of_not_lt hge
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hsame : t[t.length - (l + 2)] = t[t.idxOf x] := by congr 1
              omega
            · have hord := List.pairwise_iff_getElem.mp inc _ _ hlo_lt hidx_lt hlt
              omega
          have hsum_lt : t.idxOf x + l < t.length := by omega
          rw [← h, List.getD_eq_getElem t 0 hsum_lt]
          have hord := List.pairwise_iff_getElem.mp inc _ _ hidx_lt hsum_lt (by omega)
          omega
        · simp [h4] at h
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h
        have hlt := fromEnd_strict inc (by omega : 0 < 2) (by omega : 2 < l + 2) hfit
        omega

theorem comp_take_prefix (P : Pat) (i : ℕ) (T : List ℕ) :
    P.take (i - 1) <+: comp P i T := by
  unfold comp
  dsimp only
  split_ifs with hu
  · exact List.take_prefix (i - 1) P
  · cases hp : P[i - 1]? with
    | none => exact List.take_prefix (i - 1) P
    | some sl =>
      simp only [List.append_assoc]
      exact List.prefix_append _ _

theorem comp_length_ge (P : Pat) (i : ℕ) (T : List ℕ) :
    P.length ≤ (comp P i T).length := by
  unfold comp
  dsimp only
  split_ifs with hu
  · exact le_rfl
  · cases hp : P[i - 1]? with
    | none => exact le_rfl
    | some sl =>
      have hi : i - 1 < P.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hp
        cases hp
      simp only [List.length_append, List.length_take, List.length_map,
        List.length_range, List.length_singleton, List.length_drop]
      omega

theorem fullcomp_take_prefix (P : Pat) (k : ℕ) :
    P.take k <+: fullcomp P (k + 1) := by
  unfold fullcomp
  cases hp : P[k]? with
  | none =>
    simp only [Nat.add_sub_cancel, hp]
    exact List.take_prefix k P
  | some sl =>
    simp only [Nat.add_sub_cancel, hp]
    simpa [Nat.add_sub_cancel] using comp_take_prefix P (k + 1)
      ((chainXs P (sl.1.getD (sl.2 - 1) 0) (sl.1.getD sl.2 0) (sl.1.getD sl.2 0)).drop 1).dropLast

theorem fullcomp_length_ge (P : Pat) (k : ℕ) :
    P.length ≤ (fullcomp P (k + 1)).length := by
  unfold fullcomp
  cases hp : P[k]? with
  | none => simp [hp]
  | some sl =>
    simp only [Nat.add_sub_cancel, hp]
    exact comp_length_ge P (k + 1) _

/-! ### 2. Part I: Raw Length-Floor Invariant `NoMid k` (no `Valid` needed) -/

/-- No row has length in the forbidden window `[5, k - 1]`, and every row's
step is strictly less than its length. Arbitrary suitable rows of length `≥ k`
and active `fullcomp` completions are permitted. -/
def NoMid (k : ℕ) (P : Pat) : Prop :=
  ∀ r ∈ P, (r.1.length ≤ 4 ∨ k ≤ r.1.length) ∧ r.2 < r.1.length

theorem noMid_dropLast {k : ℕ} {P : Pat} (h : NoMid k P) : NoMid k P.dropLast :=
  fun r hr => h r (List.mem_of_mem_dropLast hr)

theorem noMid_copiedWith {k : ℕ} {P Q : Pat} {t : Row} {l : ℕ}
    (h : NoMid k P) (hc : copiedWith P t l = some Q) : NoMid k Q := by
  unfold copiedWith at hc
  split_ifs at hc with hcond
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
  intro r hr
  rcases List.mem_append.mp hr with hrL | hrC
  · exact h r (List.mem_of_mem_dropLast hrL)
  · obtain ⟨src, hsrc_slice, hmap⟩ := optMap_mem hC hrC
    have hsrc_P : src ∈ P :=
      List.mem_of_mem_drop (List.mem_of_mem_take hsrc_slice)
    obtain ⟨s', hap, rfl⟩ := Option.map_eq_some_iff.mp hmap
    have hlen := ap_length hap
    have hsrc := h src hsrc_P
    simpa [hlen] using hsrc

theorem noMid_copied {k : ℕ} {P Q : Pat} (h : NoMid k P) (hc : copied P = some Q) :
    NoMid k Q := by
  unfold copied at hc
  split_ifs at hc with h2
  cases hlast : P.getLast? with
  | none => simp [hlast] at hc
  | some tl =>
    simp [hlast] at hc
    exact noMid_copiedWith h hc

theorem noMid_comp {k i : ℕ} {P : Pat} {T : List ℕ}
    (_hk : 6 ≤ k) (hP : NoMid k P)
    (hsuit : ∀ s l, P[i - 1]? = some (s, l) → 5 ≤ s.length) :
    NoMid k (comp P i T) := by
  unfold comp
  dsimp only
  split_ifs with hu
  · exact hP
  · cases hp : P[i - 1]? with
    | none => exact hP
    | some sl =>
      rcases sl with ⟨s, l⟩
      have hmem : (s, l) ∈ P := List.mem_of_getElem? hp
      have hsl := hP (s, l) hmem
      dsimp only at hsl
      have hge5 : 5 ≤ s.length := hsuit s l hp
      have hgek : k ≤ s.length := by omega
      have hl : l < s.length := hsl.2
      have hulen : 0 < (T.insertionSort (· ≤ ·)).length := by omega
      intro r hr
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
      rcases hr with (((hr1 | ⟨j, hj, rfl⟩) | rfl) | ⟨q, hq, rfl⟩)
      · exact hP r (List.mem_of_mem_take hr1)
      · simp only [List.length_append, List.length_take, List.length_dropLast,
          List.length_drop, List.length_range']
        constructor <;> omega
      · simp only [List.length_append, List.length_take, List.length_dropLast,
          List.length_drop, List.length_range']
        constructor <;> omega
      · have hqP : q ∈ P := List.mem_of_mem_drop hq
        simpa [List.length_map] using hP q hqP

theorem noMid_complete_list {k : ℕ} (hk : 6 ≤ k) {Q P : Pat} (hP : NoMid k P) :
    ∀ is : List ℕ, List.Pairwise (· > ·) is →
      (∀ j ∈ is, ∃ (hj : j < P.length) (hq : j < Q.length),
        P[j] = Q[j] ∧ suitable Q[j].1 = true) →
      NoMid k (is.foldl (fun acc j => fullcomp acc (j + 1)) P) := by
  intro is
  induction is generalizing P with
  | nil => intro _ _; exact hP
  | cons j js ih =>
    intro hord hitems
    obtain ⟨hjP, hjQ, heq, hsuitQ⟩ := hitems j (List.mem_cons_self ..)
    have hsuitP : suitable P[j].1 = true := by rwa [heq]
    have hP' : NoMid k (fullcomp P (j + 1)) := by
      unfold fullcomp
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hjP]
      apply noMid_comp hk hP
      intro s l hsl
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hjP] at hsl
      have hpair := Option.some.inj hsl
      have hs : s = P[j].1 := congrArg Prod.fst hpair.symm
      rw [hs]
      unfold suitable at hsuitP
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuitP
      omega
    have hpre := fullcomp_take_prefix P j
    have hlen := fullcomp_length_ge P j
    apply ih hP' (List.pairwise_cons.mp hord).2
    intro m hm
    obtain ⟨hmP, hmQ, hmeq, hmsuit⟩ := hitems m (List.mem_cons_of_mem _ hm)
    have hmlt : m < j := (List.pairwise_cons.mp hord).1 m hm
    have hm_take : m < (P.take j).length := by rw [List.length_take]; omega
    have hget := hpre.getElem hm_take
    rw [List.getElem_take] at hget
    exact ⟨hmP.trans_le hlen, hmQ, hget.symm.trans hmeq, hmsuit⟩

theorem noMid_M {k : ℕ} {P Q : Pat} (hk : 6 ≤ k) (hP : NoMid k P) (hM : M P = some Q) :
    NoMid k Q := by
  unfold M at hM
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hM
  have hNoC := noMid_copied hP hC
  apply noMid_complete_list hk (Q := C) hNoC
  · exact (List.pairwise_lt_range.reverse).sublist (List.filter_sublist ..)
  · intro j hj
    have hmem := List.mem_filter.mp hj
    have hlt := List.mem_range.mp (List.mem_reverse.mp hmem.1)
    exact ⟨hlt, hlt, rfl, by simpa only [List.getD_eq_getElem _ _ hlt] using hmem.2⟩

theorem noMid_Estep {k a : ℕ} {P Q : Pat} (hP : NoMid k P) (hE : Estep a P = some Q) :
    NoMid k Q := by
  unfold Estep at hE
  apply noMid_copied _ hE
  intro r hr
  rcases List.mem_append.mp hr with hrP | hrNew
  · exact hP r hrP
  · rcases List.mem_singleton.mp hrNew with rfl
    exact ⟨Or.inl (by simp), by simp⟩

theorem noMid_Eiter {k a : ℕ} :
    ∀ {m : ℕ} {P Q : Pat}, NoMid k P → Eiter a m P = some Q → NoMid k Q
  | 0, _, _, hP, h => by
    simp [Eiter] at h
    subst h
    exact hP
  | m + 1, _, _, hP, h => by
    obtain ⟨R, hR, hrest⟩ := Option.bind_eq_some_iff.mp h
    exact noMid_Eiter (noMid_Estep hP hR) hrest

theorem noMid_E {k m : ℕ} {P Q : Pat} (hP : NoMid k P) (hE : E P m = some Q) :
    NoMid k Q := by
  unfold E at hE
  cases hlast : P.getLast? with
  | none => simp [hlast] at hE
  | some tl =>
    simp [hlast] at hE
    exact noMid_Eiter (noMid_dropLast hP) hE

theorem noMid_not_successor {k : ℕ} {P : Pat} (hk : 6 ≤ k) (hP : NoMid k P) :
    Raw.case P ≠ .successor := by
  intro hc
  unfold Raw.case at hc
  split_ifs at hc with h2 hcp
  unfold kind at hc
  split_ifs at hc
  cases hlast : P.getLast? with
  | none => simp [hlast] at hc
  | some sl =>
    simp [hlast] at hc
    split_ifs at hc with hlim hsucc
    have hmem : sl ∈ P := List.mem_of_getLast? hlast
    have hsl := (hP sl hmem).1
    omega

/-- **General Length-Floor Collapse Law (no `Valid` hypothesis)**:
Every ranked raw pattern satisfying `NoMid k` (`6 ≤ k`) has rank `0`,
even when arbitrary suitable rows of length `≥ k` and active `fullcomp`
completions occur throughout its call cone. -/
theorem noMid_rank_zero {k : ℕ} {P : Pat} {a : O}
    (hk : 6 ≤ k) (hP : NoMid k P) (hr : HasRankRaw P a) : a = 0 := by
  induction hr with
  | zero _ => rfl
  | del _ _ ih => exact ih (noMid_dropLast hP)
  | succ hc _ _ => exact (noMid_not_successor hk hP hc).elim
  | lim f q _ hE _ ih =>
    have hf : ∀ m, f m = 0 := fun m => ih m (noMid_E hP (hE m))
    simp [hf]
  | trans _ hM _ ih => exact ih (noMid_M hk hP hM)

/-- Any valid ranked tape containing no row of length `5` has rank `0`. -/
theorem noFive_rank_zero {P : Pat} {a : O}
    (v : Valid P) (h5 : ∀ r ∈ P, r.1.length ≠ 5) (hr : HasRankRaw P a) : a = 0 := by
  apply noMid_rank_zero (k := 6) (by decide) _ hr
  intro r hrP
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrP
  have hrow := v.rows i hi
  have hfit := hrow.step_fits
  have hne := h5 P[i] hrP
  exact ⟨by omega, by omega⟩

/-! ### 3. Part II: Third-Entry Threshold `MinFiveEntry2 c` and `NoSuccRow` on Valid Tapes -/

/-- Every length-5 row in `P` has its 3rd entry (`index 2`) at least `c`.
At `c = 3` on valid tapes, this is equivalent to having no syntactic
successor row (`NoSuccRow`), while permitting arbitrary length-5 transient
suitable rows and active `fullcomp` completions. -/
def MinFiveEntry2 (c : ℕ) (P : Pat) : Prop :=
  ∀ r ∈ P, r.1.length = 5 → c ≤ r.1.getD 2 0

/-- No row in `P` is a syntactic successor row (`s.take 3 = [0, 1, 2] ∧ s.length = 5`). -/
def NoSuccRow (P : Pat) : Prop :=
  ∀ r ∈ P, ¬ (r.1.take 3 = [0, 1, 2] ∧ r.1.length = 5)

theorem increasing_take3_iff {s : Row} (inc : Increasing s) (hlen : 3 ≤ s.length) :
    s.take 3 = [0, 1, 2] ↔ s.getD 2 0 < 3 := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [Increasing, List.pairwise_cons] at inc
    have hab : a < b := inc.1 b (List.mem_cons_self ..)
    have hbc : b < c := inc.2.1 c (List.mem_cons_self ..)
    simp only [List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_zero,
      List.cons.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      decide
    · intro hlt
      exact ⟨by omega, by omega, by omega⟩

theorem noSuccRow_iff_minFiveEntry2 {P : Pat} (v : Valid P) :
    NoSuccRow P ↔ MinFiveEntry2 3 P := by
  constructor
  · intro h r hr hlen
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have inc := (v.rows i hi).increasing
    have hnot := h P[i] hr
    by_contra hlt
    have htake := (increasing_take3_iff inc (by omega)).mpr (Nat.lt_of_not_le hlt)
    exact hnot ⟨htake, hlen⟩
  · intro h r hr ⟨htake, hlen⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have inc := (v.rows i hi).increasing
    have hlt := (increasing_take3_iff inc (by omega)).mp htake
    have hge := h P[i] hr hlen
    omega

theorem minFiveEntry2_dropLast {c : ℕ} {P : Pat} (h : MinFiveEntry2 c P) :
    MinFiveEntry2 c P.dropLast :=
  fun r hr => h r (List.mem_of_mem_dropLast hr)

theorem minFiveEntry2_copiedWith {c : ℕ} {P Q : Pat} {t : Row} {l : ℕ}
    (inc : Increasing t) (hl : 0 < l) (hfit : l + 2 ≤ t.length)
    (h : MinFiveEntry2 c P) (hc : copiedWith P t l = some Q) :
    MinFiveEntry2 c Q := by
  unfold copiedWith at hc
  split_ifs at hc with hcond
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
  intro r hr hlen
  rcases List.mem_append.mp hr with hrL | hrC
  · exact h r (List.mem_of_mem_dropLast hrL) hlen
  · obtain ⟨src, hsrc_slice, hmap⟩ := optMap_mem hC hrC
    have hsrc_P : src ∈ P :=
      List.mem_of_mem_drop (List.mem_of_mem_take hsrc_slice)
    obtain ⟨s', hap, rfl⟩ := Option.map_eq_some_iff.mp hmap
    dsimp only at hlen
    have hslen : s'.length = src.1.length := ap_length hap
    have hsrc5 : src.1.length = 5 := by omega
    have hge_src : c ≤ src.1.getD 2 0 := h src hsrc_P hsrc5
    unfold ap at hap
    split_ifs at hap with hbad
    have h2_src : 2 < src.1.length := by omega
    have h2_s' : 2 < s'.length := by omega
    have hentry := optMap_getElem hap 2 h2_src h2_s'
    have hmono := apEntry_ge inc hl hfit hentry
    rw [List.getD_eq_getElem src.1 0 h2_src] at hge_src
    rw [List.getD_eq_getElem s' 0 h2_s']
    exact hge_src.trans hmono

theorem minFiveEntry2_copied {c : ℕ} {P Q : Pat} (v : Valid P)
    (h : MinFiveEntry2 c P) (hc : copied P = some Q) :
    MinFiveEntry2 c Q := by
  unfold copied at hc
  split_ifs at hc with h2
  cases hlast : P.getLast? with
  | none => simp [hlast] at hc
  | some tl =>
    simp [hlast] at hc
    have hne : P ≠ [] := fun e => by simp [e] at hlast
    have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hne
    have hget : P[P.length - 1] = tl := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have := Option.some.inj hlast
      rw [← this, List.getLast_eq_getElem]
    have hrow : RowAt P.length tl := by
      have r := v.rows (P.length - 1) (by omega)
      rwa [Nat.sub_add_cancel hlen_pos, hget] at r
    exact minFiveEntry2_copiedWith hrow.increasing hrow.step_pos hrow.step_fits h hc

theorem minFiveEntry2_comp {c i : ℕ} {P : Pat} {T : List ℕ}
    (v : Valid P) (hP : MinFiveEntry2 c P)
    (hsuit : ∀ s l, P[i - 1]? = some (s, l) → 5 ≤ s.length) :
    MinFiveEntry2 c (comp P i T) := by
  unfold comp
  dsimp only
  split_ifs with hu
  · exact hP
  · cases hp : P[i - 1]? with
    | none => exact hP
    | some sl =>
      rcases sl with ⟨s, l⟩
      have hge5 : 5 ≤ s.length := hsuit s l hp
      have hmem : (s, l) ∈ P := List.mem_of_getElem? hp
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
      have hrow := v.rows idx hidx
      rw [hidx_eq] at hrow
      have hfit := hrow.step_fits
      dsimp only at hfit
      have hl : l < s.length := by omega
      have hulen : 0 < (T.insertionSort (· ≤ ·)).length := by omega
      intro r hr hlen
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
      rcases hr with (((hr1 | ⟨j, hj, rfl⟩) | rfl) | ⟨q, hq, rfl⟩)
      · exact hP r (List.mem_of_mem_take hr1) hlen
      · simp only [List.length_append, List.length_take, List.length_dropLast,
          List.length_drop, List.length_range'] at hlen
        omega
      · simp only [List.length_append, List.length_take, List.length_dropLast,
          List.length_drop, List.length_range'] at hlen
        omega
      · have hqP : q ∈ P := List.mem_of_mem_drop hq
        simp only [List.length_map] at hlen
        have hge_q : c ≤ q.1.getD 2 0 := hP q hqP hlen
        have h2 : 2 < q.1.length := by omega
        have h2' : 2 < (q.1.map (fun x => if i < x then x + (T.insertionSort (· ≤ ·)).length else x)).length := by
          simp [h2]
        rw [List.getD_eq_getElem q.1 0 h2] at hge_q
        rw [List.getD_eq_getElem _ 0 h2', List.getElem_map]
        split_ifs <;> omega

theorem minFiveEntry2_complete_list {c : ℕ} {Q P : Pat}
    (v : Valid P) (hP : MinFiveEntry2 c P) :
    ∀ is : List ℕ, List.Pairwise (· > ·) is →
      (∀ j ∈ is, ∃ (hj : j < P.length) (hq : j < Q.length),
        P[j] = Q[j] ∧ suitable Q[j].1 = true) →
      MinFiveEntry2 c (is.foldl (fun acc j => fullcomp acc (j + 1)) P) := by
  intro is
  induction is generalizing P with
  | nil => intro _ _; exact hP
  | cons j js ih =>
    intro hord hitems
    obtain ⟨hjP, hjQ, heq, hsuitQ⟩ := hitems j (List.mem_cons_self ..)
    have hsuitP : suitable P[j].1 = true := by rwa [heq]
    obtain ⟨v', hpre, hlen⟩ := fullcomp_post v hjP hsuitP
    have hP' : MinFiveEntry2 c (fullcomp P (j + 1)) := by
      unfold fullcomp
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hjP]
      apply minFiveEntry2_comp v hP
      intro s l hsl
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hjP] at hsl
      have hs : s = P[j].1 := congrArg Prod.fst (Option.some.inj hsl).symm
      rw [hs]
      unfold suitable at hsuitP
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuitP
      omega
    apply ih v' hP' (List.pairwise_cons.mp hord).2
    intro m hm
    obtain ⟨hmP, hmQ, hmeq, hmsuit⟩ := hitems m (List.mem_cons_of_mem _ hm)
    have hmlt : m < j := (List.pairwise_cons.mp hord).1 m hm
    have hm_take : m < (P.take j).length := by rw [List.length_take]; omega
    have hget := hpre.getElem hm_take
    rw [List.getElem_take] at hget
    exact ⟨hmP.trans_le hlen, hmQ, hget.symm.trans hmeq, hmsuit⟩

theorem minFiveEntry2_M {c : ℕ} {P Q : Pat} (v : Valid P)
    (hP : MinFiveEntry2 c P) (hM : M P = some Q) :
    MinFiveEntry2 c Q := by
  unfold M at hM
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hM
  have vC := copied_valid v hC
  have hC' := minFiveEntry2_copied v hP hC
  apply minFiveEntry2_complete_list (Q := C) vC hC'
  · exact (List.pairwise_lt_range.reverse).sublist (List.filter_sublist ..)
  · intro j hj
    have hmem := List.mem_filter.mp hj
    have hlt := List.mem_range.mp (List.mem_reverse.mp hmem.1)
    exact ⟨hlt, hlt, rfl, by simpa only [List.getD_eq_getElem _ _ hlt] using hmem.2⟩

theorem minFiveEntry2_Estep {c a : ℕ} {P Q : Pat}
    (ha : a < P.length + 1) (hP : MinFiveEntry2 c P) (hE : Estep a P = some Q) :
    MinFiveEntry2 c Q ∧ P.length ≤ Q.length := by
  unfold Estep copied at hE
  split_ifs at hE with h2
  simp only [List.getLast?_concat] at hE
  have hinc : Increasing [a, P.length + 1, P.length + 2] := by
    simp [Increasing, List.pairwise_cons]
    omega
  have hPext : MinFiveEntry2 c (P ++ [([a, P.length + 1, P.length + 2], 1)]) := by
    intro r hr hlen
    rcases List.mem_append.mp hr with hrP | hrNew
    · exact hP r hrP hlen
    · rcases List.mem_singleton.mp hrNew with rfl
      simp at hlen
  have hmin := minFiveEntry2_copiedWith hinc (by decide : 0 < 1) (by decide : 1 + 2 ≤ 3) hPext hE
  have hlen : P.length ≤ Q.length := by
    unfold copiedWith at hE
    split_ifs at hE with hbad
    obtain ⟨C, _, rfl⟩ := Option.map_eq_some_iff.mp hE
    simp
  exact ⟨hmin, hlen⟩

theorem minFiveEntry2_Eiter {c a : ℕ} :
    ∀ {m : ℕ} {P Q : Pat}, a < P.length + 1 → MinFiveEntry2 c P →
      Eiter a m P = some Q → MinFiveEntry2 c Q
  | 0, _, _, _, hP, h => by
    simp [Eiter] at h
    subst h
    exact hP
  | m + 1, _, _, ha, hP, h => by
    obtain ⟨R, hR, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hR', hlen⟩ := minFiveEntry2_Estep ha hP hR
    exact minFiveEntry2_Eiter (by omega) hR' hrest

theorem minFiveEntry2_E {c m : ℕ} {P Q : Pat} (v : Valid P)
    (hP : MinFiveEntry2 c P) (hE : E P m = some Q) :
    MinFiveEntry2 c Q := by
  unfold E at hE
  cases hlast : P.getLast? with
  | none => simp [hlast] at hE
  | some tl =>
    simp [hlast] at hE
    have hne : P ≠ [] := fun e => by simp [e] at hlast
    have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hne
    have hget : P[P.length - 1] = tl := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have := Option.some.inj hlast
      rw [← this, List.getLast_eq_getElem]
    have hrow : RowAt P.length tl := by
      have r := v.rows (P.length - 1) (by omega)
      rwa [Nat.sub_add_cancel hlen_pos, hget] at r
    have ha : fromEnd tl.1 3 < P.dropLast.length + 1 := by
      have hlt := fromEnd_strict hrow.increasing (by decide : 0 < 2) (by decide : 2 < 3) hrow.nontrivial
      rw [hrow.own] at hlt
      simp only [List.length_dropLast]
      omega
    exact minFiveEntry2_Eiter ha (minFiveEntry2_dropLast hP) hE

theorem minFiveEntry2_not_successor {c : ℕ} {P : Pat}
    (hc : 3 ≤ c) (v : Valid P) (hP : MinFiveEntry2 c P) :
    Raw.case P ≠ .successor := by
  intro hcase
  unfold Raw.case at hcase
  split_ifs at hcase with h2 hcp
  unfold kind at hcase
  split_ifs at hcase
  cases hlast : P.getLast? with
  | none => simp [hlast] at hcase
  | some sl =>
    simp [hlast] at hcase
    split_ifs at hcase with hlim hsucc
    have hmem : sl ∈ P := List.mem_of_getLast? hlast
    have hno : NoSuccRow P := (noSuccRow_iff_minFiveEntry2 v).mpr
      (fun r hr hl => hc.trans (hP r hr hl))
    exact hno sl hmem hsucc

/-- **Third-Entry Threshold Collapse Law**:
For any `c ≥ 3` and any valid tape `P` whose length-5 rows all have third entry `≥ c`,
`HasRankRaw P a → a = 0`. -/
theorem minFiveEntry2_rank_zero {c : ℕ} {P : Pat} {a : O}
    (hc : 3 ≤ c) (v : Valid P) (hP : MinFiveEntry2 c P) (hr : HasRankRaw P a) : a = 0 := by
  induction hr with
  | zero _ => rfl
  | del hcase _ ih =>
    have hgt : 2 < _ := case_nonzero_size v (by simp [hcase])
    exact ih (v.dropLast hgt) (minFiveEntry2_dropLast hP)
  | succ hcase _ _ => exact (minFiveEntry2_not_successor hc v hP hcase).elim
  | @lim p f q hcase hE _ ih =>
    have hf : ∀ m, f m = 0 := fun m => by
      have hstep : rawStep p m = some (q m) := by simp [rawStep, hcase, hE m]
      exact ih m (raw_call_valid v hstep) (minFiveEntry2_E v hP (hE m))
    simp [hf]
  | trans hcase hM _ ih =>
    exact ih (M_valid v hM) (minFiveEntry2_M v hP hM)

/-- **No-Syntactic-Successor-Row Collapse Law**:
Every valid ranked tape with no syntactic successor row (`s.take 3 = [0, 1, 2] ∧ s.length = 5`)
has rank `0`, even with arbitrary length-5 transient suitable rows, limit rows, and
active `fullcomp` completions. -/
theorem noSuccRow_rank_zero {P : Pat} {a : O}
    (v : Valid P) (hno : NoSuccRow P) (hr : HasRankRaw P a) : a = 0 :=
  minFiveEntry2_rank_zero le_rfl v ((noSuccRow_iff_minFiveEntry2 v).mp hno) hr

/-- **Exact Necessity of a Syntactic Successor Row**:
Every valid ranked tape of positive rank (`0 < a`) must already contain a syntactic
successor row `(s, l)` with `s.take 3 = [0, 1, 2] ∧ s.length = 5`. -/
theorem pos_rank_has_succRow {P : Pat} {a : O}
    (v : Valid P) (hr : HasRankRaw P a) (hpos : 0 < a) :
    ∃ r ∈ P, r.1.take 3 = [0, 1, 2] ∧ r.1.length = 5 := by
  by_contra h
  have hno : NoSuccRow P := fun r hr hpair => h ⟨r, hr, hpair⟩
  exact hpos.ne' (noSuccRow_rank_zero v hno hr)

/-! ### 4. Non-Vacuity Witnesses (Active `fullcomp` inside `NoMid 7` and `NoSuccRow`) -/

/-- A valid 6-row tape containing a length-5 transient suitable row `([1,2,4,5,6], 2)`
whose `M` step triggers non-trivial `fullcomp` (inserting `3` and producing a length-6
and a length-7 row), yet satisfies `NoSuccRow` and therefore has rank `0`. -/
def witnessNoSucc : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([2, 3, 4], 1),
   ([3, 4, 5], 1), ([1, 2, 4, 5, 6], 2), ([5, 6, 7], 1)]

theorem witnessNoSucc_valid : Valid witnessNoSucc :=
  valid_iff_syntax.mpr (by decide)

theorem witnessNoSucc_noSuccRow : NoSuccRow witnessNoSucc := by
  intro r hr
  simp [witnessNoSucc] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem witnessNoSucc_active_fullcomp :
    M witnessNoSucc ≠ copied witnessNoSucc := by
  decide

/-- A valid 7-row tape with NO length-5 row (satisfying `NoMid 7`) whose `M` step
triggers non-trivial `fullcomp` on a length-7 suitable row `([0,1,2,4,5,6,7], 3)`,
yet has rank `0`. -/
def witnessNoMid7 : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([2, 3, 4], 1),
   ([3, 4, 5], 1), ([4, 5, 6], 1),
   ([0, 1, 2, 4, 5, 6, 7], 3), ([6, 7, 8], 1)]

theorem witnessNoMid7_valid : Valid witnessNoMid7 :=
  valid_iff_syntax.mpr (by decide)

theorem witnessNoMid7_noMid7 : NoMid 7 witnessNoMid7 := by
  intro r hr
  simp [witnessNoMid7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem witnessNoMid7_active_fullcomp :
    M witnessNoMid7 ≠ copied witnessNoMid7 := by
  decide

#print axioms noMid_M
#print axioms noMid_E
#print axioms noMid_rank_zero
#print axioms noFive_rank_zero
#print axioms noSuccRow_iff_minFiveEntry2
#print axioms minFiveEntry2_M
#print axioms minFiveEntry2_E
#print axioms minFiveEntry2_rank_zero
#print axioms noSuccRow_rank_zero
#print axioms pos_rank_has_succRow
#print axioms witnessNoSucc_valid
#print axioms witnessNoSucc_noSuccRow
#print axioms witnessNoSucc_active_fullcomp
#print axioms witnessNoMid7_valid
#print axioms witnessNoMid7_noMid7
#print axioms witnessNoMid7_active_fullcomp

end LogicUnity.CrossRepo.GeminiRankNoSuccCollapse
