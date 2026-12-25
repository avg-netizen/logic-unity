import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMove
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpProg

/-!
# Decidability and Minimal-Copy Listing for Bounded-CNF-Length `JPat`

Resolves the bounded-normal-form-length decidability and minimal-copy listing sub-question
of `BLOCKED-OPUS56.md` item #21 (`movers-sums`, Stage 3, One Measure), directly complementing
the H10-hardness / undecidability result for unbounded `JPat` (`2026-12-23-1953-gemini-stage3-movers-sums.md`).

For any coded pattern `P : JDat` (arbitrary order, sums, `Closed`, `1`, `Ind`, `imul j`, and
arbitrary signed movers—both positive and negative) and any Cantor-normal-form length bound `K : ℕ`:

1. `compress_exp`: exponent compression via `MainMeasExp.low_pow` preserves all facts with `j < N`,
   all positive and negative mover equations (since `ren σ` does not touch exponent lists and
   `low_pow` is strictly order-preserving, hence injective, on normalized exponent lists), and
   CNF length `≤ K`, while lowering every `K`-bounded copy pointwise.
2. `cndShape_iff` / `cndShape_primrec`: `K`-bounded occurrence of `jpat P` along `Set.Iio α`
   (for every ordinal `α`) reduces to a finite primitive-recursively enumerated list of
   `(v, D)` pairs with `MainMeasMov.Along α (rel D)`.
3. `occBoundedPow_iff` / `occBoundedPow_primrec`: `K`-bounded occurrence along `ω^r` (in
   particular `ω` at `r = 1`) is primitive recursive in `(r, P, K)`.
4. `occBoundedHigh_iff` / `occBoundedHigh_primrec`: `K`-bounded occurrence stabilizes across
   all ordinals `α ≥ ω^ω` and is primitive recursive in `(P, K)`.
5. `minBounded_iff` / `minBounded_below` / `minBounded_primrec`: the exact finite list of
   minimal `K`-bounded copies of `jpat P` along `ω` is primitive recursively listable.
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothBounded

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec val_norm val_inj Nm nf nf_idem nlt ren ltL_iff)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext Along pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open LogicUnity.CrossRepo.MainMeasBoth (JPat JCop ev_rename ren_mono ren_comp ren_congr)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ## Section 1: Coded `JPat` and `K`-bounded copies -/

/-- Coded pattern with signed facts (`MainMeasPat.Dat`) and signed movers. -/
abbrev JDat := MainMeasPat.Dat × List (List (ℕ × ℕ × Bool))

/-- Decode a mover list of raw pairs into `Fin n`. -/
def movDecode (n : ℕ) (l : List (ℕ × ℕ × Bool)) : List (Fin n × Fin n × Bool) :=
  l.filterMap fun q => if h : q.1 < n ∧ q.2.1 < n then some (⟨q.1, h.1⟩, ⟨q.2.1, h.2⟩, q.2.2) else none

/-- Decode a `JDat` into a `JPat`. -/
def jpat (P : JDat) : JPat P.1.1 where
  facts := patx P.1
  movs := P.2.map (movDecode P.1.1)

/-- Encode any `JPat n` into a `JDat`. -/
def jdatOf {n : ℕ} (P : JPat n) : JDat :=
  ((n, P.facts.map fun f => (codex f.1, f.2)),
   P.movs.map fun l => l.map fun q => (q.1.val, q.2.1.val, q.2.2))

theorem jpat_jdatOf {n : ℕ} (P : JPat n) : jpat (jdatOf P) = P := by
  cases P with
  | mk facts movs =>
    simp only [jpat, jdatOf, patx_code]
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id movs]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp, movDecode, List.filterMap_map]
    conv_rhs => rw [← List.filterMap_some (l := l)]
    refine List.filterMap_congr fun q _ => ?_
    simp [q.1.2, q.2.1.2]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- A point has Cantor normal form length at most `K`. -/
def HasLen (K : ℕ) (x : (plus r h).Iter I) : Prop :=
  ∃ L : Tm I, x = pt r h L ∧ (nrm L).length ≤ K

/-- A `K`-bounded copy of `P`: a copy of `P` whose points all have CNF length `≤ K`. -/
def JCopB {n : ℕ} (P : JPat n) (K : ℕ) (x : Fin n → (plus r h).Iter I) : Prop :=
  JCop r h P x ∧ ∀ a, HasLen r h K (x a)

theorem hasLen_pt (L : Tm I) {K : ℕ} (hL : (nrm L).length ≤ K) : HasLen r h K (pt r h L) :=
  ⟨L, rfl, hL⟩

theorem nrm_length_le (L : Tm I) : (nrm L).length ≤ L.length := by
  induction L with
  | nil => simp [nrm]
  | cons t L ih =>
    have hput : ∀ (x : Nm I) (M : Tm I), (MainMeasSum.put nlt x M).length ≤ M.length + 1 := by
      intro x M
      cases M with
      | nil => simp [MainMeasSum.put]
      | cons y M =>
        dsimp only [MainMeasSum.put]
        split_ifs <;> simp
    have hlen : (t :: L).length = L.length + 1 := rfl
    exact (hput (nf t) (nrm L)).trans (by omega)

theorem hasLen_of_length (L : Tm I) {K : ℕ} (hL : L.length ≤ K) : HasLen r h K (pt r h L) :=
  ⟨L, rfl, (nrm_length_le L).trans hL⟩

end

/-! ## Section 2: Table normalization and exponent compression -/

section
variable {I : Type v} [LinearOrder I] {n : ℕ}

theorem nlt_irrefl' (a : Nm I) : nlt a a = false := by
  cases h : nlt a a
  · rfl
  · exfalso
    have h1 := (MainMeasExp.nlt_iff a a).mp h
    cases a with
    | mk o l =>
      cases o with
      | none => exact lt_irrefl _ h1
      | some i =>
        rcases h1 with h1 | ⟨_, h1⟩
        · exact lt_irrefl _ h1
        · exact lt_irrefl _ h1

theorem nrm_nmT {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) :
    nrm (nmT T a) = nmT T a := by
  refine (nrm_iff _).mpr ⟨fun e he => ?_, ?_⟩
  · obtain ⟨x, hx, rfl, -⟩ := mem_nmT he
    exact t.1 x hx
  · have hpair : ∀ T : List (Nm I × (Fin n → ℕ)),
        T.Pairwise (fun x y => nlt y.1 x.1 = true) →
        (nmT T a).Pairwise (fun x y => nlt x y = false) := by
      intro T
      induction T with
      | nil => intro _; exact List.Pairwise.nil
      | cons x T ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        change (List.replicate (x.2 a) x.1 ++ nmT T a).Pairwise (fun u v => nlt u v = false)
        rw [List.pairwise_append]
        refine ⟨?_, ih hp.2, fun u hu v hv => ?_⟩
        · exact List.pairwise_replicate.mpr (Or.inr (nlt_irrefl' x.1))
        · rw [List.eq_of_mem_replicate hu]
          obtain ⟨y, hy, rfl, -⟩ := mem_nmT hv
          have hlt := hp.1 y hy
          cases hxy : nlt x.1 y.1
          · rfl
          · exfalso
            have h1 := (MainMeasExp.nlt_iff x.1 y.1).mp hxy
            have h2 := (MainMeasExp.nlt_iff y.1 x.1).mp hlt
            rcases x with ⟨⟨ox, lx⟩, fx⟩
            rcases y with ⟨⟨oy, ly⟩, fy⟩
            cases ox with
            | none =>
              cases oy with
              | none => exact lt_asymm h1 h2
              | some iy => exact h2
            | some ix =>
              cases oy with
              | none => exact h1
              | some iy =>
                rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
                · exact lt_asymm h1 h2
                · exact lt_irrefl _ (e2 ▸ h1)
                · exact lt_irrefl _ (e1 ▸ h2)
                · exact lt_asymm h1 h2
    exact hpair T t.2

theorem nmT_length_eq (T : List (Nm I × (Fin n → ℕ))) (a : Fin n) :
    (nmT T a).length = (T.map fun x => x.2 a).sum := by
  induction T with
  | nil => simp [nmT]
  | cons x T ih =>
    change (List.replicate (x.2 a) x.1 ++ nmT T a).length = x.2 a + (T.map fun y => y.2 a).sum
    rw [List.length_append, List.length_replicate, ih]

theorem filter_nz_nmT (T : List (Nm I × (Fin n → ℕ))) (a : Fin n) :
    nmT (T.filter fun x => decide (∃ b : Fin n, x.2 b ≠ 0)) a = nmT T a := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    by_cases h : ∃ b : Fin n, x.2 b ≠ 0
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, nmT, List.flatMap_cons]
      rw [← nmT, ← nmT, ih]
    · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      have hz : x.2 a = 0 := by
        by_contra hne
        exact h ⟨a, hne⟩
      change nmT (T.filter _) a = List.replicate (x.2 a) x.1 ++ nmT T a
      rw [hz, List.replicate_zero, List.nil_append, ih]

theorem filter_nz_length_le (T : List (Nm I × (Fin n → ℕ))) (K : ℕ)
    (hK : ∀ a : Fin n, (nmT T a).length ≤ K) :
    (T.filter fun x => decide (∃ b : Fin n, x.2 b ≠ 0)).length ≤ n * K := by
  set T' := T.filter fun x => decide (∃ b : Fin n, x.2 b ≠ 0)
  have h1 : T'.length ≤ (T'.map fun x => ∑ a : Fin n, x.2 a).sum := by
    have hmem : ∀ x ∈ T', 1 ≤ ∑ a : Fin n, x.2 a := by
      intro x hx
      have hnz : ∃ b : Fin n, x.2 b ≠ 0 := decide_eq_true_iff.mp (List.mem_filter.mp hx).2
      obtain ⟨b, hb⟩ := hnz
      have hle : x.2 b ≤ ∑ a : Fin n, x.2 a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    clear hK
    have hgo : ∀ L : List (Nm I × (Fin n → ℕ)), (∀ x ∈ L, 1 ≤ ∑ a : Fin n, x.2 a) →
        L.length ≤ (L.map fun x => ∑ a : Fin n, x.2 a).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x L ih =>
        intro hm
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hx := hm x List.mem_cons_self
        have hL := ih fun y hy => hm y (List.mem_cons_of_mem _ hy)
        omega
    exact hgo T' hmem
  have h2 : (T'.map fun x => ∑ a : Fin n, x.2 a).sum = ∑ a : Fin n, (T'.map fun x => x.2 a).sum := by
    clear h1 hK
    induction T' with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have h3 : ∑ a : Fin n, (T'.map fun x => x.2 a).sum ≤ n * K := by
    calc ∑ a : Fin n, (T'.map fun x => x.2 a).sum
        = ∑ a : Fin n, (nmT T' a).length := by
          refine Finset.sum_congr rfl fun a _ => (nmT_length_eq T' a).symm
      _ = ∑ a : Fin n, (nmT T a).length := by
          refine Finset.sum_congr rfl fun a _ => by rw [filter_nz_nmT]
      _ ≤ ∑ _a : Fin n, K := Finset.sum_le_sum fun a _ => hK a
      _ = n * K := by simp
  exact h1.trans (h2.le.trans h3)

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- Apply a function `g` to the exponent list of a monomial, leaving the seed untouched. -/
def mapExp (g : List ℕ → List ℕ) (e : Nm I) : Nm I := (e.1, g e.2)

theorem ren_mapExp (σ : I → I) (g : List ℕ → List ℕ) (e : Nm I) :
    ren σ (mapExp g e) = mapExp g (ren σ e) := by
  cases e with | mk o l => cases o <;> rfl

theorem nrm_map_ren {σ : I → I} (hσ : StrictMono σ) {L : Tm I} (hL : nrm L = L) :
    nrm (L.map (ren σ)) = L.map (ren σ) := by
  have d := (nrm_iff L).mp hL
  refine (nrm_iff _).mpr ⟨fun e he => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have ht' := d.1 t ht
    cases t with
    | mk o l =>
      cases o with
      | none => exact ht'
      | some i =>
        have hl : norm l = l := congrArg Prod.snd ht'
        exact Prod.ext rfl hl
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} _ _ hxy => ?_) d.2)
    have hr := MainMeasExp.nlt_ren (B := fun _ => True) (fun i j _ _ l => hσ l) (a := x) (b := y)
      (fun _ _ => trivial) (fun _ _ => trivial)
    rw [hr, hxy]

theorem nmT_mapExp (T : List (Nm I × (Fin n → ℕ))) (g : List ℕ → List ℕ) (a : Fin n) :
    nmT (T.map fun x => (mapExp g x.1, x.2)) a = (nmT T a).map (mapExp g) := by
  simp only [nmT, List.map_flatMap, List.flatMap_map, List.map_replicate]

/-- **Exponent compression for `K`-bounded tuples.**
Compresses all exponent lists into the finite set of length `≤ lb (n * K) N` with entries `< pb (n * K) N`
while keeping every seed unchanged, preserving all facts with `j < N`, preserving ALL positive and
negative mover equations, preserving CNF length `≤ K`, and lowering every coordinate pointwise. -/
theorem compress_exp (K N : ℕ) (x : Fin n → (plus r h).Iter I) (hK : ∀ a, HasLen r h K (x a)) :
    ∃ T' : List (Nm I × (Fin n → ℕ)),
      Tab T' ∧
      T'.length ≤ n * K ∧
      (∀ a, (nmT T' a).length ≤ K) ∧
      (∀ y ∈ T', y.1.2.length ≤ lb (n * K) N ∧ ∀ c ∈ y.1.2, c < pb (n * K) N) ∧
      Alk r h r h (· < N) x (ptT r h T') ∧
      (∀ (σ : I → I) (hσ : StrictMono σ) (a b : Fin n),
        (plus r h).ext hσ (x a) = x b ↔ (plus r h).ext hσ (ptT r h T' a) = ptT r h T' b) ∧
      (∀ a, ptT r h T' a ≤ x a) := by
  classical
  obtain ⟨T0, t0, rfl⟩ := exists_table r h x
  let T := T0.filter fun y => decide (∃ b : Fin n, y.2 b ≠ 0)
  have t : Tab T := ⟨fun y hy => t0.1 y (List.mem_filter.mp hy).1, t0.2.filter _⟩
  have hnmT : ∀ a, nmT T a = nmT T0 a := fun a => filter_nz_nmT T0 a
  have hptT : ptT r h T = ptT r h T0 := funext fun a => by simp only [ptT, hnmT]
  have hlenA : ∀ a, (nmT T a).length ≤ K := fun a => by
    obtain ⟨L, hL, hlen⟩ := hK a
    have heq : nrm (nmT T a) = nrm L := (pt_eq_iff r h _ _).mp (by rw [← ptT, hptT]; exact hL)
    rw [nrm_nmT t a] at heq
    rw [heq]; exact hlen
  have hlenT : T.length ≤ n * K := filter_nz_length_le T0 K (fun a => by rw [← hnmT]; exact hlenA a)
  let M := n * K
  let l : Fin M → List ℕ := fun i => if hi : i.val < T.length then (T[i.val]).1.2 else []
  have ln (i : Fin M) : norm (l i) = l i := by
    simp only [l]
    split
    · exact congrArg Prod.snd (t.1 _ (List.getElem_mem _))
    · rfl
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := low_pow.{0} M N l ln
  have ex (ls : List ℕ) : ∃ i : Option (Fin M), (∃ y ∈ T, y.1.2 = ls) → ∃ k, i = some k ∧ l k = ls := by
    by_cases c : ∃ y ∈ T, y.1.2 = ls
    · obtain ⟨y, hy, rfl⟩ := c
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem hy
      exact ⟨some ⟨k, hk.trans_le hlenT⟩, fun _ => ⟨_, rfl, by simp only [l, hk, dif_pos, e]⟩⟩
    · exact ⟨none, fun c' => absurd c' c⟩
  choose ix hix using ex
  let g : List ℕ → List ℕ := fun ls => match ix ls with | some k => m k | none => []
  have hg {y} (hy : y ∈ T) : ∃ k, g y.1.2 = m k ∧ l k = y.1.2 := by
    obtain ⟨k, e1, e2⟩ := hix y.1.2 ⟨y, hy, rfl⟩
    exact ⟨k, by simp only [g, e1], e2⟩
  have hginj : ∀ {y z}, y ∈ T → z ∈ T → g y.1.2 = g z.1.2 → y.1.2 = z.1.2 := by
    intro y z hy hz heq
    obtain ⟨k1, e1, l1⟩ := hg hy
    obtain ⟨k2, e2, l2⟩ := hg hz
    rw [e1, e2] at heq
    rw [← l1, ← l2]
    have hlt1 : ¬ val.{0} (l k1) < val (l k2) := by
      rw [m3 k1 k2, heq]; exact lt_irrefl _
    have hlt2 : ¬ val.{0} (l k2) < val (l k1) := by
      rw [m3 k2 k1, heq]; exact lt_irrefl _
    have hv : val.{0} (l k1) = val.{0} (l k2) := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
    have hd1 : MainMeasCalc.Dec (l k1) := by rw [← ln k1]; exact norm_dec _
    have hd2 : MainMeasCalc.Dec (l k2) := by rw [← ln k2]; exact norm_dec _
    exact val_inj hd1 hd2 hv
  obtain ⟨tab, alk⟩ := place r h r h (S := (· < N)) t (List.Sublist.refl T) (fun _ => rfl) (fun _ => rfl)
    id (fun v => alike_refl _) some (fun i _ => ⟨i, rfl⟩)
    (fun i _ i' _ lt j j' e e' => by rw [← Option.some.inj e, ← Option.some.inj e']; exact lt)
    (fun e => g e.2)
    (fun y hy => by obtain ⟨k, e, -⟩ := hg hy; rw [e]; exact m1 k)
    (fun y hy => by obtain ⟨k, e, e'⟩ := hg hy; rw [e, ← e']; exact m5 k)
    (fun y hy z hz => by
      obtain ⟨k1, e1, e1'⟩ := hg hy
      obtain ⟨k2, e2, e2'⟩ := hg hz
      rw [e1, ← e1', e2, ← e2']; exact m3 k1 k2)
    (fun y hy z hz j hj => by
      obtain ⟨k1, e1, e1'⟩ := hg hy
      obtain ⟨k2, e2, e2'⟩ := hg hz
      rw [e1, ← e1', e2, ← e2']; exact m4 k1 k2 j hj)
  have hT'eq : (T.map fun y => (((y.1.1.bind some, g y.1.2) : Nm I), y.2)) =
      (T.map fun y => (mapExp g y.1, y.2)) := by
    refine List.map_congr_left fun y _ => ?_
    cases y with | mk e v => cases e with | mk o ls => cases o <;> rfl
  set T' := T.map fun y => (mapExp g y.1, y.2)
  dsimp only [id] at tab alk
  rw [hT'eq] at tab alk
  have hlenT' : T'.length ≤ n * K := by rw [List.length_map]; exact hlenT
  have hlenA' : ∀ a, (nmT T' a).length ≤ K := fun a => by
    rw [nmT_mapExp, List.length_map]; exact hlenA a
  have hbounds : ∀ y ∈ T', y.1.2.length ≤ lb (n * K) N ∧ ∀ c ∈ y.1.2, c < pb (n * K) N := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, e, -⟩ := hg hz
    change (g z.1.2).length ≤ _ ∧ ∀ c ∈ g z.1.2, _
    rw [e]; exact m6 k
  have hmov : ∀ (σ : I → I) (hσ : StrictMono σ) (a b : Fin n),
      (plus r h).ext hσ (ptT r h T0 a) = ptT r h T0 b ↔
      (plus r h).ext hσ (ptT r h T' a) = ptT r h T' b := by
    intro σ hσ a b
    rw [← hptT]
    simp only [ptT, ext_name, pt_eq_iff, nrm_map_ren hσ (nrm_nmT t a), nrm_nmT t b,
      nrm_map_ren hσ (nrm_nmT tab a), nrm_nmT tab b]
    rw [nmT_mapExp, nmT_mapExp, List.map_map]
    have hcomm : (ren σ ∘ mapExp g) = (mapExp g ∘ ren σ) := funext fun e => ren_mapExp σ g e
    rw [hcomm, ← List.map_map]
    constructor
    · intro heq; rw [heq]
    · intro heq
      have hsub1 : ∀ e ∈ (nmT T a).map (ren σ), ∃ y ∈ T, y.1.2 = e.2 := by
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨y, hy, rfl, -⟩ := mem_nmT he0
        refine ⟨y, hy, ?_⟩
        cases y.1 with | mk o ls => cases o <;> rfl
      have hsub2 : ∀ e ∈ nmT T b, ∃ y ∈ T, y.1.2 = e.2 := by
        intro e he
        obtain ⟨y, hy, rfl, -⟩ := mem_nmT he
        exact ⟨y, hy, rfl⟩
      have hlist : ∀ (L1 L2 : Tm I),
          (∀ e ∈ L1, ∃ y ∈ T, y.1.2 = e.2) → (∀ e ∈ L2, ∃ y ∈ T, y.1.2 = e.2) →
          L1.map (mapExp g) = L2.map (mapExp g) → L1 = L2 := by
        intro L1
        induction L1 with
        | nil => intro L2 _ _ h; cases L2 <;> simp at h ⊢
        | cons e1 L1 ih =>
          intro L2 h1 h2 h
          cases L2 with
          | nil => simp at h
          | cons e2 L2 =>
            simp only [List.map_cons, List.cons.injEq] at h
            obtain ⟨he, htl⟩ := h
            obtain ⟨y1, hy1, ey1⟩ := h1 e1 List.mem_cons_self
            obtain ⟨y2, hy2, ey2⟩ := h2 e2 List.mem_cons_self
            have ho : e1.1 = e2.1 := by simpa [mapExp] using congrArg Prod.fst he
            have hgl : g y1.1.2 = g y2.1.2 := by
              rw [ey1, ey2]; simpa [mapExp] using congrArg Prod.snd he
            have hl : e1.2 = e2.2 := by rw [← ey1, ← ey2]; exact hginj hy1 hy2 hgl
            rw [Prod.ext ho hl, ih L2 (fun e he => h1 e (List.mem_cons_of_mem _ he))
              (fun e he => h2 e (List.mem_cons_of_mem _ he)) htl]
      exact hlist _ _ hsub1 hsub2 heq
  have hle : ∀ a, ptT r h T' a ≤ ptT r h T0 a := by
    intro a
    rw [← hptT]
    have hsupp : suppT T' ⊆ suppT T := by
      intro i hi
      simp only [suppT, supp, T', List.mem_toFinset, List.mem_filterMap, List.mem_map] at hi ⊢
      obtain ⟨e, ⟨y, ⟨z, hz, rfl⟩, rfl⟩, e1⟩ := hi
      exact ⟨z.1, ⟨z, hz, rfl⟩, e1⟩
    obtain ⟨s, hs⟩ := fine_nonempty r h (suppT T)
    rw [ptT, ptT, ← not_lt, lt_at r h hs (over_nmT (Finset.Subset.refl _) a) (over_nmT hsupp a), not_lt,
      ev_nmT h (Finset.Subset.refl _) hs, ev_nmT h hsupp hs]
    refine vl_forall₂ a ?_
    change List.Forall₂ _ (T.map fun y => (mapExp g y.1, y.2)) T
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun y hy => ⟨?_, le_rfl⟩
    obtain ⟨k, e, e'⟩ := hg hy
    have vle : val.{u} (g y.1.2) ≤ val y.1.2 := by
      rw [e, ← e', ← not_lt, ← val_univ, not_lt]; exact m2 k
    rcases y with ⟨⟨o, ls⟩, f⟩
    cases o with
    | none => exact vle
    | some i => exact add_le_add le_rfl vle
  exact ⟨T', tab, hlenT', hlenA', hbounds, hptT ▸ alk, hmov, hle⟩

theorem compress_jcopB {P : JPat n} {K N : ℕ} (hN : Within (· < N) P.facts)
    {x : Fin n → (plus r h).Iter I} (hx : JCopB r h P K x) :
    ∃ T' : List (Nm I × (Fin n → ℕ)),
      Tab T' ∧
      T'.length ≤ n * K ∧
      (∀ a, (nmT T' a).length ≤ K) ∧
      (∀ y ∈ T', y.1.2.length ≤ lb (n * K) N ∧ ∀ c ∈ y.1.2, c < pb (n * K) N) ∧
      JCopB r h P K (ptT r h T') ∧
      (∀ a, ptT r h T' a ≤ x a) := by
  obtain ⟨T', tab, hlenT', hlenA', hbounds, alk, hmov, hle⟩ := compress_exp r h K N x hx.2
  refine ⟨T', tab, hlenT', hlenA', hbounds, ⟨⟨fun f hf => ?_, fun l hl => ?_⟩, fun a => ?_⟩, hle⟩
  · rw [← alk f.1 (hN f hf)]; exact hx.1.1 f hf
  · obtain ⟨σ, hσ, Hσ⟩ := hx.1.2 l hl
    exact ⟨σ, hσ, fun q hq => (hmov σ hσ q.1 q.2.1).symm.trans (Hσ q hq)⟩
  · exact hasLen_of_length r h (nmT T' a) (hlenA' a)

end

/-! ## Section 3: Finite syntactic candidate space `(v, D)` -/

/-- Cartesian product of a list of lists. -/
def cartProd {A : Type*} : List (List A) → List (List A)
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (cartProd Ls).map (x :: ·)

theorem mem_cartProd {A : Type*} : ∀ {Ls : List (List A)} {xs : List A},
    xs ∈ cartProd Ls ↔ List.Forall₂ (· ∈ ·) xs Ls
  | [], xs => by
    simp only [cartProd, List.mem_singleton, List.forall₂_nil_right_iff]
  | L :: Ls, xs => by
    simp only [cartProd, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      exact List.Forall₂.cons hx ((mem_cartProd).mp hys)
    · intro h
      cases h with
      | cons hx hys =>
        exact ⟨_, hx, _, (mem_cartProd).mpr hys, rfl⟩

/-- Monomials with seeds `< m` and compressed exponents for `M` monomials and maps `< N`. -/
def monos (M N m : ℕ) : List (Nm ℕ) :=
  (none :: (List.range m).map some).flatMap fun o =>
    (upto (List.range (pb M N)) (lb M N)).map fun l => (o, l)

/-- Check that every seed occurring in `v` has a `some` entry in `g`. -/
def allDefined (v : List (Tm ℕ)) (g : List (Option ℕ)) : Bool :=
  v.all fun L => L.all fun t => match t.1 with | none => true | some i => (g.getD i none).isSome

/-- Rename seeds of a monomial using a partial map `g : List (Option ℕ)`. -/
def renBy (g : List (Option ℕ)) (t : Nm ℕ) : Nm ℕ :=
  ren (fun i => (g.getD i none).getD 0) t

/-- Check that partial map `g` matches all signed mover equations in `l` on `v`. -/
def movMatch (n : ℕ) (v : List (Tm ℕ)) (l : List (ℕ × ℕ × Bool)) (g : List (Option ℕ)) : Bool :=
  l.all fun q =>
    if q.1 < n ∧ q.2.1 < n then
      decide (nrm ((nmA v q.1).map (renBy g)) = nrm (nmA v q.2.1)) == q.2.2
    else true

/-- Convert a partial map `g : List (Option ℕ)` of domain `< m` to a list of `(i, j)` pairs. -/
def toPairs (m : ℕ) (g : List (Option ℕ)) : List (ℕ × ℕ) :=
  (List.range m).filterMap fun i => (g.getD i none).map fun j => (i, j)

/-- Finite candidate space of `(v, D)` pairs for `K`-bounded copies of `P`. -/
def cndShape (P : JDat) (K : ℕ) : List (List (Tm ℕ) × Data) :=
  let n := P.1.1
  let N := bdN P.1
  let M := n * K
  let smax := M * (1 + P.2.length)
  (List.range (smax + 1)).flatMap fun m =>
    let vs := (words (upto (monos M N m) K) n).filter fun v => decide (IsCp P.1 v)
    let maps := words (none :: (List.range m).map some) m
    vs.flatMap fun v =>
      let gs := cartProd (P.2.map fun l => maps.filter fun g => allDefined v g && movMatch n v l g)
      gs.map fun ds => (v, (m, ds.map (toPairs m)))

/-- Lift a `Tm ℕ` whose seeds are `< m` to `Tm I` via `ρ : Fin m → I`. -/
def renOn {I : Type v} {m : ℕ} (ρ : Fin m → I) (L : Tm ℕ) : Tm I :=
  L.map fun t => match t.1 with
    | none => (none, t.2)
    | some i => if hi : i < m then (some (ρ ⟨i, hi⟩), t.2) else (none, t.2)

theorem renOn_lt {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]
    {m : ℕ} {ρ : Fin m → I} (hρ : StrictMono ρ) {L L' : Tm ℕ}
    (hL : ∀ t ∈ L, ∀ i, t.1 = some i → i < m) (hL' : ∀ t ∈ L', ∀ i, t.1 = some i → i < m) :
    pt r h (renOn ρ L) < pt r h (renOn ρ L') ↔ pt r h L < pt r h L' := by
  by_cases hm : m = 0
  · subst hm
    have hnone : ∀ (K : Tm ℕ), (∀ t ∈ K, ∀ i, t.1 = some i → i < 0) →
        ∀ t ∈ K, t.1 = none := fun K hK t ht => by
      cases h1 : t.1 with
      | none => rfl
      | some i => exact absurd (hK t ht i h1) (Nat.not_lt_zero i)
    have hL0 := hnone L hL
    have hL'0 := hnone L' hL'
    have evEq : ∀ (s : I → Pt θ) (K : Tm ℕ) (hK : ∀ t ∈ K, t.1 = none),
        ev s (K.map fun t => ((none, t.2) : Nm I)) = ev (fun _ : ℕ => pt_zero h) K := by
      intro s K
      induction K with
      | nil => intro _; rfl
      | cons t K ih =>
        intro hK
        have ht := hK t List.mem_cons_self
        rw [List.map_cons, ev, ev, ih (fun u hu => hK u (List.mem_cons_of_mem _ hu))]
        cases t with | mk o l => simp only at ht; subst ht; rfl
    have e1 : renOn ρ L = L.map fun t => ((none, t.2) : Nm I) := by
      refine List.map_congr_left fun t ht => by rw [hL0 t ht]
    have e2 : renOn ρ L' = L'.map fun t => ((none, t.2) : Nm I) := by
      refine List.map_congr_left fun t ht => by rw [hL'0 t ht]
    obtain ⟨sI, gI⟩ := fine_nonempty r h (∅ : Finset I)
    obtain ⟨sN, gN⟩ := fine_nonempty r h (∅ : Finset ℕ)
    have oI1 : ∀ t ∈ renOn ρ L, Over (∅ : Finset I) t := fun t ht i hi => by
      rw [e1] at ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; simp at hi
    have oI2 : ∀ t ∈ renOn ρ L', Over (∅ : Finset I) t := fun t ht i hi => by
      rw [e2] at ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; simp at hi
    have oN1 : ∀ t ∈ L, Over (∅ : Finset ℕ) t := fun t ht i hi => by rw [hL0 t ht] at hi; simp at hi
    have oN2 : ∀ t ∈ L', Over (∅ : Finset ℕ) t := fun t ht i hi => by rw [hL'0 t ht] at hi; simp at hi
    have evN : ∀ (K : Tm ℕ), (∀ t ∈ K, t.1 = none) → ev sN K = ev (fun _ : ℕ => pt_zero h) K := by
      intro K
      induction K with
      | nil => intro _; rfl
      | cons t K ih =>
        intro hK
        have ht := hK t List.mem_cons_self
        rw [ev, ev, ih (fun u hu => hK u (List.mem_cons_of_mem _ hu))]
        cases t with | mk o l => simp only at ht; subst ht; rfl
    rw [lt_at r h gI oI1 oI2, lt_at r h gN oN1 oN2, e1, e2, evEq sI L hL0, evEq sI L' hL'0,
      evN L hL0, evN L' hL'0]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    let f : ℕ → I := fun i => if hi : i < m then ρ ⟨i, hi⟩ else ρ ⟨0, hpos⟩
    have hren1 : renOn ρ L = L.map (ren f) := by
      refine List.map_congr_left fun t ht => ?_
      cases h1 : t.1 with
      | none => simp [ren, f, h1]
      | some i =>
        have hi := hL t ht i h1
        simp [ren, f, h1, hi]
    have hren2 : renOn ρ L' = L'.map (ren f) := by
      refine List.map_congr_left fun t ht => ?_
      cases h1 : t.1 with
      | none => simp [ren, f, h1]
      | some i =>
        have hi := hL' t ht i h1
        simp [ren, f, h1, hi]
    rw [hren1, hren2]
    exact MainMeasExp.ren_lt r h r h (B := (· < m))
      (fun i i' hi hi' lt => by simp only [f, hi, hi', dif_pos]; exact hρ (Fin.mk_lt_mk.mpr lt))
      hL hL'

theorem renOn_eq {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]
    {m : ℕ} {ρ : Fin m → I} (hρ : StrictMono ρ) {L L' : Tm ℕ}
    (hL : ∀ t ∈ L, ∀ i, t.1 = some i → i < m) (hL' : ∀ t ∈ L', ∀ i, t.1 = some i → i < m) :
    pt r h (renOn ρ L) = pt r h (renOn ρ L') ↔ pt r h L = pt r h L' := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
    renOn_lt r h hρ hL hL', renOn_lt r h hρ hL' hL]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem nrm_mem_seed {J : Type*} [LinearOrder J] {L : Tm J} {t : Nm J} {i : J}
    (ht : t ∈ nrm L) (hi : t.1 = some i) : ∃ u ∈ L, u.1 = some i := by
  induction L generalizing t with
  | nil => simp [nrm] at ht
  | cons u L ih =>
    have hput : ∀ (x : Nm J) (M : Tm J) (t : Nm J), t ∈ MainMeasSum.put nlt x M → t = x ∨ t ∈ M := by
      intro x M
      cases M with
      | nil => intro t ht; exact .inl (List.mem_singleton.mp ht)
      | cons y M =>
        intro t ht
        dsimp only [MainMeasSum.put] at ht
        split_ifs at ht
        · exact .inr ht
        · rcases List.mem_cons.mp ht with rfl | hM
          · exact .inl rfl
          · exact .inr hM
    rcases hput (nf u) (nrm L) t ht with rfl | hL
    · refine ⟨u, List.mem_cons_self, ?_⟩
      cases u with | mk o l => exact hi
    · obtain ⟨w, hw, ew⟩ := ih hL hi
      exact ⟨w, List.mem_cons_of_mem _ hw, ew⟩

/-- Renaming a tuple of names with seeds `< m` by a strictly monotone `ρ : Fin m → I` preserves all facts. -/
theorem alk_renOn {n m : ℕ} {ρ : Fin m → I} (hρ : StrictMono ρ) (K : Fin n → Tm ℕ)
    (hK : ∀ a, ∀ t ∈ K a, ∀ i, t.1 = some i → i < m) :
    Alk r h r h (fun _ => True) (fun a => pt r h (K a)) (fun a => pt r h (renOn ρ (K a))) := by
  classical
  obtain ⟨T0, t0, e0⟩ := exists_table r h (fun a => pt r h (K a))
  let T := T0.filter fun x => decide (∃ a : Fin n, x.2 a ≠ 0)
  have t : Tab T := ⟨fun x hx => t0.1 x (List.mem_filter.mp hx).1, t0.2.filter _⟩
  have e : (fun a => pt r h (K a)) = ptT r h T := by
    funext a; rw [congrFun e0 a, ptT, ptT, filter_nz_nmT]
  have hsupp : ∀ i ∈ suppT T, i < m := by
    intro i hi
    simp only [suppT, supp, List.mem_toFinset, List.mem_filterMap, List.mem_map] at hi
    obtain ⟨e1, ⟨x, hx, rfl⟩, hx1⟩ := hi
    obtain ⟨a, ha⟩ := decide_eq_true_iff.mp (List.mem_filter.mp hx).2
    have hmem : x.1 ∈ nmT T a := List.mem_flatMap.mpr ⟨x, hx, List.mem_replicate.mpr ⟨ha, rfl⟩⟩
    have hnrm : nrm (nmT T a) = nrm (K a) := (pt_eq_iff r h _ _).mp (congrFun e a).symm
    rw [nrm_nmT t a] at hnrm
    rw [hnrm] at hmem
    obtain ⟨u, hu, eu⟩ := nrm_mem_seed hmem hx1
    exact hK a u hu i eu
  let f : ℕ → Option I := fun i => if hi : i < m then some (ρ ⟨i, hi⟩) else none
  have alk := (place r h r h (S := fun _ => True) t (List.Sublist.refl T) (fun _ => rfl) (fun _ => rfl)
    id (fun v => alike_refl _) f (fun i hi => ⟨ρ ⟨i, hsupp i hi⟩, dif_pos (hsupp i hi)⟩)
    (fun i hi i' hi' lt j j' ej ej' => by
      simp only [f, dif_pos (hsupp i hi)] at ej
      simp only [f, dif_pos (hsupp i' hi')] at ej'
      rw [← Option.some.inj ej, ← Option.some.inj ej']
      exact hρ (Fin.mk_lt_mk.mpr lt))
    Prod.snd (fun x hx => congrArg Prod.snd (t.1 x hx)) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)).2
  dsimp only [id] at alk
  rw [← e] at alk
  have e' : ptT r h (T.map fun x => (((x.1.1.bind f, x.1.2) : Nm I), x.2)) =
      fun a => pt r h (renOn ρ (K a)) := by
    funext a
    have h1 : nmT (T.map fun x => (((x.1.1.bind f, x.1.2) : Nm I), x.2)) a = renOn ρ (nmT T a) := by
      simp only [nmT, renOn, List.map_flatMap, List.flatMap_map, List.map_replicate]
      refine List.flatMap_congr fun x hx => ?_
      congr 1
      cases hx1 : x.1.1 with
      | none => rfl
      | some i =>
        have hi : i < m := hsupp i (over_T (Finset.Subset.refl _) hx i hx1)
        simp [f, hi]
    rw [ptT, h1]
    refine (renOn_eq r h hρ (fun u hu i hi => ?_) (hK a)).mpr (congrFun e a).symm
    obtain ⟨x, hx, rfl, -⟩ := mem_nmT hu
    exact hsupp i (over_T (Finset.Subset.refl _) hx i hi)
  rwa [e'] at alk

theorem renOn_map_ren {m : ℕ} {ρ : Fin m → I} {g : List (Option ℕ)} {σ : I → I}
    {L : Tm ℕ} (hL : ∀ t ∈ L, ∀ i, t.1 = some i → i < m)
    (hg : ∀ t (ht : t ∈ L) i (hi : t.1 = some i),
      ∃ j, ∃ (hj : j < m), g.getD i none = some j ∧ σ (ρ ⟨i, hL t ht i hi⟩) = ρ ⟨j, hj⟩) :
    (renOn ρ L).map (ren σ) = renOn ρ (L.map (renBy g)) := by
  simp only [renOn, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  cases h1 : t.1 with
  | none => simp [ren, renBy, h1]
  | some i =>
    have hi := hL t ht i h1
    obtain ⟨j, hj, hgj, hσ⟩ := hg t ht i h1
    simp only [Function.comp, ren, renBy, h1, hi, dif_pos, Option.map_some, hgj, Option.getD_some, hj, hσ]

/-- **Soundness of `cndShape`**: any `(v, D) ∈ cndShape P K` and any copy `ρ` of `D` along `I`
yields a `K`-bounded copy of `jpat P` along `I`. -/
theorem cndShape_sound (P : JDat) (K : ℕ) {v : List (Tm ℕ)} {D : Data}
    (hmem : (v, D) ∈ cndShape P K) {ρ : Fin D.1 → I} (hρ : StrictMono ρ) (hE : Ext (rel D) ρ) :
    JCopB r h (jpat P) K (fun a => pt r h (renOn ρ (nmA v a.val))) := by
  simp only [cndShape, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    decide_eq_true_eq] at hmem
  obtain ⟨m, hm, v', ⟨hv', hcp⟩, ds, hds, heq⟩ := hmem
  obtain ⟨hveq, hDeq⟩ := Prod.mk.inj heq
  subst hveq; subst hDeq
  obtain ⟨hvlen, hvmems⟩ := mem_words.mp hv'
  have hseeds : ∀ (a : Fin P.1.1), ∀ t ∈ nmA v' a.val, ∀ i, t.1 = some i → i < m := by
    intro a t ht i hi
    have hmemA : nmA v' a.val ∈ v' := by
      simp only [nmA, List.getD_eq_getElem _ _ (by omega : a.val < v'.length)]
      exact List.getElem_mem _
    have hmon := (mem_upto.mp (hvmems _ hmemA)).2 t ht
    simp only [monos, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hmon
    obtain ⟨o, ho, l, _, e⟩ := hmon
    rw [← e] at hi
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · simp at hi
    · exact Option.some.inj hi ▸ hj
  have hlenA : ∀ (a : Fin P.1.1), (nmA v' a.val).length ≤ K := by
    intro a
    have hmemA : nmA v' a.val ∈ v' := by
      simp only [nmA, List.getD_eq_getElem _ _ (by omega : a.val < v'.length)]
      exact List.getElem_mem _
    exact (mem_upto.mp (hvmems _ hmemA)).1
  have halk := alk_renOn r h hρ (fun a : Fin P.1.1 => nmA v' a.val) hseeds
  have hfacts : Cop r h (jpat P).facts (fun a => pt r h (renOn ρ (nmA v' a.val))) := by
    have hc : Cop r h (patx P.1) (pts r h P.1.1 v') := (isCp_iff r h P.1 v').mp hcp
    intro f hf
    have hfin : f.1.In (fun _ => True) := by rcases f.1 with f | a | ⟨j, a, b⟩ <;> trivial
    rw [← halk f.1 hfin]
    exact hc f hf
  have hmovs : ∀ l ∈ (jpat P).movs, ∃ (σ : I → I) (hσ : StrictMono σ),
      ∀ q ∈ l, (plus r h).ext hσ (pt r h (renOn ρ (nmA v' q.1.val))) =
        pt r h (renOn ρ (nmA v' q.2.1.val)) ↔ q.2.2 = true := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    have hfor := mem_cartProd.mp hds
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hl0
    have hlen_ds : ds.length = P.2.length := by
      have := hfor.length_eq; simpa using this
    let g := ds[idx]'(by omega)
    have hg_mem : g ∈ (words (none :: (List.range m).map some) m).filter
        (fun g => allDefined v' g && movMatch P.1.1 v' l0 g) := by
      have hget : ∀ {A B : Type} {R : A → B → Prop} {l1 : List A} {l2 : List B},
          List.Forall₂ R l1 l2 → ∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), R l1[i] l2[i] := by
        intro A B R l1 l2 hf
        induction hf with
        | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
        | cons hab _ ih =>
          intro i hi1 hi2
          cases i with
          | zero => exact hab
          | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
      have h1 := hget hfor idx (by omega) (by simpa using hidx)
      simpa [g, hidx_eq] using h1
    rw [List.mem_filter, Bool.and_eq_true] at hg_mem
    obtain ⟨hg_words, hg_def, hg_match⟩ := hg_mem
    obtain ⟨hg_len, hg_vals⟩ := mem_words.mp hg_words
    have hp_mem : toPairs m g ∈ ds.map (toPairs m) :=
      List.mem_map_of_mem (List.getElem_mem (by omega : idx < ds.length))
    obtain ⟨σ, hσ, hσE⟩ := hE ⟨toPairs m g, hp_mem⟩
    refine ⟨σ, hσ, fun q hq => ?_⟩
    simp only [movDecode, List.mem_filterMap] at hq
    obtain ⟨q0, hq0, hq0_eq⟩ := hq
    split_ifs at hq0_eq with hq0_in
    · obtain rfl := Option.some.inj hq0_eq
      dsimp only
      have h1 : ∀ t (ht : t ∈ nmA v' q0.1) i (hi : t.1 = some i),
          ∃ j, ∃ (hj : j < m), g.getD i none = some j ∧
            σ (ρ ⟨i, hseeds ⟨q0.1, hq0_in.1⟩ t ht i hi⟩) = ρ ⟨j, hj⟩ := by
        intro t ht i hi
        have hmemA : nmA v' q0.1 ∈ v' := by
          simp only [nmA, List.getD_eq_getElem _ _ (by omega : q0.1 < v'.length)]
          exact List.getElem_mem _
        have hdef := List.all_eq_true.mp (List.all_eq_true.mp hg_def _ hmemA) t ht
        rw [hi] at hdef
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hdef
        have hi_lt : i < m := hseeds ⟨q0.1, hq0_in.1⟩ t ht i hi
        have hj_mem : some j ∈ g := by
          rw [← hj, List.getD_eq_getElem _ _ (by omega : i < g.length)]
          exact List.getElem_mem _
        have hj_lt : j < m := by
          rcases List.mem_cons.mp (hg_vals _ hj_mem) with hc | hc
          · cases hc
          · obtain ⟨j', hj', he⟩ := List.mem_map.mp hc
            exact Option.some.inj he ▸ List.mem_range.mp hj'
        have hpair : (i, j) ∈ toPairs m g := by
          simp only [toPairs, List.mem_filterMap, List.mem_range]
          refine ⟨i, hi_lt, ?_⟩
          rw [hj]; rfl
        exact ⟨j, hj_lt, hj, hσE ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hpair⟩
      have h2 : ∀ t ∈ (nmA v' q0.1).map (renBy g), ∀ j, t.1 = some j → j < m := by
        intro t ht j hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        cases hu1 : u.1 with
        | none => simp [renBy, ren, hu1] at hj
        | some i =>
          obtain ⟨j', hj', hgj', -⟩ := h1 u hu i hu1
          simp only [renBy, ren, hu1, Option.map_some, hgj', Option.getD_some, Option.some.injEq] at hj
          exact hj ▸ hj'
      rw [ext_name, renOn_map_ren (hseeds ⟨q0.1, hq0_in.1⟩) h1,
        renOn_eq r h hρ h2 (hseeds ⟨q0.2.1, hq0_in.2⟩), pt_eq_iff]
      have hm0 := List.all_eq_true.mp hg_match q0 hq0
      simp only [hq0_in, and_self, ↓reduceIte, beq_iff_eq] at hm0
      rw [← hm0, decide_eq_true_iff]
  refine ⟨⟨hfacts, hmovs⟩, fun a => ?_⟩
  refine hasLen_of_length r h (renOn ρ (nmA v' a.val)) ?_
  rw [renOn, List.length_map]
  exact hlenA a

end


section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **Completeness of `cndShape`**: every `K`-bounded copy `x` of `jpat P` along `I` lies above
a `K`-bounded copy obtained from some `(v, D) ∈ cndShape P K` and a copy `ρ` of `D` along `I`. -/
theorem cndShape_complete (P : JDat) (K : ℕ) {x : Fin P.1.1 → (plus r h).Iter I}
    (hx : JCopB r h (jpat P) K x) :
    ∃ (v : List (Tm ℕ)) (D : Data) (ρ : Fin D.1 → I),
      (v, D) ∈ cndShape P K ∧
      StrictMono ρ ∧ Ext (rel D) ρ ∧
      (∀ a : Fin P.1.1, pt r h (renOn ρ (nmA v a.val)) ≤ x a) := by
  classical
  have hN : Within (· < bdN P.1) (jpat P).facts := within_bdN P.1
  obtain ⟨T', tab, hlenT', hlenA', hbounds, hy, hle⟩ := compress_jcopB r h hN hx
  let F : Finset I := suppT T'
  have hFcard : F.card ≤ P.1.1 * K := (suppT_card T').trans hlenT'
  have hM : ∀ l0 : List (ℕ × ℕ × Bool), ∃ (σ : I → I) (hσ : StrictMono σ),
      l0 ∈ P.2 → ∀ q ∈ movDecode P.1.1 l0,
        (plus r h).ext hσ (ptT r h T' q.1) = ptT r h T' q.2.1 ↔ q.2.2 = true := fun l0 => by
    by_cases hl0 : l0 ∈ P.2
    · obtain ⟨σ, hσ, H⟩ := hy.1.2 (movDecode P.1.1 l0) (List.mem_map_of_mem hl0)
      exact ⟨σ, hσ, fun _ => H⟩
    · exact ⟨id, strictMono_id, fun h => absurd h hl0⟩
  choose σ hσ Hσ using hM
  let S : Finset I := F ∪ P.2.toFinset.biUnion fun l0 => F.image (σ l0)
  have hScard : S.card ≤ P.1.1 * K * (1 + P.2.length) := by
    calc S.card
        ≤ F.card + (P.2.toFinset.biUnion fun l0 => F.image (σ l0)).card := Finset.card_union_le _ _
      _ ≤ F.card + ∑ l0 ∈ P.2.toFinset, (F.image (σ l0)).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ F.card + ∑ _l0 ∈ P.2.toFinset, F.card := Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
      _ = F.card + P.2.toFinset.card * F.card := by simp
      _ ≤ F.card + P.2.length * F.card := Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.toFinset_card_le _)) _
      _ = F.card * (1 + P.2.length) := by ring
      _ ≤ P.1.1 * K * (1 + P.2.length) := Nat.mul_le_mul_right _ hFcard
  let m := S.card
  let ρ : Fin m → I := S.orderEmbOfFin rfl
  have hρ : StrictMono ρ := (S.orderEmbOfFin rfl).strictMono
  have hsur : ∀ z ∈ S, ∃ i : Fin m, ρ i = z := fun z hz => by
    have : z ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hz
    exact this
  let idxOf (z : I) : ℕ := if hz : z ∈ S then (hsur z hz).choose.val else 0
  have hidx_lt {z : I} (hz : z ∈ S) : idxOf z < m := by
    simp only [idxOf, hz, dif_pos]; exact (hsur z hz).choose.2
  have hidx_eq {z : I} (hz : z ∈ S) : ρ ⟨idxOf z, hidx_lt hz⟩ = z := by
    simp only [idxOf, hz, dif_pos]; exact (hsur z hz).choose_spec
  have hρ_idx (i : Fin m) : idxOf (ρ i) = i.val := by
    have hmS : ρ i ∈ S := by
      have : ρ i ∈ Set.range (S.orderEmbOfFin rfl) := ⟨i, rfl⟩
      rwa [Finset.range_orderEmbOfFin] at this
    exact congrArg Fin.val (hρ.injective (hidx_eq hmS))
  -- Build v : List (Tm ℕ) of length P.1.1
  let backNm (e : Nm I) : Nm ℕ := (e.1.map idxOf, e.2)
  let v : List (Tm ℕ) := List.ofFn fun a : Fin P.1.1 => (nmT T' a).map backNm
  have hnmA_v (a : Fin P.1.1) : nmA v a.val = (nmT T' a).map backNm := by
    have hlt : a.val < v.length := by simp [v]
    rw [nmA, List.getD_eq_getElem _ _ hlt]
    simp [v]
  have hback_seeds (a : Fin P.1.1) : ∀ t ∈ nmA v a.val, ∀ i, t.1 = some i → i < m := by
    intro t ht i hi
    rw [hnmA_v] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    cases hu1 : u.1 with
    | none => simp [backNm, hu1] at hi
    | some z =>
      have hzF : z ∈ F := over_nmT (Finset.Subset.refl _) a u hu z hu1
      have hzS : z ∈ S := Finset.mem_union_left _ hzF
      simp only [backNm, hu1, Option.map_some, Option.some.injEq] at hi
      rw [← hi]
      exact hidx_lt hzS
  have hrenOn_v (a : Fin P.1.1) : renOn ρ (nmA v a.val) = nmT T' a := by
    rw [hnmA_v, renOn, List.map_map]
    conv_rhs => rw [← List.map_id (nmT T' a)]
    refine List.map_congr_left fun u hu => ?_
    cases hu1 : u.1 with
    | none =>
      simp only [Function.comp, backNm, hu1, Option.map_none, id_eq]
      exact Prod.ext hu1.symm rfl
    | some z =>
      have hzS : z ∈ S := Finset.mem_union_left _ (over_nmT (Finset.Subset.refl _) a u hu z hu1)
      have hlt : idxOf z < m := hidx_lt hzS
      simp only [Function.comp, backNm, hu1, Option.map_some, hlt, dif_pos, hidx_eq hzS]
      exact Prod.ext hu1.symm rfl
  have hv_words : v ∈ words (upto (monos (P.1.1 * K) (bdN P.1) m) K) P.1.1 := by
    refine mem_words.mpr ⟨by simp [v], fun L hL => ?_⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hL
    refine mem_upto.mpr ⟨by rw [List.length_map]; exact hlenA' a, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨y, hy, rfl, -⟩ := mem_nmT hu
    have hb := hbounds y hy
    refine List.mem_flatMap.mpr ⟨y.1.1.map idxOf, ?_, List.mem_map.mpr ⟨y.1.2,
      mem_upto.mpr ⟨hb.1, fun c hc => List.mem_range.mpr (hb.2 c hc)⟩, rfl⟩⟩
    cases hy1 : y.1.1 with
    | none => exact List.mem_cons_self
    | some z =>
      have hzS : z ∈ S := Finset.mem_union_left _ (over_T (Finset.Subset.refl _) hy z hy1)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨idxOf z, List.mem_range.mpr (hidx_lt hzS), rfl⟩)
  have hv_cp : IsCp P.1 v := by
    rw [isCp_iff r h P.1 v]
    have halk := alk_renOn r h hρ (fun a : Fin P.1.1 => nmA v a.val) hback_seeds
    intro f hf
    have h1 := halk f.1 (by cases f.1 <;> trivial)
    have h2 : (fun a : Fin P.1.1 => pt r h (renOn ρ (nmA v a.val))) = ptT r h T' :=
      funext fun a => by rw [hrenOn_v, ptT]
    rw [h2] at h1
    exact h1.trans (hy.1.1 f hf)
  -- Build partial maps g for each l0 ∈ P.2
  let mkG (l0 : List (ℕ × ℕ × Bool)) : List (Option ℕ) :=
    List.ofFn fun i : Fin m => if ρ i ∈ F then some (idxOf (σ l0 (ρ i))) else none
  let ds : List (List (Option ℕ)) := P.2.map mkG
  have hds_mem : ds ∈ cartProd (P.2.map fun l0 =>
      (words (none :: (List.range m).map some) m).filter fun g => allDefined v g && movMatch P.1.1 v l0 g) := by
    refine mem_cartProd.mpr ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun l0 hl0 => ?_
    rw [List.mem_filter, Bool.and_eq_true]
    have hmkG_get (i : Fin m) : (mkG l0).getD i.val none =
        if ρ i ∈ F then some (idxOf (σ l0 (ρ i))) else none := by
      have hlt : i.val < (mkG l0).length := by simp [mkG]
      rw [List.getD_eq_getElem _ _ hlt]
      simp [mkG]
    have hmkG_words : mkG l0 ∈ words (none :: (List.range m).map some) m := by
      refine mem_words.mpr ⟨by simp [mkG], fun o ho => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
      split_ifs with hiF
      · have himS : σ l0 (ρ i) ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨l0, List.mem_toFinset.mpr hl0, Finset.mem_image_of_mem _ hiF⟩)
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨idxOf (σ l0 (ρ i)), List.mem_range.mpr (hidx_lt himS), rfl⟩)
      · exact List.mem_cons_self
    have hmkG_def : allDefined v (mkG l0) = true := by
      rw [allDefined, List.all_eq_true]
      intro L hL
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hL
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      cases hu1 : u.1 with
      | none => simp [backNm, hu1]
      | some z =>
        have hzF : z ∈ F := over_nmT (Finset.Subset.refl _) a u hu z hu1
        have hzS : z ∈ S := Finset.mem_union_left _ hzF
        have hlt : idxOf z < m := hidx_lt hzS
        have hg := hmkG_get ⟨idxOf z, hlt⟩
        rw [hidx_eq hzS, if_pos hzF] at hg
        simp only [backNm, hu1, Option.map_some, hg, Option.isSome_some]
    have hmkG_match : movMatch P.1.1 v l0 (mkG l0) = true := by
      rw [movMatch, List.all_eq_true]
      intro q hq
      split_ifs with hqin
      · have hqmem : (⟨q.1, hqin.1⟩, ⟨q.2.1, hqin.2⟩, q.2.2) ∈ movDecode P.1.1 l0 := by
          simp only [movDecode, List.mem_filterMap]
          exact ⟨q, hq, by simp [hqin]⟩
        have hEq := Hσ l0 hl0 _ hqmem
        dsimp only at hEq
        have hstep : ∀ t (ht : t ∈ nmA v q.1) i (hi : t.1 = some i),
            ∃ j, ∃ (hj : j < m), (mkG l0).getD i none = some j ∧
              σ l0 (ρ ⟨i, hback_seeds ⟨q.1, hqin.1⟩ t ht i hi⟩) = ρ ⟨j, hj⟩ := by
          intro t ht i hi
          rw [hnmA_v ⟨q.1, hqin.1⟩] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          cases hu1 : u.1 with
          | none => simp [backNm, hu1] at hi
          | some z =>
            have hzF : z ∈ F := over_nmT (Finset.Subset.refl _) ⟨q.1, hqin.1⟩ u hu z hu1
            have hzS : z ∈ S := Finset.mem_union_left _ hzF
            have himS : σ l0 z ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨l0, List.mem_toFinset.mpr hl0, Finset.mem_image_of_mem _ hzF⟩)
            simp only [backNm, hu1, Option.map_some, Option.some.injEq] at hi
            subst hi
            refine ⟨idxOf (σ l0 z), hidx_lt himS, ?_, ?_⟩
            · have hg := hmkG_get ⟨idxOf z, hidx_lt hzS⟩
              rwa [hidx_eq hzS, if_pos hzF] at hg
            · rw [hidx_eq hzS, hidx_eq himS]
        have hseeds' : ∀ t ∈ (nmA v q.1).map (renBy (mkG l0)), ∀ j, t.1 = some j → j < m := by
          intro t ht j hj
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          cases hu1 : u.1 with
          | none => simp [renBy, ren, hu1] at hj
          | some i =>
            obtain ⟨j', hj', hgj', -⟩ := hstep u hu i hu1
            simp only [renBy, ren, hu1, Option.map_some, hgj', Option.getD_some, Option.some.injEq] at hj
            exact hj ▸ hj'
        have h1 : (plus r h).ext (hσ l0) (ptT r h T' ⟨q.1, hqin.1⟩) = ptT r h T' ⟨q.2.1, hqin.2⟩ ↔
            nrm ((nmA v q.1).map (renBy (mkG l0))) = nrm (nmA v q.2.1) := by
          rw [ptT, ptT, ← hrenOn_v ⟨q.1, hqin.1⟩, ← hrenOn_v ⟨q.2.1, hqin.2⟩, ext_name,
            renOn_map_ren (hback_seeds ⟨q.1, hqin.1⟩) hstep,
            renOn_eq r h hρ hseeds' (hback_seeds ⟨q.2.1, hqin.2⟩), pt_eq_iff]
        rw [h1] at hEq
        rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_iff]
        exact hEq
      · rfl
    exact ⟨hmkG_words, hmkG_def, hmkG_match⟩
  let D : Data := (m, ds.map (toPairs m))
  have hD_mem : (v, D) ∈ cndShape P K := by
    simp only [cndShape, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
      decide_eq_true_eq]
    exact ⟨m, by omega, v, ⟨hv_words, hv_cp⟩, ds, hds_mem, rfl⟩
  have hE : Ext (rel D) ρ := by
    rintro ⟨p, hp⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hg
    refine ⟨σ l0, hσ l0, fun i j hij => ?_⟩
    simp only [rel, toPairs, List.mem_filterMap, List.mem_range] at hij
    obtain ⟨i', hi', hsome⟩ := hij
    have hg' : (mkG l0).getD i' none = if ρ ⟨i', hi'⟩ ∈ F then some (idxOf (σ l0 (ρ ⟨i', hi'⟩))) else none := by
      have hlt : i' < (mkG l0).length := by simp [mkG, hi']
      rw [List.getD_eq_getElem _ _ hlt]
      simp [mkG]
    rw [hg'] at hsome
    split_ifs at hsome with hiF
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨rfl, ej⟩ := hsome
      have himS : σ l0 (ρ i) ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨l0, List.mem_toFinset.mpr hl0, Finset.mem_image_of_mem _ hiF⟩)
      have hj_eq : j = ⟨idxOf (σ l0 (ρ i)), hidx_lt himS⟩ := Fin.ext ej.symm
      rw [hj_eq, hidx_eq himS]
    · simp at hsome
  refine ⟨v, D, ρ, hD_mem, hρ, hE, fun a => ?_⟩
  rw [hrenOn_v a]
  exact hle a

/-- **Exact characterization of `K`-bounded occurrence along every ordinal `α`.** -/
theorem cndShape_iff (P : JDat) (K : ℕ) (α : Ordinal.{v}) :
    (∃ x : Fin P.1.1 → (plus r h).Iter (Iio α), JCopB r h (jpat P) K x) ↔
    ∃ p ∈ cndShape P K, Along α (rel p.2) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, D, ρ, hmem, hρ, hE, -⟩ := cndShape_complete r h P K hx
    exact ⟨(v, D), hmem, ⟨ρ, hρ, hE⟩⟩
  · rintro ⟨⟨v, D⟩, hmem, ⟨ρ, hρ, hE⟩⟩
    exact ⟨_, cndShape_sound r h P K hmem hρ hE⟩

end

/-! ## Section 4: Decision procedures and minimal-copy listing -/

/-- Decide `K`-bounded occurrence of `jpat P` along `ω^r` (for `r = 1`, along `ω`). -/
def occBoundedPow (r : ℕ) (P : JDat) (K : ℕ) : Bool :=
  (cndShape P K).any fun p => decide (MainMeasMov.OccursPow r p.2)

/-- Decide `K`-bounded occurrence of `jpat P` along every ordinal `α ≥ ω^ω`. -/
def occBoundedHigh (P : JDat) (K : ℕ) : Bool :=
  (cndShape P K).any fun p => decide (MainMeasMov.OccursPow (p.2.1 + 1) p.2)

/-- Apply a list-encoded seed map `ρ : List ℕ` to a tuple of `Tm ℕ`. -/
def applySeeds (v : List (Tm ℕ)) (ρ : List ℕ) : List (Tm ℕ) :=
  v.map fun L => L.map (ren fun i => ρ.getD i 0)

/-- Finite candidate cover of minimal `K`-bounded copies of `jpat P` along `ω`. -/
def candMinBounded (P : JDat) (K : ℕ) : List (List (Tm ℕ)) :=
  (cndShape P K).flatMap fun p =>
    (MainMeasMov.minCopies p.2).map fun ρ => applySeeds p.1 ρ

/-- Exact finite list of minimal `K`-bounded copies of `jpat P` along `ω`. -/
def minBounded (P : JDat) (K : ℕ) : List (List (Tm ℕ)) :=
  let C := candMinBounded P K
  C.filter fun v => C.all fun w => decide (Le P.1.1 w v → Le P.1.1 v w)

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **`occBoundedPow` is exact along `ω^k` (`k ≥ 0`, in particular `ω` at `k = 1`).** -/
theorem occBoundedPow_iff (k : ℕ) (P : JDat) (K : ℕ) :
    occBoundedPow k P K = true ↔
    ∃ x : Fin P.1.1 → (plus r h).Iter (Iio (W.{v} k)), JCopB r h (jpat P) K x := by
  rw [occBoundedPow, List.any_eq_true, cndShape_iff r h P K (W.{v} k)]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [decide_eq_true_iff, MainMeasMov.occursPow_iff k p.2]

/-- **`occBoundedPow 1` is exact along `ℕ` (`ω`).** -/
theorem occBoundedOmega_iff (P : JDat) (K : ℕ) :
    occBoundedPow 1 P K = true ↔
    ∃ x : Fin P.1.1 → (plus r h).Iter ℕ, JCopB r h (jpat P) K x := by
  rw [occBoundedPow, List.any_eq_true]
  constructor
  · rintro ⟨⟨v, D⟩, hmem, hocc⟩
    rw [decide_eq_true_iff, MainMeasMov.occursPow_iff.{0} 1 D] at hocc
    obtain ⟨ρ, hρ, hE⟩ := hocc
    have hw1 : W.{0} 1 = ω := by simp [W]
    let e : Iio (W.{0} 1) ≃o ℕ :=
      (OrderIso.setCongr _ _ (congrArg Iio hw1)).trans MainBench.natIso.{0}.symm
    have hρ' : StrictMono (e ∘ ρ) := e.strictMono.comp hρ
    have hE' : Ext (rel D) (e ∘ ρ) := (MainBench.ext_iso e (rel D) ρ).mpr hE
    exact ⟨_, cndShape_sound r h P K hmem hρ' hE'⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, D, ρ, hmem, hρ, hE, -⟩ := cndShape_complete r h P K hx
    refine ⟨(v, D), hmem, decide_eq_true_iff.mpr ((MainMeasMov.occursPow_iff.{0} 1 D).mpr ?_)⟩
    have hw1 : W.{0} 1 = ω := by simp [W]
    let e : ℕ ≃o Iio (W.{0} 1) :=
      MainBench.natIso.{0}.trans (OrderIso.setCongr _ _ (congrArg Iio hw1.symm))
    exact ⟨e ∘ ρ, e.strictMono.comp hρ, (MainBench.ext_iso e (rel D) ρ).mpr hE⟩

/-- **`occBoundedHigh` is exact along every ordinal `α ≥ ω^ω` (stabilization).** -/
theorem occBoundedHigh_iff {α : Ordinal.{v}} (hα : (ω : Ordinal.{v}) ^ (ω : Ordinal.{v}) ≤ α)
    (P : JDat) (K : ℕ) :
    occBoundedHigh P K = true ↔
    ∃ x : Fin P.1.1 → (plus r h).Iter (Iio α), JCopB r h (jpat P) K x := by
  rw [occBoundedHigh, List.any_eq_true, cndShape_iff r h P K α]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [decide_eq_true_iff, MainMeasMov.occursPow_iff.{v} (p.2.1 + 1) p.2]
  constructor
  · intro ha
    refine MainMeasMov.along_mono ?_ ha
    simp only [W]
    rw [← Ordinal.opow_natCast]
    exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.natCast_lt_omega0 (p.2.1 + 1)).le).trans hα
  · intro ha
    exact MainMeasMov.along_pow (by omega) (MainMeasMov.Along.good (α := α) ha)

theorem applySeeds_pts {P : JDat} {K : ℕ} {v : List (Tm ℕ)} {D : Data}
    (hmem : (v, D) ∈ cndShape P K) (ρ : Fin D.1 → ℕ) :
    pts r h P.1.1 (applySeeds v (List.ofFn ρ)) =
    fun a => pt r h (renOn ρ (nmA v a.val)) := by
  rcases D with ⟨m', ps⟩
  simp only [cndShape, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    decide_eq_true_eq] at hmem
  obtain ⟨m, _, v', ⟨hv', _⟩, ds, _, heq⟩ := hmem
  obtain ⟨hveq, hDeq⟩ := Prod.mk.inj heq
  obtain ⟨hm, hps⟩ := Prod.mk.inj hDeq
  subst hveq; subst hm; subst hps
  obtain ⟨hvlen, hvmems⟩ := mem_words.mp hv'
  funext a
  simp only [pts, nmA, applySeeds]
  have ha : a.val < v'.length := by omega
  rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_map, List.getD_eq_getElem _ _ ha]
  congr 1
  simp only [renOn]
  refine List.map_congr_left fun t ht => ?_
  have hmon := (mem_upto.mp (hvmems _ (List.getElem_mem ha))).2 t ht
  simp only [monos, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hmon
  obtain ⟨o, ho, l, _, e⟩ := hmon
  rw [← e]
  rcases ho with rfl | ⟨i, hi, rfl⟩
  · rfl
  · simp only [ren, Option.map_some, hi, dif_pos,
      List.getD_eq_getElem _ _ (by simp [hi] : i < (List.ofFn ρ).length), List.getElem_ofFn]

theorem candMinBounded_sound (P : JDat) (K : ℕ) {w : List (Tm ℕ)} (hw : w ∈ candMinBounded P K) :
    JCopB r h (jpat P) K (pts r h P.1.1 w) := by
  simp only [candMinBounded, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨⟨v, D⟩, hmem, ρl, hρl, rfl⟩ := hw
  obtain ⟨ρ, rfl, hmin⟩ := (MainMeasMov.minCopies_iff D ρl).mp hρl
  rw [applySeeds_pts r h hmem ρ]
  exact cndShape_sound r h P K hmem hmin.prop.1 hmin.prop.2

theorem candMinBounded_below (P : JDat) (K : ℕ) {x : Fin P.1.1 → (plus r h).Iter ℕ}
    (hx : JCopB r h (jpat P) K x) :
    ∃ w ∈ candMinBounded P K, ∀ a, pts r h P.1.1 w a ≤ x a := by
  obtain ⟨v, ⟨m', ps⟩, ρ, hmem, hρ, hE, hle⟩ := cndShape_complete r h P K hx
  obtain ⟨ρ', hρ'le, hρ'mem⟩ := MainMeasMov.minCopies_below (m', ps) ρ hρ hE
  refine ⟨applySeeds v (List.ofFn ρ'), ?_, fun a => ?_⟩
  · simp only [candMinBounded, List.mem_flatMap, List.mem_map]
    exact ⟨(v, (m', ps)), hmem, List.ofFn ρ', hρ'mem, rfl⟩
  · rw [applySeeds_pts r h hmem ρ']
    refine le_trans ?_ (hle a)
    simp only [cndShape, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hmem
    obtain ⟨m, _, v', ⟨hv', _⟩, ds, _, heq⟩ := hmem
    obtain ⟨hveq, hDeq⟩ := Prod.mk.inj heq
    obtain ⟨hm, hps⟩ := Prod.mk.inj hDeq
    subst hveq; subst hm; subst hps
    obtain ⟨hvlen, hvmems⟩ := mem_words.mp hv'
    have hseeds : ∀ t ∈ nmA v' a.val, ∀ i, t.1 = some i → i < m := by
      intro t ht i hi
      have hmemA : nmA v' a.val ∈ v' := by
        simp only [nmA, List.getD_eq_getElem _ _ (by omega : a.val < v'.length)]
        exact List.getElem_mem _
      have hmon := (mem_upto.mp (hvmems _ hmemA)).2 t ht
      simp only [monos, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hmon
      obtain ⟨o, ho, l, _, e⟩ := hmon
      rw [← e] at hi
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · simp at hi
      · exact Option.some.inj hi ▸ hj
    have he1 : renOn ρ' (nmA v' a.val) = (nmA v' a.val).map (ren fun i => if hi : i < m then ρ' ⟨i, hi⟩ else 0) := by
      refine List.map_congr_left fun t ht => ?_
      cases h1 : t.1 with
      | none => simp [ren, h1]
      | some i => simp [ren, h1, hseeds t ht i h1]
    have he2 : renOn ρ (nmA v' a.val) = (nmA v' a.val).map (ren fun i => if hi : i < m then ρ ⟨i, hi⟩ else 0) := by
      refine List.map_congr_left fun t ht => ?_
      cases h1 : t.1 with
      | none => simp [ren, h1]
      | some i => simp [ren, h1, hseeds t ht i h1]
    dsimp only
    rw [he1, he2]
    refine ren_mono r h (fun i => ?_) _
    split_ifs with hi
    · exact hρ'le ⟨i, hi⟩
    · exact le_rfl

/-- **Every listed element of `minBounded P K` is a minimal `K`-bounded copy along `ω`.** -/
theorem minBounded_sound (P : JDat) (K : ℕ) {v : List (Tm ℕ)} (hv : v ∈ minBounded P K) :
    Minimal (JCopB r h (jpat P) K) (pts r h P.1.1 v) := by
  simp only [minBounded, List.mem_filter, List.all_eq_true, decide_eq_true_iff] at hv
  obtain ⟨hvC, hmin⟩ := hv
  refine ⟨candMinBounded_sound r h P K hvC, fun y hy hyle => ?_⟩
  obtain ⟨w, hwC, hwle⟩ := candMinBounded_below r h P K hy
  have hwv : Le P.1.1 w v := (le_iff r h w v).mpr fun a => (hwle a).trans (hyle a)
  have hvw : Le P.1.1 v w := hmin w hwC hwv
  exact fun a => ((le_iff r h v w).mp hvw a).trans (hwle a)

/-- **Every minimal `K`-bounded copy along `ω` appears in `minBounded P K`.** -/
theorem minBounded_complete (P : JDat) (K : ℕ) {x : Fin P.1.1 → (plus r h).Iter ℕ}
    (hx : Minimal (JCopB r h (jpat P) K) x) :
    ∃ v ∈ minBounded P K, pts r h P.1.1 v = x := by
  obtain ⟨v, hvC, hvle⟩ := candMinBounded_below r h P K hx.prop
  have hxv : ∀ a, x a ≤ pts r h P.1.1 v a := hx.le_of_le (candMinBounded_sound r h P K hvC) hvle
  have heq : pts r h P.1.1 v = x := funext fun a => le_antisymm (hvle a) (hxv a)
  refine ⟨v, ?_, heq⟩
  simp only [minBounded, List.mem_filter, List.all_eq_true, decide_eq_true_iff]
  refine ⟨hvC, fun w hwC hwv => (le_iff r h v w).mpr ?_⟩
  have hw_le_x : ∀ a, pts r h P.1.1 w a ≤ x a := fun a => ((le_iff r h w v).mp hwv a).trans (hvle a)
  have hx_le_w := hx.le_of_le (candMinBounded_sound r h P K hwC) hw_le_x
  exact fun a => (hvle a).trans (hx_le_w a)

/-- **Combined characterization of `minBounded P K`.** -/
theorem minBounded_iff (P : JDat) (K : ℕ) (x : Fin P.1.1 → (plus r h).Iter ℕ) :
    Minimal (JCopB r h (jpat P) K) x ↔ ∃ v ∈ minBounded P K, pts r h P.1.1 v = x :=
  ⟨minBounded_complete r h P K, fun ⟨_, hv, heq⟩ => heq ▸ minBounded_sound r h P K hv⟩

/-- **Every `K`-bounded copy along `ω` lies above a listed minimal copy in `minBounded P K`.** -/
theorem minBounded_below (P : JDat) (K : ℕ) {x : Fin P.1.1 → (plus r h).Iter ℕ}
    (hx : JCopB r h (jpat P) K x) :
    ∃ v ∈ minBounded P K, ∀ a, pts r h P.1.1 v a ≤ x a := by
  classical
  obtain ⟨w0, hw0C, hw0le⟩ := candMinBounded_below r h P K hx
  let S : Finset (List (Tm ℕ)) := (candMinBounded P K).toFinset.filter fun w => ∀ a, pts r h P.1.1 w a ≤ x a
  have hS_sub : ∀ n u, u ∈ S → (S.filter fun w => ∀ a, pts r h P.1.1 w a ≤ pts r h P.1.1 u a).card ≤ n →
      ∃ v ∈ S, (∀ a, pts r h P.1.1 v a ≤ pts r h P.1.1 u a) ∧
      ∀ w ∈ S, (∀ a, pts r h P.1.1 w a ≤ pts r h P.1.1 v a) → ∀ a, pts r h P.1.1 v a ≤ pts r h P.1.1 w a := by
    intro n
    induction n with
    | zero =>
      intro u hu hcard
      have hu' : u ∈ S.filter fun w => ∀ a, pts r h P.1.1 w a ≤ pts r h P.1.1 u a :=
        Finset.mem_filter.mpr ⟨hu, fun _ => le_rfl⟩
      exact absurd (Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨u, hu'⟩) hcard) (Nat.lt_irrefl 0)
    | succ n ih =>
      intro u hu hcard
      by_cases hmin : ∀ w ∈ S, (∀ a, pts r h P.1.1 w a ≤ pts r h P.1.1 u a) →
          ∀ a, pts r h P.1.1 u a ≤ pts r h P.1.1 w a
      · exact ⟨u, hu, fun _ => le_rfl, hmin⟩
      · push Not at hmin
        obtain ⟨w, hwS, hwle, a0, hlt⟩ := hmin
        have hss : (S.filter fun z => ∀ a, pts r h P.1.1 z a ≤ pts r h P.1.1 w a) ⊂
            (S.filter fun z => ∀ a, pts r h P.1.1 z a ≤ pts r h P.1.1 u a) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, Finset.mem_filter.mpr ⟨hu, fun _ => le_rfl⟩, ?_⟩
            simp only [Finset.mem_filter, not_and, not_forall, not_le]
            exact fun _ => ⟨a0, hlt⟩
          · intro z hz
            obtain ⟨hzS, hzle⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzS, fun a => (hzle a).trans (hwle a)⟩
        have hcard' : (S.filter fun z => ∀ a, pts r h P.1.1 z a ≤ pts r h P.1.1 w a).card ≤ n :=
          Nat.le_of_lt_succ ((Finset.card_lt_card hss).trans_le hcard)
        obtain ⟨v, hvS, hvle, hvmin⟩ := ih w hwS hcard'
        exact ⟨v, hvS, fun a => (hvle a).trans (hwle a), hvmin⟩
  have hw0S : w0 ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw0C, hw0le⟩
  obtain ⟨v, hvS, -, hvmin⟩ := hS_sub _ w0 hw0S le_rfl
  obtain ⟨hvC, hvle⟩ := Finset.mem_filter.mp hvS
  refine ⟨v, ?_, hvle⟩
  simp only [minBounded, List.mem_filter, List.all_eq_true, decide_eq_true_iff]
  refine ⟨List.mem_toFinset.mp hvC, fun w hwC hwv => (le_iff r h v w).mpr ?_⟩
  have hwle : ∀ b, pts r h P.1.1 w b ≤ pts r h P.1.1 v b := (le_iff r h w v).mp hwv
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwC, fun b => (hwle b).trans (hvle b)⟩
  exact hvmin w hwS hwle

end

/-! ## Section 5: Primitive recursiveness of all decision and listing programs -/

theorem list_filter_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have hpred : PrimrecPred fun z : α × β => p z.1 z.2 = true :=
    PrimrecPred.of_eq (Primrec.eq.comp hp (Primrec.const true)) fun _ => Iff.rfl
  refine (Primrec.list_flatMap hf ((Primrec.ite hpred
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])).to₂)).of_eq fun a => ?_
  generalize f a = L
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases p a b <;> simp

theorem cartProd_primrec {A : Type} [Primcodable A] :
    Primrec (cartProd : List (List A) → List (List A)) := by
  have step : Primrec₂ fun (_ : List (List A)) (p : List A × List (List A) × List (List A)) =>
      p.1.flatMap fun x => p.2.2.map fun ys => x :: ys := by
    refine Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) ?_
    refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) ?_
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) step).of_eq fun Ls => ?_
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    exact congrArg (fun M => L.flatMap fun x => M.map (x :: ·)) ih

theorem monos_primrec : Primrec fun q : (ℕ × ℕ) × ℕ => monos q.1.1 q.1.2 q.2 := by
  unfold monos
  have hopts : Primrec fun q : (ℕ × ℕ) × ℕ => (none : Option ℕ) :: (List.range q.2).map some :=
    Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.option_some.comp Primrec.snd))
  have hexps : Primrec fun q : ((ℕ × ℕ) × ℕ) × Option ℕ =>
      upto (List.range (pb q.1.1.1 q.1.1.2)) (lb q.1.1.1 q.1.1.2) :=
    upto_primrec.comp
      (Primrec.list_range.comp (pb_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (lb_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  refine Primrec.list_flatMap hopts ?_
  exact Primrec.list_map hexps (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem list_getD_primrec {A : Type} [Primcodable A] (d : A) :
    Primrec₂ fun (L : List A) (i : ℕ) => L.getD i d := by
  have h : Primrec fun q : List A × ℕ => (q.1[q.2]?).getD d :=
    (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const d)
      Primrec₂.right).of_eq fun q => by cases q.1[q.2]? <;> rfl
  exact h.of_eq fun q => by simp [List.getD_eq_getElem?_getD]

theorem allDefined_primrec : Primrec₂ allDefined := by
  have hinner : Primrec fun q : (List (Tm ℕ) × List (Option ℕ)) × Tm ℕ =>
      q.2.all fun t => match t.1 with | none => true | some i => (q.1.2.getD i none).isSome := by
    have hf : Primrec fun p : ((List (Tm ℕ) × List (Option ℕ)) × Tm ℕ) × Nm ℕ =>
        match p.2.1 with | none => true | some i => (p.1.1.2.getD i none).isSome := by
      have hsome : Primrec₂ fun (p : ((List (Tm ℕ) × List (Option ℕ)) × Tm ℕ) × Nm ℕ) (i : ℕ) =>
          (p.1.1.2.getD i none).isSome :=
        Primrec.option_isSome.comp
          ((list_getD_primrec (none : Option ℕ)).comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
      exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const true) hsome).of_eq
        fun p => by cases p.2.1 <;> rfl
    have hR : PrimrecPred fun p : ((List (Tm ℕ) × List (Option ℕ)) × Tm ℕ) × Nm ℕ =>
        (match p.2.1 with | none => true | some i => (p.1.1.2.getD i none).isSome) = true :=
      PrimrecPred.of_eq (Primrec.eq.comp hf (Primrec.const true)) fun _ => Iff.rfl
    have h1 := pr_all (f := fun q : (List (Tm ℕ) × List (Option ℕ)) × Tm ℕ => q.2)
      (P := fun q t => (match t.1 with | none => true | some i => (q.1.2.getD i none).isSome) = true)
      Primrec.snd hR
    exact h1.decide.of_eq fun q => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
  have hR2 : PrimrecPred fun p : (List (Tm ℕ) × List (Option ℕ)) × Tm ℕ =>
      (p.2.all fun t => match t.1 with | none => true | some i => (p.1.2.getD i none).isSome) = true :=
    PrimrecPred.of_eq (Primrec.eq.comp hinner (Primrec.const true)) fun _ => Iff.rfl
  have houter := pr_all (f := fun q : List (Tm ℕ) × List (Option ℕ) => q.1)
    (P := fun q L => (L.all fun t => match t.1 with | none => true | some i => (q.2.getD i none).isSome) = true)
    Primrec.fst hR2
  exact houter.decide.of_eq fun q => by
    rw [allDefined, Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]

theorem renBy_primrec : Primrec₂ renBy := by
  have hf : Primrec fun q : (List (Option ℕ) × Nm ℕ) × ℕ => (q.1.1.getD q.2 none).getD 0 :=
    (Primrec.option_casesOn
      ((list_getD_primrec (none : Option ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0) Primrec₂.right).of_eq fun q => by
      dsimp only; cases q.1.1.getD q.2 none <;> rfl
  have ho : Primrec fun q : List (Option ℕ) × Nm ℕ => q.2.1.map fun i => (q.1.getD i none).getD 0 :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const none)
      (Primrec.option_some.comp hf).to₂).of_eq fun q => by cases q.2.1 <;> rfl
  exact (Primrec.pair ho (Primrec.snd.comp Primrec.snd)).of_eq fun q => by
    cases q.2 with | mk o l => cases o <;> rfl

theorem movMatch_primrec :
    Primrec fun q : ((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ) =>
      movMatch q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hitem : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
      if p.2.1 < p.1.1.1.1 ∧ p.2.2.1 < p.1.1.1.1 then
        decide (nrm ((nmA p.1.1.1.2 p.2.1).map (renBy p.1.2)) = nrm (nmA p.1.1.1.2 p.2.2.1)) == p.2.2.2
      else true := by
    have hlt1 : PrimrecPred fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        p.2.1 < p.1.1.1.1 :=
      pr_lt (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hlt2 : PrimrecPred fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        p.2.2.1 < p.1.1.1.1 :=
      pr_lt (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hcond : PrimrecPred fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        p.2.1 < p.1.1.1.1 ∧ p.2.2.1 < p.1.1.1.1 := hlt1.and hlt2
    have hnm1 : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        nmA p.1.1.1.2 p.2.1 :=
      nmA_primrec (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.fst.comp Primrec.snd)
    have hnm2 : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        nmA p.1.1.1.2 p.2.2.1 :=
      nmA_primrec (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hmap : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        (nmA p.1.1.1.2 p.2.1).map (renBy p.1.2) :=
      Primrec.list_map hnm1 (renBy_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    have heq : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        decide (nrm ((nmA p.1.1.1.2 p.2.1).map (renBy p.1.2)) = nrm (nmA p.1.1.1.2 p.2.2.1)) :=
      (Primrec.eq.comp (nrm_pr.comp hmap) (nrm_pr.comp hnm2)).decide
    have hbeq : Primrec fun p : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
        (decide (nrm ((nmA p.1.1.1.2 p.2.1).map (renBy p.1.2)) = nrm (nmA p.1.1.1.2 p.2.2.1)) == p.2.2.2) :=
      (Primrec.eq.comp heq (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).decide.of_eq fun p => by
        cases decide (nrm ((nmA p.1.1.1.2 p.2.1).map (renBy p.1.2)) = nrm (nmA p.1.1.1.2 p.2.2.1)) <;>
        cases p.2.2.2 <;> rfl
    exact Primrec.ite hcond hbeq (Primrec.const true)
  have hR : PrimrecPred fun z : (((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ)) × (ℕ × ℕ × Bool) =>
      (if z.2.1 < z.1.1.1.1 ∧ z.2.2.1 < z.1.1.1.1 then
        decide (nrm ((nmA z.1.1.1.2 z.2.1).map (renBy z.1.2)) = nrm (nmA z.1.1.1.2 z.2.2.1)) == z.2.2.2
      else true) = true :=
    PrimrecPred.of_eq (Primrec.eq.comp hitem (Primrec.const true)) fun _ => Iff.rfl
  have hall := pr_all (f := fun q : ((ℕ × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ) => q.1.2)
    (P := fun q p => (if p.1 < q.1.1.1 ∧ p.2.1 < q.1.1.1 then
        decide (nrm ((nmA q.1.1.2 p.1).map (renBy q.2)) = nrm (nmA q.1.1.2 p.2.1)) == p.2.2
      else true) = true)
    (Primrec.snd.comp Primrec.fst) hR
  exact hall.decide.of_eq fun q => by
    rw [movMatch, Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]

theorem toPairs_primrec : Primrec₂ toPairs := by
  unfold toPairs
  have hf : Primrec fun p : (ℕ × List (Option ℕ)) × ℕ => (p.1.2.getD p.2 none).map fun j => (p.2, j) :=
    (Primrec.option_casesOn
      ((list_getD_primrec (none : Option ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const none)
      (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun p => by
      dsimp only; cases p.1.2.getD p.2 none <;> rfl
  have hmap : Primrec fun q : ℕ × List (Option ℕ) =>
      (List.range q.1).flatMap fun i => match (q.2.getD i none).map fun j => (i, j) with | none => [] | some x => [x] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
    exact (Primrec.option_casesOn hf (Primrec.const [])
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).of_eq fun p => by
      dsimp only; cases (p.1.2.getD p.2 none).map fun j => (p.2, j) <;> rfl
  exact hmap.of_eq fun q => by
    dsimp only
    generalize List.range q.1 = L
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.flatMap_cons, List.filterMap_cons, ih]
      cases (q.2.getD i none).map fun j => (i, j) <;> simp

theorem hw_primrec : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    words (upto (monos (q.1.1.1 * q.1.2) q.1.1.2 q.2) q.1.2) q.1.1.1 := by
  have qn : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qN : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qK : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hmon : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ => monos (q.1.1.1 * q.1.2) q.1.1.2 q.2 :=
    monos_primrec.comp (Primrec.pair (Primrec.pair (Primrec.nat_mul.comp qn qK) qN) Primrec.snd)
  exact words_primrec.comp (upto_primrec.comp hmon qK) qn

theorem filter_isCp_primrec : Primrec fun q : Dat × List (List (Tm ℕ)) =>
    q.2.filter fun v => decide (IsCp q.1 v) := by
  have hcp : Primrec fun p : Dat × List (Tm ℕ) => decide (IsCp p.1 p.2) :=
    isCp_primrec.decide.of_eq fun p => by by_cases h : IsCp p.1 p.2 <;> simp [h]
  exact list_filter_primrec Primrec.snd (hcp.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

theorem hvs_primrec : Primrec fun p : (Dat × ℕ) × ℕ =>
    (words (upto (monos (p.1.1.1 * p.1.2) (bdN p.1.1) p.2) p.1.2) p.1.1.1).filter fun v => decide (IsCp p.1.1 v) := by
  have hp_dat : Primrec fun p : (Dat × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hp_n : Primrec fun p : (Dat × ℕ) × ℕ => p.1.1.1 := Primrec.fst.comp hp_dat
  have hp_K : Primrec fun p : (Dat × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hw : Primrec fun p : (Dat × ℕ) × ℕ =>
      words (upto (monos (p.1.1.1 * p.1.2) (bdN p.1.1) p.2) p.1.2) p.1.1.1 :=
    hw_primrec.comp (Primrec.pair (Primrec.pair (Primrec.pair hp_n (bdN_primrec.comp hp_dat)) hp_K) Primrec.snd)
  exact filter_isCp_primrec.comp (Primrec.pair hp_dat hw)

theorem hperL_primrec : Primrec fun u : ((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool) =>
    (words ((none : Option ℕ) :: (List.range u.1.1.2).map some) u.1.1.2).filter fun g =>
      allDefined u.1.2 g && movMatch u.1.1.1 u.1.2 u.2 g := by
  have hm : Primrec fun u : ((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool) => u.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmaps : Primrec fun u : ((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool) =>
      words ((none : Option ℕ) :: (List.range u.1.1.2).map some) u.1.1.2 :=
    words_primrec.comp (Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (Primrec.list_range.comp hm) (Primrec.option_some.comp Primrec.snd))) hm
  have hp1 : Primrec fun w : (((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ) =>
      allDefined w.1.1.2 w.2 && movMatch w.1.1.1.1 w.1.1.2 w.1.2 w.2 := by
    have h1 : PrimrecPred fun w : (((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ) =>
        allDefined w.1.1.2 w.2 = true :=
      PrimrecPred.of_eq (Primrec.eq.comp (allDefined_primrec.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (Primrec.const true)) fun _ => Iff.rfl
    have h2 : PrimrecPred fun w : (((ℕ × ℕ) × List (Tm ℕ)) × List (ℕ × ℕ × Bool)) × List (Option ℕ) =>
        movMatch w.1.1.1.1 w.1.1.2 w.1.2 w.2 = true :=
      PrimrecPred.of_eq (Primrec.eq.comp (movMatch_primrec.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)) (Primrec.const true)) fun _ => Iff.rfl
    exact (h1.and h2).decide.of_eq fun w => by
      cases hA : allDefined w.1.1.2 w.2 <;> cases hM : movMatch w.1.1.1.1 w.1.1.2 w.1.2 w.2 <;> simp
  exact list_filter_primrec hmaps hp1.to₂

theorem hgs_map_primrec : Primrec fun z : ((ℕ × ℕ) × List (List (ℕ × ℕ × Bool))) × List (Tm ℕ) =>
    (cartProd (z.1.2.map fun l =>
      (words ((none : Option ℕ) :: (List.range z.1.1.2).map some) z.1.1.2).filter fun g =>
        allDefined z.2 g && movMatch z.1.1.1 z.2 l g)).map fun ds =>
      (z.2, (z.1.1.2, ds.map (toPairs z.1.1.2))) := by
  have hperL : Primrec fun u : (((ℕ × ℕ) × List (List (ℕ × ℕ × Bool))) × List (Tm ℕ)) × List (ℕ × ℕ × Bool) =>
      (words ((none : Option ℕ) :: (List.range u.1.1.1.2).map some) u.1.1.1.2).filter fun g =>
        allDefined u.1.2 g && movMatch u.1.1.1.1 u.1.2 u.2 g :=
    hperL_primrec.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      Primrec.snd)
  have hgs : Primrec fun z : ((ℕ × ℕ) × List (List (ℕ × ℕ × Bool))) × List (Tm ℕ) =>
      cartProd (z.1.2.map fun l =>
        (words ((none : Option ℕ) :: (List.range z.1.1.2).map some) z.1.1.2).filter fun g =>
          allDefined z.2 g && movMatch z.1.1.1 z.2 l g) :=
    cartProd_primrec.comp (Primrec.list_map (Primrec.snd.comp Primrec.fst) hperL)
  refine Primrec.list_map hgs ?_
  refine Primrec.pair (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_)
  exact Primrec.list_map Primrec.snd
    (toPairs_primrec.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) Primrec.snd)

theorem cndShape_primrec : Primrec₂ cndShape := by
  have hsmax : Primrec fun q : JDat × ℕ => List.range (q.1.1.1 * q.2 * (1 + q.1.2.length) + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))))
  have hvs : Primrec fun p : (JDat × ℕ) × ℕ =>
      (words (upto (monos (p.1.1.1.1 * p.1.2) (bdN p.1.1.1) p.2) p.1.2) p.1.1.1.1).filter fun v => decide (IsCp p.1.1.1 v) :=
    hvs_primrec.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hinner : Primrec fun z : ((JDat × ℕ) × ℕ) × List (Tm ℕ) =>
      (cartProd (z.1.1.1.2.map fun l =>
        (words ((none : Option ℕ) :: (List.range z.1.2).map some) z.1.2).filter fun g =>
          allDefined z.2 g && movMatch z.1.1.1.1.1 z.2 l g)).map fun ds =>
        (z.2, (z.1.2, ds.map (toPairs z.1.2))) :=
    hgs_map_primrec.comp (Primrec.pair
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      Primrec.snd)
  exact (Primrec.list_flatMap hsmax (Primrec.list_flatMap hvs hinner)).of_eq fun q => rfl

/-- **`occBoundedPow` is primitive recursive in `(r, P, K)`.** -/
theorem occBoundedPow_primrec : Primrec fun q : ℕ × JDat × ℕ => occBoundedPow q.1 q.2.1 q.2.2 := by
  have hR : PrimrecPred fun z : (ℕ × JDat × ℕ) × (List (Tm ℕ) × Data) => MainMeasMov.OccursPow z.1.1 z.2.2 :=
    MainMeasMov.occursPow_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have h := pr_ex (f := fun q : ℕ × JDat × ℕ => cndShape q.2.1 q.2.2)
    (P := fun q p => MainMeasMov.OccursPow q.1 p.2)
    (cndShape_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) hR
  exact h.decide.of_eq fun q => by
    rw [occBoundedPow, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun _ => (decide_eq_true_iff).symm

/-- **`occBoundedHigh` is primitive recursive in `(P, K)`.** -/
theorem occBoundedHigh_primrec : Primrec₂ occBoundedHigh := by
  have hR : PrimrecPred fun z : (JDat × ℕ) × (List (Tm ℕ) × Data) => MainMeasMov.OccursPow (z.2.2.1 + 1) z.2.2 :=
    MainMeasMov.occursPow_primrec.comp
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h := pr_ex (f := fun q : JDat × ℕ => cndShape q.1 q.2)
    (P := fun _ p => MainMeasMov.OccursPow (p.2.1 + 1) p.2)
    cndShape_primrec hR
  exact h.decide.of_eq fun q => by
    rw [occBoundedHigh, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun _ => (decide_eq_true_iff).symm

theorem applySeeds_primrec : Primrec₂ applySeeds := by
  have hren : Primrec₂ fun (ρ : List ℕ) (t : Nm ℕ) => ren (fun i => ρ.getD i 0) t := by
    have ho : Primrec fun q : List ℕ × Nm ℕ => q.2.1.map fun i => q.1.getD i 0 :=
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const none)
        (Primrec.option_some.comp ((list_getD_primrec 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
        fun q => by cases q.2.1 <;> rfl
    exact (Primrec.pair ho (Primrec.snd.comp Primrec.snd)).of_eq fun q => by
      cases q.2 with | mk o l => cases o <;> rfl
  refine Primrec.list_map Primrec.fst ?_
  exact Primrec.list_map Primrec.snd
    (hren.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem candMinBounded_primrec : Primrec₂ candMinBounded := by
  refine Primrec.list_flatMap cndShape_primrec ?_
  refine Primrec.list_map (MainMeasMov.minCopies_primrec.comp (Primrec.snd.comp Primrec.snd)) ?_
  exact applySeeds_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

/-- **`minBounded` is primitive recursive in `(P, K)`.** -/
theorem minBounded_primrec : Primrec₂ minBounded := by
  have hR : PrimrecPred fun z : ((JDat × ℕ) × List (Tm ℕ)) × List (Tm ℕ) =>
      Le z.1.1.1.1.1 z.2 z.1.2 → Le z.1.1.1.1.1 z.1.2 z.2 :=
    pr_imp
      (le_primrec (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        Primrec.snd (Primrec.snd.comp Primrec.fst))
      (le_primrec (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hpred : Primrec₂ fun (q : JDat × ℕ) (v : List (Tm ℕ)) =>
      (candMinBounded q.1 q.2).all fun w => decide (Le q.1.1.1 w v → Le q.1.1.1 v w) :=
    (pr_all (f := fun z : (JDat × ℕ) × List (Tm ℕ) => candMinBounded z.1.1 z.1.2)
      (P := fun z w => Le z.1.1.1.1 w z.2 → Le z.1.1.1.1 z.2 w)
      (candMinBounded_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) hR).decide.of_eq
      fun z => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
        exact forall₂_congr fun _ _ => (decide_eq_true_iff).symm
  exact list_filter_primrec candMinBounded_primrec hpred

end LogicUnity.CrossRepo.GeminiMeasBothBounded

#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.jpat_jdatOf
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.compress_exp
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.compress_jcopB
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.cndShape_sound
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.cndShape_complete
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.cndShape_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.occBoundedPow_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.occBoundedOmega_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.occBoundedHigh_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.minBounded_sound
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.minBounded_complete
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.minBounded_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.minBounded_below
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.cndShape_primrec
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.occBoundedPow_primrec
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.occBoundedHigh_primrec
#print axioms LogicUnity.CrossRepo.GeminiMeasBothBounded.minBounded_primrec
