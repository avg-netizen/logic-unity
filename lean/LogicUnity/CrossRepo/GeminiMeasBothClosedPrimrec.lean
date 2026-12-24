import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-!
# Primitive recursive test for closed patterns with order, sums, and moving maps

Resolves open item #5 of `lanes/main/agents-2026-12-23/movers-sums/NOTE.md`
(sub-item of item #21 of `BLOCKED-OPUS56.md`, Stage 3 / ONE MEASURE):

* `JDat`: coded representation `Dat × List (List (ℕ × ℕ × Bool))` of an arbitrary
  pattern `JPat n` with signed facts and movers, with `jpat` / `jcode` (`jpat_jcode`).
* `ClosedJ : JDat → Prop`: a purely syntactic test on an arbitrary list of signed
  facts and movers (requiring no external `(D, v, N)` witness):
  1. `SeedOrd P.1`: `<` is decided on marked seeds and forms a strict weak order;
  2. `AllBuilt P.1`: every point is syntactically built from `0`, `1`, and marked seeds
     via `mul j` and `sum` in `tstage`, yielding canonical terms `termsOf P.1`;
  3. `IsCp P.1 (termsOf P.1)`: every signed fact agrees with `termsOf P.1`;
  4. `Closed (seedData P)`: the extracted seed-mover pattern is `Closed`;
  5. `MovsSent P`: every signed mover fact is decided by the positive seed pairs on `termsOf P.1`.
* `closedJ_primrec : PrimrecPred ClosedJ`.
* `closedJ_copy`, `closedJ_least`, `closedJ_along`, `closedJ_high`, `closedJ_occ_primrec`.
* `gen_closedJ`: every `gen r h D v N` (with `Closed D` and `Pw N (v ++ sds D.1)`) passes `ClosedJ`.
* `closedJ_in`: every copy of every `JPat` lies in a copy of a `ClosedJ` pattern containing it.
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext Along pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq pr_get)
open LogicUnity.CrossRepo.MainMeasBoth
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### 1. Coded patterns `JDat` -/

/-- Coded pattern of signed facts (`Dat`) and movers (lists of `(a, b, sign)`). -/
abbrev JDat := Dat × List (List (ℕ × ℕ × Bool))

/-- Decode one mover list to `Fin n × Fin n × Bool`. -/
def movx (n : ℕ) (l : List (ℕ × ℕ × Bool)) : List (Fin n × Fin n × Bool) :=
  l.filterMap fun q => if h : q.1 < n ∧ q.2.1 < n then some (⟨q.1, h.1⟩, ⟨q.2.1, h.2⟩, q.2.2) else none

theorem mem_movx {n : ℕ} {l : List (ℕ × ℕ × Bool)} {q : Fin n × Fin n × Bool} :
    q ∈ movx n l ↔ (q.1.val, q.2.1.val, q.2.2) ∈ l := by
  simp only [movx, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, s⟩, hq, e⟩
    split_ifs at e with h
    · rcases Option.some.inj e with rfl
      exact hq
  · intro hq
    refine ⟨(q.1.val, q.2.1.val, q.2.2), hq, ?_⟩
    simp [q.1.2, q.2.1.2]

/-- Decode `JDat` to `JPat P.1.1`. -/
def jpat (P : JDat) : JPat P.1.1 where
  facts := patx P.1
  movs := P.2.map (movx P.1.1)

/-- Encode any `JPat n` into `JDat`. -/
def jcode {n : ℕ} (Q : JPat n) : JDat :=
  ((n, Q.facts.map fun f => (codex f.1, f.2)),
   Q.movs.map fun l => l.map fun q => (q.1.val, q.2.1.val, q.2.2))

theorem jpat_jcode {n : ℕ} (Q : JPat n) : jpat (jcode Q) = Q := by
  cases Q with
  | mk facts movs =>
    simp only [jpat, jcode, patx_code, JPat.mk.injEq, true_and]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id movs]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp, movx, List.filterMap_map]
    conv_rhs => rw [← List.filterMap_some (l := l)]
    refine List.filterMap_congr fun q _ => ?_
    simp [q.1.2, q.2.1.2]

/-! ### 2. Syntactic fact queries and seed extraction -/

def HasLt (D : Dat) (a b : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ f.2 = s

def HasSum (D : Dat) (a b c : ℕ) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 1 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ f.1.2.2.2 = c ∧ f.2 = true

def HasClosed (D : Dat) (a : ℕ) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 2 ∧ f.1.2.1 = a ∧ f.2 = true

def HasOne (D : Dat) (a : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 3 ∧ f.1.2.1 = a ∧ f.2 = s

def HasInd (D : Dat) (a : ℕ) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 4 ∧ f.1.2.1 = a ∧ f.2 = true

instance (D : Dat) (a b : ℕ) (s : Bool) : Decidable (HasLt D a b s) := by unfold HasLt; infer_instance
instance (D : Dat) (a b c : ℕ) : Decidable (HasSum D a b c) := by unfold HasSum; infer_instance
instance (D : Dat) (a : ℕ) : Decidable (HasClosed D a) := by unfold HasClosed; infer_instance
instance (D : Dat) (a : ℕ) (s : Bool) : Decidable (HasOne D a s) := by unfold HasOne; infer_instance
instance (D : Dat) (a : ℕ) : Decidable (HasInd D a) := by unfold HasInd; infer_instance

/-- Point `a` is syntactically marked as a seed in `D`. -/
def IsSeedD (D : Dat) (a : ℕ) : Prop :=
  a < D.1 ∧ HasClosed D a ∧ HasInd D a ∧ HasOne D a false

instance (D : Dat) (a : ℕ) : Decidable (IsSeedD D a) := by unfold IsSeedD; infer_instance

/-- Point `b` is the least-index representative of its seed equivalence class. -/
def IsSeedRep (D : Dat) (b : ℕ) : Prop :=
  IsSeedD D b ∧ ∀ c < b, IsSeedD D c → HasLt D c b true ∨ HasLt D b c true

instance (D : Dat) (b : ℕ) : Decidable (IsSeedRep D b) := by unfold IsSeedRep; infer_instance

/-- `lt` on marked seeds is a strict weak order and incomparability is witnessed by `false`. -/
def SeedOrd (D : Dat) : Prop :=
  ∀ a < D.1, IsSeedD D a → ¬ HasLt D a a true ∧
    ∀ b < D.1, IsSeedD D b →
      (¬ HasLt D a b true → ¬ HasLt D b a true → HasLt D a b false ∧ HasLt D b a false) ∧
      ∀ c < D.1, IsSeedD D c →
        (HasLt D a b true → HasLt D b c true → HasLt D a c true) ∧
        (¬ HasLt D a b true → ¬ HasLt D b c true → ¬ HasLt D a c true)

/-- Canonical seed index of point `a`: number of distinct seed classes strictly below `a`. -/
def seedRank (D : Dat) (a : ℕ) : ℕ :=
  ((List.range D.1).filter fun b => decide (IsSeedRep D b ∧ HasLt D b a true)).length

/-- Total number of distinct seed classes in `D`. -/
def seedCount (D : Dat) : ℕ :=
  ((List.range D.1).filter fun b => decide (IsSeedRep D b)).length

theorem SeedOrd.irrefl {D : Dat} (h : SeedOrd D) {a : ℕ} (ha : IsSeedD D a) : ¬ HasLt D a a true :=
  (h a ha.1 ha).1

theorem SeedOrd.trans {D : Dat} (h : SeedOrd D) {a b c : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b) (hc : IsSeedD D c)
    (hab : HasLt D a b true) (hbc : HasLt D b c true) : HasLt D a c true :=
  ((h a ha.1 ha).2 b hb.1 hb).2 c hc.1 hc |>.1 hab hbc

theorem SeedOrd.neg_trans {D : Dat} (h : SeedOrd D) {a b c : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b) (hc : IsSeedD D c)
    (hab : ¬ HasLt D a b true) (hbc : ¬ HasLt D b c true) : ¬ HasLt D a c true :=
  ((h a ha.1 ha).2 b hb.1 hb).2 c hc.1 hc |>.2 hab hbc

theorem SeedOrd.asym {D : Dat} (h : SeedOrd D) {a b : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b)
    (hab : HasLt D a b true) : ¬ HasLt D b a true :=
  fun hba => h.irrefl ha (h.trans ha hb ha hab hba)

theorem SeedOrd.incomp_false {D : Dat} (h : SeedOrd D) {a b : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b)
    (h1 : ¬ HasLt D a b true) (h2 : ¬ HasLt D b a true) : HasLt D a b false ∧ HasLt D b a false :=
  ((h a ha.1 ha).2 b hb.1 hb).1 h1 h2

/-- Every marked seed has a canonical representative equivalent to it. -/
theorem exists_seedRep {D : Dat} (h : SeedOrd D) {a : ℕ} (ha : IsSeedD D a) :
    ∃ b, IsSeedRep D b ∧ ¬ HasLt D a b true ∧ ¬ HasLt D b a true := by
  classical
  have hex : ∃ b, IsSeedD D b ∧ ¬ HasLt D a b true ∧ ¬ HasLt D b a true :=
    ⟨a, ha, h.irrefl ha, h.irrefl ha⟩
  let b := Nat.find hex
  have hb := Nat.find_spec hex
  refine ⟨b, ⟨hb.1, fun c hcb hc => ?_⟩, hb.2.1, hb.2.2⟩
  by_contra hnc
  push Not at hnc
  have h1 : ¬ HasLt D a c true := h.neg_trans ha hb.1 hc hb.2.1 hnc.2
  have h2 : ¬ HasLt D c a true := h.neg_trans hc hb.1 ha hnc.1 hb.2.2
  exact Nat.find_min hex hcb ⟨hc, h1, h2⟩

theorem filter_length_lt_of_subset {A : Type*} [DecidableEq A] {l : List A} (nd : l.Nodup) {p q : A → Bool}
    (sub : ∀ x ∈ l, p x = true → q x = true) {x0 : A} (hx0 : x0 ∈ l) (hp0 : p x0 = false) (hq0 : q x0 = true) :
    (l.filter p).length < (l.filter q).length := by
  have hsub : (l.filter p).toFinset ⊂ (l.filter q).toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · rw [List.mem_toFinset, List.mem_filter] at hx ⊢
      exact ⟨hx.1, sub x hx.1 hx.2⟩
    · have m1 : x0 ∈ (l.filter q).toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx0, hq0⟩)
      rw [← heq, List.mem_toFinset, List.mem_filter] at m1
      rw [hp0] at m1
      exact Bool.noConfusion m1.2
  have c := Finset.card_lt_card hsub
  rwa [List.toFinset_card_of_nodup (nd.filter p), List.toFinset_card_of_nodup (nd.filter q)] at c

theorem seedRank_lt_seedCount (D : Dat) (a : ℕ) (h : SeedOrd D) (ha : IsSeedD D a) :
    seedRank D a < seedCount D := by
  obtain ⟨b, hb, h1, h2⟩ := exists_seedRep h ha
  refine filter_length_lt_of_subset List.nodup_range (fun x _ hx => ?_) (List.mem_range.mpr hb.1.1) ?_ ?_
  · simp only [decide_eq_true_eq] at hx ⊢; exact hx.1
  · simp only [decide_eq_false_iff_not]; exact fun k => h2 k.2
  · simp only [decide_eq_true_eq]; exact hb

theorem seedRank_congr {D : Dat} (h : SeedOrd D) {a b : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b)
    (h1 : ¬ HasLt D a b true) (h2 : ¬ HasLt D b a true) : seedRank D a = seedRank D b := by
  unfold seedRank
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [decide_eq_decide]
  refine and_congr_right fun hx => ⟨fun hxa => ?_, fun hxb => ?_⟩
  · by_contra hnb; exact h.neg_trans hx.1 hb ha hnb h2 hxa
  · by_contra hna; exact h.neg_trans hx.1 ha hb hna h1 hxb

theorem seedRank_lt_of_lt {D : Dat} (h : SeedOrd D) {a b : ℕ} (ha : IsSeedD D a) (hb : IsSeedD D b)
    (hab : HasLt D a b true) : seedRank D a < seedRank D b := by
  obtain ⟨a0, ha0, ha1, ha2⟩ := exists_seedRep h ha
  have ha0b : HasLt D a0 b true := by
    by_contra hnc; exact h.neg_trans ha ha0.1 hb ha1 hnc hab
  refine filter_length_lt_of_subset List.nodup_range (fun x _ hx => ?_) (List.mem_range.mpr ha0.1.1) ?_ ?_
  · simp only [decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, h.trans hx.1.1 ha hb hx.2 hab⟩
  · simp only [decide_eq_false_iff_not]; exact fun k => ha2 k.2
  · simp only [decide_eq_true_eq]; exact ⟨ha0, ha0b⟩

/-- Every canonical seed index `< seedCount D` is realized by a unique representative. -/
theorem exists_rep_of_seedRank {D : Dat} (h : SeedOrd D) {i : ℕ} (hi : i < seedCount D) :
    ∃ b, IsSeedRep D b ∧ seedRank D b = i := by
  classical
  let L := (List.range D.1).filter fun b => decide (IsSeedRep D b)
  let S : Finset ℕ := L.toFinset
  have hcard : S.card = seedCount D := List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have hmem (b : ℕ) : b ∈ S ↔ IsSeedRep D b := by
    simp only [S, L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hb => hb.1.1
  let f : S → Fin (seedCount D) := fun b => ⟨seedRank D b.1, seedRank_lt_seedCount D b.1 h ((hmem b.1).mp b.2).1⟩
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ra := (hmem a).mp ha
    have rb := (hmem b).mp hb
    have er : seedRank D a = seedRank D b := congrArg Fin.val heq
    apply Subtype.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hab | hba
    · rcases rb.2 a hab ra.1 with l | l
      · exact absurd er (ne_of_lt (seedRank_lt_of_lt h ra.1 rb.1 l))
      · exact absurd er (ne_of_gt (seedRank_lt_of_lt h rb.1 ra.1 l))
    · rcases ra.2 b hba rb.1 with l | l
      · exact absurd er (ne_of_gt (seedRank_lt_of_lt h rb.1 ra.1 l))
      · exact absurd er (ne_of_lt (seedRank_lt_of_lt h ra.1 rb.1 l))
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  obtain ⟨⟨b, hb⟩, heq⟩ := hbij.2 ⟨i, hi⟩
  exact ⟨b, (hmem b).mp hb, congrArg Fin.val heq⟩

/-! ### 3. Syntactic term extraction (`tstage`, `termsOf`, `AllBuilt`) -/

theorem mem_nrm_fst {I : Type*} [LinearOrder I] {L : Tm I} {u : Nm I} (hu : u ∈ nrm L) :
    ∃ v ∈ L, u.1 = v.1 := by
  induction L with
  | nil => simp [nrm] at hu
  | cons t L ih =>
    simp only [nrm, List.map_cons, List.foldr_cons] at hu
    rcases put_mem hu with rfl | h'
    · exact ⟨t, List.mem_cons_self, rfl⟩
    · obtain ⟨v, hv, e⟩ := ih h'
      exact ⟨v, List.mem_cons_of_mem _ hv, e⟩

theorem mem_mulN_fst {I : Type*} [LinearOrder I] {j : ℕ} {L : Tm I} {u : Nm I} (hu : u ∈ mulN j L) :
    ∃ v ∈ L, u.1 = v.1 := by
  simp only [mulN, List.mem_map] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨v, hv, e⟩ := mem_nrm_fst (List.mem_of_mem_take hw)
  exact ⟨v, hv, e⟩

/-- Lift a `Tm ℕ` whose seeds are all `< m` to `Tm (Fin m)` (works even when `m = 0`). -/
def liftTm {m : ℕ} : (L : Tm ℕ) → (∀ u ∈ L, ∀ i, u.1 = some i → i < m) → Tm (Fin m)
  | [], _ => []
  | (none, l) :: L, hL => (none, l) :: liftTm L fun u hu => hL u (List.mem_cons_of_mem _ hu)
  | (some i, l) :: L, hL =>
      (some ⟨i, hL (some i, l) List.mem_cons_self i rfl⟩, l) ::
        liftTm L fun u hu => hL u (List.mem_cons_of_mem _ hu)

theorem liftTm_val {m : ℕ} (L : Tm ℕ) (hL : ∀ u ∈ L, ∀ i, u.1 = some i → i < m) :
    (liftTm L hL).map (ren Fin.val) = L := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rcases u with ⟨_ | i, l⟩
    · simp only [liftTm, List.map_cons, ren, Option.map_none, List.cons.injEq, true_and]
      exact ih _
    · simp only [liftTm, List.map_cons, ren, Option.map_some, List.cons.injEq, true_and]
      exact ih _

theorem liftTm_ren {m : ℕ} {J : Type*} (ρ : Fin m → J) (ρ' : ℕ → J) (hρ' : ∀ i : Fin m, ρ' i.val = ρ i)
    (L : Tm ℕ) (hL : ∀ u ∈ L, ∀ i, u.1 = some i → i < m) :
    (liftTm L hL).map (ren ρ) = L.map (ren ρ') := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rcases u with ⟨_ | i, l⟩
    · simp only [liftTm, List.map_cons, ren, Option.map_none, List.cons.injEq, true_and]
      exact ih _
    · simp only [liftTm, List.map_cons, ren, Option.map_some, List.cons.injEq, Prod.mk.injEq, Option.some.injEq, and_true]
      exact ⟨(hρ' ⟨i, hL (some i, l) List.mem_cons_self i rfl⟩).symm, ih _⟩

section RenHelpers
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

theorem pt_nrm_ren {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ) {ρ' : ℕ → J} (hρ' : ∀ i : Fin m, ρ' i.val = ρ i)
    {L : Tm ℕ} (hL : ∀ u ∈ L, ∀ i, u.1 = some i → i < m) :
    pt r h ((nrm L).map (ren ρ')) = pt r h (L.map (ren ρ')) := by
  have hN : ∀ u ∈ nrm L, ∀ i, u.1 = some i → i < m := by
    intro u hu i hi
    obtain ⟨v, hv, e⟩ := mem_nrm_fst hu
    exact hL v hv i (e.symm.trans hi)
  rw [← liftTm_ren ρ ρ' hρ' (nrm L) hN, ← liftTm_ren ρ ρ' hρ' L hL, ren_eq r h hρ]
  rw [← ren_eq r h Fin.val_strictMono, liftTm_val, liftTm_val]
  exact (pt_eq_iff r h _ _).mpr (nrm_idem L)

theorem imul_pt_ren {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ) {ρ' : ℕ → J} (hρ' : ∀ i : Fin m, ρ' i.val = ρ i)
    (j : ℕ) {L : Tm ℕ} (hL : ∀ u ∈ L, ∀ i, u.1 = some i → i < m) :
    imul r h j (pt r h (L.map (ren ρ'))) = pt r h ((mulN j L).map (ren ρ')) := by
  have hM : ∀ u ∈ mulN j L, ∀ i, u.1 = some i → i < m := by
    intro u hu i hi
    obtain ⟨v, hv, e⟩ := mem_mulN_fst hu
    exact hL v hv i (e.symm.trans hi)
  rw [← liftTm_ren ρ ρ' hρ' L hL, ← liftTm_ren ρ ρ' hρ' (mulN j L) hM]
  let K : Fin 2 → Tm (Fin m) := ![liftTm L hL, liftTm (mulN j L) hM]
  have h1 : imul r h j (pt r h (K 0)) = pt r h (K 1) := by
    have a1 := alk_names r h Fin.val_strictMono K (.mul j 0 1) trivial
    change imul r h j (pt r h (K 0)) = pt r h (K 1) ↔
      imul r h j (pt r h ((K 0).map (ren Fin.val))) = pt r h ((K 1).map (ren Fin.val)) at a1
    rw [a1]
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, liftTm_val]
    exact imul_name r h j L
  have a2 := alk_names r h hρ K (.mul j 0 1) trivial
  exact a2.mp h1

theorem iadd_self_eq_zero {x : (plus r h).Iter J} (e : iadd r h x x = x) : x = pt r h [] := by
  by_contra ne
  obtain ⟨L, eL⟩ := all_named r h x
  rw [← eL, iadd_pt] at e
  obtain ⟨s, g, e1⟩ := sample_eq r h _ _ (supp L) e
  rw [ev_append] at e1
  have z : ev s L = 0 := add_left_cancel (e1.trans (add_zero _).symm)
  rw [← eL] at ne
  refine ne (le_antisymm (not_lt.mp fun c => ?_) (zero_le r h _))
  rw [lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
  exact lt_irrefl _ c

end RenHelpers

/-- First positive `mul j b a` fact in `D` whose source `b` is already built in `cur`. -/
def findMul (D : Dat) (cur : List (Option (Tm ℕ))) (a : ℕ) : Option (Tm ℕ) :=
  match (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
      (cur.getD f.1.2.1 none).isSome = true)).head? with
  | none => none
  | some f => (cur.getD f.1.2.1 none).map (mulN (f.1.1 - 5))

/-- First positive `sum b c a` fact in `D` whose summands `b, c` are already built in `cur`. -/
def findSum (D : Dat) (cur : List (Option (Tm ℕ))) (a : ℕ) : Option (Tm ℕ) :=
  match (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
      (cur.getD f.1.2.1 none).isSome = true ∧ (cur.getD f.1.2.2.1 none).isSome = true)).head? with
  | none => none
  | some f =>
    match cur.getD f.1.2.1 none, cur.getD f.1.2.2.1 none with
    | some t1, some t2 => some (nrm (t1 ++ t2))
    | _, _ => none

/-- One syntactic construction step for point `a`. -/
def tstepCell (D : Dat) (cur : List (Option (Tm ℕ))) (a : ℕ) : Option (Tm ℕ) :=
  match cur.getD a none with
  | some t => some t
  | none =>
    if HasSum D a a a then some []
    else if HasOne D a true then some [(none, [])]
    else if IsSeedD D a then some [(some (seedRank D a), [])]
    else match findMul D cur a with
    | some t => some t
    | none => findSum D cur a

/-- One syntactic construction round across all `a < D.1`. -/
def tstep (D : Dat) (cur : List (Option (Tm ℕ))) : List (Option (Tm ℕ)) :=
  (List.range D.1).map (tstepCell D cur)

/-- `k` rounds of syntactic term construction. -/
def tstage (D : Dat) : ℕ → List (Option (Tm ℕ))
  | 0 => List.replicate D.1 none
  | k + 1 => tstep D (tstage D k)

/-- The canonical term list extracted from `D` after `D.1` rounds. -/
def termsOf (D : Dat) : List (Tm ℕ) :=
  (tstage D D.1).map fun o => o.getD []

/-- Every point `< D.1` is syntactically built in `tstage D D.1`. -/
def AllBuilt (D : Dat) : Prop :=
  ∀ a < D.1, ((tstage D D.1).getD a none).isSome = true

theorem tstage_len (D : Dat) (k : ℕ) : (tstage D k).length = D.1 := by
  cases k <;> simp [tstage, tstep]

theorem termsOf_len (D : Dat) : (termsOf D).length = D.1 := by
  simp [termsOf, tstage_len]

theorem tstage_getD_succ (D : Dat) (k a : ℕ) (ha : a < D.1) :
    (tstage D (k + 1)).getD a none = tstepCell D (tstage D k) a := by
  simp [tstage, tstep, List.getD_eq_getElem?_getD, ha]

theorem tstage_mono (D : Dat) (k a : ℕ) (ha : a < D.1) (t : Tm ℕ)
    (ht : (tstage D k).getD a none = some t) : (tstage D (k + 1)).getD a none = some t := by
  rw [tstage_getD_succ D k a ha, tstepCell, ht]

theorem tstage_isSome_mono (D : Dat) (k a : ℕ) (ha : a < D.1)
    (h1 : ((tstage D k).getD a none).isSome = true) : ((tstage D (k + 1)).getD a none).isSome = true := by
  cases ht : (tstage D k).getD a none with
  | none => rw [ht] at h1; exact Bool.noConfusion h1
  | some t => rw [tstage_mono D k a ha t ht]; rfl

theorem tstage_eq_of_isSome_eq (D : Dat) (k : ℕ)
    (heq : ∀ a < D.1, ((tstage D (k + 1)).getD a none).isSome = ((tstage D k).getD a none).isSome) :
    tstage D (k + 1) = tstage D k := by
  refine List.ext_getElem (by rw [tstage_len, tstage_len]) fun a h1 h2 => ?_
  have ha : a < D.1 := by rwa [tstage_len] at h1
  have e : (tstage D (k + 1)).getD a none = (tstage D k).getD a none := by
    cases hk : (tstage D k).getD a none with
    | some t => exact tstage_mono D k a ha t hk
    | none =>
      have := heq a ha
      rw [hk] at this
      cases hnext : (tstage D (k + 1)).getD a none <;> simp_all
  simpa [List.getD_eq_getElem?_getD, h1, h2] using e

/-- By pigeonhole on `D.1` points, `tstage D D.1` is a fixed point of `tstep D`. -/
theorem tstage_fix (D : Dat) : tstage D (D.1 + 1) = tstage D D.1 := by
  let S (k : ℕ) : Finset ℕ := (Finset.range D.1).filter fun a => ((tstage D k).getD a none).isSome = true
  have hsub (k : ℕ) : S k ⊆ S (k + 1) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨ha.1, tstage_isSome_mono D k a ha.1 ha.2⟩
  have hcard_le (k : ℕ) : (S k).card ≤ D.1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hex : ∃ k ≤ D.1, S (k + 1) = S k := by
    by_contra hne
    push Not at hne
    have hgrow : ∀ k ≤ D.1 + 1, k ≤ (S k).card := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (S k).card < (S (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, Ne.symm (hne k (by omega))⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    have c1 := hgrow (D.1 + 1) le_rfl
    have c2 := hcard_le (D.1 + 1)
    omega
  obtain ⟨k, hk, hSk⟩ := hex
  have hfix : tstage D (k + 1) = tstage D k := by
    refine tstage_eq_of_isSome_eq D k fun a ha => ?_
    have m : a ∈ S (k + 1) ↔ a ∈ S k := by rw [hSk]
    simp only [S, Finset.mem_filter, Finset.mem_range, ha, true_and] at m
    exact Bool.eq_iff_iff.mpr m
  have hconst : ∀ m, tstage D (k + m) = tstage D k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show tstep D (tstage D (k + m)) = tstage D k
      rw [ih]
      exact hfix
  have e1 : D.1 = k + (D.1 - k) := by omega
  have e2 : D.1 + 1 = k + (D.1 - k + 1) := by omega
  rw [e2, hconst, ← hconst (D.1 - k), ← e1]

/-- Every seed index occurring in `tstage D k` is `< seedCount D`. -/
theorem tstage_seeds_lt (D : Dat) (h : SeedOrd D) (k : ℕ) :
    ∀ a < D.1, ∀ t, (tstage D k).getD a none = some t → ∀ u ∈ t, ∀ i, u.1 = some i → i < seedCount D := by
  induction k with
  | zero =>
    intro a ha t ht
    have : (tstage D 0).getD a none = none := by simp [tstage, List.getD_eq_getElem?_getD, ha]
    rw [this] at ht; simp at ht
  | succ k ih =>
    intro a ha t ht
    rw [tstage_getD_succ D k a ha] at ht
    unfold tstepCell at ht
    cases hcur : (tstage D k).getD a none with
    | some t0 =>
      rw [hcur] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
      exact ih a ha t0 hcur
    | none =>
      rw [hcur] at ht; dsimp only at ht
      split_ifs at ht with h0 h1 hs
      · rcases Option.some.inj ht with rfl; intro u hu; exact absurd hu List.not_mem_nil
      · rcases Option.some.inj ht with rfl
        intro u hu i hi; rw [List.mem_singleton.mp hu] at hi; simp at hi
      · rcases Option.some.inj ht with rfl
        intro u hu i hi; rw [List.mem_singleton.mp hu] at hi
        rcases Option.some.inj hi with rfl
        exact seedRank_lt_seedCount D a h hs
      · cases hmul : findMul D (tstage D k) a with
        | some tm =>
          rw [hmul] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
          unfold findMul at hmul
          cases hf : (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
              ((tstage D k).getD f.1.2.1 none).isSome = true)).head? with
          | none => rw [hf] at hmul; simp at hmul
          | some f =>
            rw [hf] at hmul; dsimp only at hmul
            have hfm : f ∈ D.2.filter _ := List.mem_of_head? hf
            have hfp := of_decide_eq_true (List.mem_filter.mp hfm).2
            cases hb : (tstage D k).getD f.1.2.1 none with
            | none => rw [hb] at hmul; simp at hmul
            | some tb =>
              rw [hb] at hmul; simp only [Option.map_some, Option.some.injEq] at hmul; subst hmul
              intro u hu i hi
              obtain ⟨v, hv, e⟩ := mem_mulN_fst hu
              exact ih f.1.2.1 hfp.1.1 tb hb v hv i (e.symm.trans hi)
        | none =>
          rw [hmul] at ht; dsimp only at ht
          unfold findSum at ht
          cases hf : (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
              ((tstage D k).getD f.1.2.1 none).isSome = true ∧ ((tstage D k).getD f.1.2.2.1 none).isSome = true)).head? with
          | none => rw [hf] at ht; simp at ht
          | some f =>
            rw [hf] at ht; dsimp only at ht
            have hfm : f ∈ D.2.filter _ := List.mem_of_head? hf
            have hfp := of_decide_eq_true (List.mem_filter.mp hfm).2
            cases hb1 : (tstage D k).getD f.1.2.1 none with
            | none => rw [hb1] at ht; simp at ht
            | some t1 =>
              cases hb2 : (tstage D k).getD f.1.2.2.1 none with
              | none => rw [hb1, hb2] at ht; simp at ht
              | some t2 =>
                rw [hb1, hb2] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
                intro u hu i hi
                obtain ⟨v, hv, e⟩ := mem_nrm_fst hu
                rcases List.mem_append.mp hv with hv1 | hv2
                · exact ih f.1.2.1 hfp.1.1 t1 hb1 v hv1 i (e.symm.trans hi)
                · exact ih f.1.2.2.1 hfp.1.2.1 t2 hb2 v hv2 i (e.symm.trans hi)

theorem termsOf_seeds_lt (D : Dat) (h : SeedOrd D) (a : Fin D.1) :
    ∀ u ∈ (termsOf D)[a.1]'(by rw [termsOf_len]; exact a.2), ∀ i, u.1 = some i → i < seedCount D := by
  simp only [termsOf, List.getElem_map]
  cases ht : (tstage D D.1)[a.1]'(by rw [tstage_len]; exact a.2) with
  | none => intro u hu; exact absurd hu List.not_mem_nil
  | some t =>
    have hget : (tstage D D.1).getD a.1 none = some t := by
      simp [List.getD_eq_getElem?_getD, tstage_len, a.2, ht]
    exact tstage_seeds_lt D h D.1 a.1 a.2 t hget

/- Soundness of syntactic term extraction in any copy `y` of `patx D` along any nonempty `J`. -/
section Soundness
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

theorem cop_hasLt {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {a b : Fin D.1} {s : Bool} (hf : HasLt D a.1 b.1 s) : y a < y b ↔ s = true := by
  obtain ⟨⟨c, s'⟩, hm, hi, h0, ha, hb, hs⟩ := hf
  dsimp only at hi h0 ha hb hs
  subst hs
  have m : (factx c hi, s') ∈ patx D := (mem_patx (D := D)).mpr ⟨(c, s'), hm, hi, rfl⟩
  have hcop := hy _ m
  simp only [factx, fact, h0, show (0 : ℕ) < 4 by decide, ↓reduceIte, fholds, holds] at hcop
  have ea : (⟨c.2.1, hi.1⟩ : Fin D.1) = a := Fin.ext ha
  have eb : (⟨c.2.2.1, hi.2.1⟩ : Fin D.1) = b := Fin.ext hb
  rw [ea, eb] at hcop
  exact hcop

theorem cop_hasSum {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {a b c : Fin D.1} (hf : HasSum D a.1 b.1 c.1) : iadd r h (y a) (y b) = y c := by
  obtain ⟨⟨cd, s'⟩, hm, hi, h1, ha, hb, hc, hs⟩ := hf
  dsimp only at hi h1 ha hb hc hs
  subst hs
  have m : (factx cd hi, true) ∈ patx D := (mem_patx (D := D)).mpr ⟨(cd, true), hm, hi, rfl⟩
  have hcop := (hy _ m).mpr rfl
  simp only [factx, fact, h1, show (1 : ℕ) < 4 by decide, Nat.one_ne_zero, ↓reduceIte, fholds, holds] at hcop
  have ea : (⟨cd.2.1, hi.1⟩ : Fin D.1) = a := Fin.ext ha
  have eb : (⟨cd.2.2.1, hi.2.1⟩ : Fin D.1) = b := Fin.ext hb
  have ec : (⟨cd.2.2.2, hi.2.2⟩ : Fin D.1) = c := Fin.ext hc
  rw [ea, eb, ec] at hcop
  exact hcop

theorem cop_hasClosed {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {a : Fin D.1} (hf : HasClosed D a.1) : MainMeasSum.Closed r h (y a) := by
  obtain ⟨⟨cd, s'⟩, hm, hi, h2, ha, hs⟩ := hf
  dsimp only at hi h2 ha hs
  subst hs
  have m : (factx cd hi, true) ∈ patx D := (mem_patx (D := D)).mpr ⟨(cd, true), hm, hi, rfl⟩
  have hcop := (hy _ m).mpr rfl
  simp only [factx, fact, h2, show (2 : ℕ) < 4 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, fholds, holds] at hcop
  have ea : (⟨cd.2.1, hi.1⟩ : Fin D.1) = a := Fin.ext ha
  rw [ea] at hcop
  exact hcop

theorem cop_hasOne {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {a : Fin D.1} {s : Bool} (hf : HasOne D a.1 s) : y a = pt r h [(none, [])] ↔ s = true := by
  obtain ⟨⟨cd, s'⟩, hm, hi, h3, ha, hs⟩ := hf
  dsimp only at hi h3 ha hs
  subst hs
  have m : (factx cd hi, s') ∈ patx D := (mem_patx (D := D)).mpr ⟨(cd, s'), hm, hi, rfl⟩
  have hcop := hy _ m
  simp only [factx, fact, h3, show (3 : ℕ) < 4 by decide, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, fholds, holds] at hcop
  have ea : (⟨cd.2.1, hi.1⟩ : Fin D.1) = a := Fin.ext ha
  rw [ea] at hcop
  exact hcop

theorem cop_hasInd {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {a : Fin D.1} (hf : HasInd D a.1) : Ind r h (y a) := by
  obtain ⟨⟨cd, s'⟩, hm, hi, h4, ha, hs⟩ := hf
  dsimp only at hi h4 ha hs
  subst hs
  have m : (factx cd hi, true) ∈ patx D := (mem_patx (D := D)).mpr ⟨(cd, true), hm, hi, rfl⟩
  have hcop := (hy _ m).mpr rfl
  simp only [factx, h4, show ¬ (4 : ℕ) < 4 by decide, ↓reduceIte, fholds] at hcop
  have ea : (⟨cd.2.1, hi.1⟩ : Fin D.1) = a := Fin.ext ha
  rw [ea] at hcop
  exact hcop

theorem cop_hasMul {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y)
    {cd : Cd} (hm : (cd, true) ∈ D.2) (hi : In D.1 cd) (h5 : 5 ≤ cd.1) :
    imul r h (cd.1 - 5) (y ⟨cd.2.1, hi.1⟩) = y ⟨cd.2.2.1, hi.2.1⟩ := by
  have m : (factx cd hi, true) ∈ patx D := (mem_patx (D := D)).mpr ⟨(cd, true), hm, hi, rfl⟩
  have hcop := (hy _ m).mpr rfl
  have nlt4 : ¬ cd.1 < 4 := by omega
  have n4 : cd.1 ≠ 4 := by omega
  simp only [factx, nlt4, n4, ↓reduceIte, fholds] at hcop
  exact hcop

/-- In any copy of `patx D` with `SeedOrd D ∧ AllBuilt D`, there is a unique strict-monotone
seed placement `ρ : Fin (seedCount D) → J` realizing `y` via `termsOf D`. -/
theorem termsOf_sound [Nonempty J] {D : Dat} (hord : SeedOrd D) (hb : AllBuilt D)
    {y : Fin D.1 → (plus r h).Iter J} (hy : Cop r h (patx D) y) :
    ∃ ρ : Fin (seedCount D) → J, StrictMono ρ ∧
      (∀ a : Fin D.1, ∀ ha : IsSeedD D a.1,
        y a = pt r h [(some (ρ ⟨seedRank D a.1, seedRank_lt_seedCount D a.1 hord ha⟩), [])]) ∧
      ∀ a : Fin D.1,
        y a = pt r h ((liftTm ((termsOf D)[a.1]'(by rw [termsOf_len]; exact a.2)) (termsOf_seeds_lt D hord a)).map (ren ρ)) := by
  classical
  have isSeedPt : ∀ a : Fin D.1, IsSeedD D a.1 → ∃ j : J, y a = pt r h [(some j, [])] := by
    intro a ha
    have hc := cop_hasClosed r h hy ha.2.1
    have hi := cop_hasInd r h hy ha.2.2.1
    have h1 : y a ≠ pt r h [(none, [])] := by
      intro e; exact Bool.noConfusion ((cop_hasOne r h hy ha.2.2.2).mp e)
    rcases (closed_iff r h _).mp hc with h0 | h1' | ⟨j, hj⟩
    · exact absurd h0 (ind_ne r h hi)
    · exact absurd h1' h1
    · exact ⟨j, by rw [hj, pt_seed]⟩
  have rep_ex (i : Fin (seedCount D)) : ∃ b, IsSeedRep D b ∧ seedRank D b = i.1 :=
    exists_rep_of_seedRank hord i.2
  choose rep hrep hrepr using rep_ex
  choose ρ hρ_eq using fun i : Fin (seedCount D) => isSeedPt ⟨rep i, (hrep i).1.1⟩ (hrep i).1
  have seed_eq : ∀ a : Fin D.1, ∀ ha : IsSeedD D a.1,
      y a = pt r h [(some (ρ ⟨seedRank D a.1, seedRank_lt_seedCount D a.1 hord ha⟩), [])] := by
    intro a ha
    let i : Fin (seedCount D) := ⟨seedRank D a.1, seedRank_lt_seedCount D a.1 hord ha⟩
    have er : seedRank D a.1 = seedRank D (rep i) := (hrepr i).symm
    have n1 : ¬ HasLt D a.1 (rep i) true := fun l =>
      ne_of_lt (seedRank_lt_of_lt hord ha (hrep i).1 l) er
    have n2 : ¬ HasLt D (rep i) a.1 true := fun l =>
      ne_of_gt (seedRank_lt_of_lt hord (hrep i).1 ha l) er
    obtain ⟨f1, f2⟩ := hord.incomp_false ha (hrep i).1 n1 n2
    have l1 : ¬ y a < y ⟨rep i, (hrep i).1.1⟩ := fun l =>
      Bool.noConfusion ((cop_hasLt r h hy f1).mp l)
    have l2 : ¬ y ⟨rep i, (hrep i).1.1⟩ < y a := fun l =>
      Bool.noConfusion ((cop_hasLt r h hy f2).mp l)
    exact (le_antisymm (not_lt.mp l2) (not_lt.mp l1)).trans (hρ_eq i)
  have hρ : StrictMono ρ := by
    intro i j hij
    have er : seedRank D (rep i) < seedRank D (rep j) := by rw [hrepr i, hrepr j]; exact hij
    have hij_lt : HasLt D (rep i) (rep j) true := by
      by_contra hnl
      by_cases hji : HasLt D (rep j) (rep i) true
      · exact absurd er (not_lt.mpr (le_of_lt (seedRank_lt_of_lt hord (hrep j).1 (hrep i).1 hji)))
      · exact ne_of_lt er (seedRank_congr hord (hrep i).1 (hrep j).1 hnl hji)
    have yl : y ⟨rep i, (hrep i).1.1⟩ < y ⟨rep j, (hrep j).1.1⟩ := (cop_hasLt r h hy hij_lt).mpr rfl
    rw [hρ_eq i, hρ_eq j, pt_seed, pt_seed] at yl
    exact (plus r h).seed_strict.lt_iff_lt.mp yl
  let ρ' : ℕ → J := fun n => if hn : n < seedCount D then ρ ⟨n, hn⟩ else Classical.arbitrary J
  have hρ' : ∀ i : Fin (seedCount D), ρ' i.val = ρ i := fun i => by simp [ρ', i.2]
  have hstage : ∀ k, ∀ a : Fin D.1, ∀ t, (tstage D k).getD a.1 none = some t →
      y a = pt r h (t.map (ren ρ')) := by
    intro k
    induction k with
    | zero =>
      intro a t ht
      have : (tstage D 0).getD a.1 none = none := by simp [tstage, List.getD_eq_getElem?_getD, a.2]
      rw [this] at ht; simp at ht
    | succ k ih =>
      intro a t ht
      rw [tstage_getD_succ D k a.1 a.2] at ht
      unfold tstepCell at ht
      cases hcur : (tstage D k).getD a.1 none with
      | some t0 =>
        rw [hcur] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
        exact ih a t0 hcur
      | none =>
        rw [hcur] at ht; dsimp only at ht
        split_ifs at ht with h0 h1 hs
        · rcases Option.some.inj ht with rfl
          exact iadd_self_eq_zero r h (cop_hasSum r h hy h0)
        · rcases Option.some.inj ht with rfl
          exact (cop_hasOne r h hy h1).mpr rfl
        · rcases Option.some.inj ht with rfl
          have e := seed_eq a hs
          rw [← hρ' ⟨seedRank D a.1, seedRank_lt_seedCount D a.1 hord hs⟩] at e
          exact e
        · cases hmul : findMul D (tstage D k) a.1 with
          | some tm =>
            rw [hmul] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
            unfold findMul at hmul
            cases hf : (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a.1 ∧
                ((tstage D k).getD f.1.2.1 none).isSome = true)).head? with
            | none => rw [hf] at hmul; simp at hmul
            | some f =>
              rw [hf] at hmul; dsimp only at hmul
              have hfm : f ∈ D.2.filter _ := List.mem_of_head? hf
              have hfp := of_decide_eq_true (List.mem_filter.mp hfm).2
              cases hb1 : (tstage D k).getD f.1.2.1 none with
              | none => rw [hb1] at hmul; simp at hmul
              | some tb =>
                rw [hb1] at hmul; simp only [Option.map_some, Option.some.injEq] at hmul; subst hmul
                have hfm' : (f.1, true) ∈ D.2 := by rw [← hfp.2.1]; exact (List.mem_filter.mp hfm).1
                have hm := cop_hasMul r h hy hfm' hfp.1 hfp.2.2.1
                have ea : (⟨f.1.2.2.1, hfp.1.2.1⟩ : Fin D.1) = a := Fin.ext hfp.2.2.2.1
                rw [ea] at hm
                rw [← hm, ih ⟨f.1.2.1, hfp.1.1⟩ tb hb1]
                exact imul_pt_ren r h hρ hρ' (f.1.1 - 5) (tstage_seeds_lt D hord k f.1.2.1 hfp.1.1 tb hb1)
          | none =>
            rw [hmul] at ht; dsimp only at ht
            unfold findSum at ht
            cases hf : (D.2.filter fun f => decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a.1 ∧
                ((tstage D k).getD f.1.2.1 none).isSome = true ∧ ((tstage D k).getD f.1.2.2.1 none).isSome = true)).head? with
            | none => rw [hf] at ht; simp at ht
            | some f =>
              rw [hf] at ht; dsimp only at ht
              have hfm : f ∈ D.2.filter _ := List.mem_of_head? hf
              have hfp := of_decide_eq_true (List.mem_filter.mp hfm).2
              cases hb1 : (tstage D k).getD f.1.2.1 none with
              | none => rw [hb1] at ht; simp at ht
              | some t1 =>
                cases hb2 : (tstage D k).getD f.1.2.2.1 none with
                | none => rw [hb1, hb2] at ht; simp at ht
                | some t2 =>
                  rw [hb1, hb2] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
                  have hsum : HasSum D f.1.2.1 f.1.2.2.1 a.1 :=
                    ⟨f, (List.mem_filter.mp hfm).1, hfp.1, hfp.2.2.1, rfl, rfl, hfp.2.2.2.1, hfp.2.1⟩
                  have hs := cop_hasSum r h hy (a := ⟨f.1.2.1, hfp.1.1⟩) (b := ⟨f.1.2.2.1, hfp.1.2.1⟩) (c := a) hsum
                  rw [← hs, ih ⟨f.1.2.1, hfp.1.1⟩ t1 hb1, ih ⟨f.1.2.2.1, hfp.1.2.1⟩ t2 hb2, iadd_pt, ← List.map_append]
                  have h12 : ∀ u ∈ t1 ++ t2, ∀ i, u.1 = some i → i < seedCount D := by
                    intro u hu i hi
                    rcases List.mem_append.mp hu with hu1 | hu2
                    · exact tstage_seeds_lt D hord k f.1.2.1 hfp.1.1 t1 hb1 u hu1 i hi
                    · exact tstage_seeds_lt D hord k f.1.2.2.1 hfp.1.2.1 t2 hb2 u hu2 i hi
                  exact (pt_nrm_ren r h hρ hρ' h12).symm
  refine ⟨ρ, hρ, seed_eq, fun a => ?_⟩
  rw [liftTm_ren ρ ρ' hρ']
  have his := hb a.1 a.2
  cases ht : (tstage D D.1).getD a.1 none with
  | none => rw [ht] at his; exact Bool.noConfusion his
  | some t =>
    have et : (termsOf D)[a.1]'(by rw [termsOf_len]; exact a.2) = t := by
      simp only [termsOf, List.getElem_map]
      have hlen : a.1 < (tstage D D.1).length := by rw [tstage_len]; exact a.2
      have : (tstage D D.1)[a.1]'hlen = some t := by
        simpa [List.getD_eq_getElem?_getD, hlen] using ht
      rw [this]; rfl
    rw [et]
    exact hstage D.1 a t ht

end Soundness

/-! ### 4. Seed-mover extraction, mover soundness, and `ClosedJ` -/

/-- Extract positive seed-to-seed mover pairs in canonical seed coordinates `< seedCount D`. -/
def seedPairs (D : Dat) (l : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ) :=
  (l.filter fun q => decide (IsSeedD D q.1 ∧ IsSeedD D q.2.1 ∧ q.2.2 = true)).map
    fun q => (seedRank D q.1, seedRank D q.2.1)

/-- The extracted seed-mover pattern `Data` of a coded pattern `P : JDat`. -/
def seedData (P : JDat) : Data :=
  (seedCount P.1, P.2.map (seedPairs P.1))

/-- First image of seed `i` in a mover pair list `l`. -/
def imgOf (l : List (ℕ × ℕ)) (i : ℕ) : Option ℕ :=
  ((l.filter fun p => decide (p.1 = i)).head?).map Prod.snd

/-- On `Closed` seed patterns (`Gaps D e`), every mover list is functional on in-range seeds. -/
theorem gaps_functional {D : Data} {e : List ℕ} (g : Gaps D e) {l : List (ℕ × ℕ)} (hl : l ∈ D.2)
    {i j1 j2 : ℕ} (hi : i < D.1) (hj1 : j1 < D.1) (hj2 : j2 < D.1)
    (h1 : (i, j1) ∈ l) (h2 : (i, j2) ∈ l) : j1 = j2 := by
  have k1 := g.2.2 l hl (i, j1) h1 (i, j2) h2 hi hj1 hi hj2
  have k2 := g.2.2 l hl (i, j2) h2 (i, j1) h1 hi hj2 hi hj1
  have b1 : MainMeasBoth.leB (e.take j1 ++ MainMeasBoth.seg e i i) (e.take j2) = true := k1.2 le_rfl
  have b2 : MainMeasBoth.leB (e.take j2 ++ MainMeasBoth.seg e i i) (e.take j1) = true := k2.2 le_rfl
  have hseg : MainMeasBoth.seg e i i = [] := by simp [MainMeasBoth.seg]
  rw [hseg, List.append_nil] at b1 b2
  have le1 : pl e j1 ≤ pl e j2 := by
    rw [pl, pl]; exact (MainMeasBoth.leB_iff MainMeasBoth.cast_strict.{0} _ _).mp b1
  have le2 : pl e j2 ≤ pl e j1 := by
    rw [pl, pl]; exact (MainMeasBoth.leB_iff MainMeasBoth.cast_strict.{0} _ _).mp b2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with l | l
  · exact not_lt_of_ge le2 (MainMeasBoth.plc_lt Nat.cast e l (by have := g.1; omega))
  · exact not_lt_of_ge le1 (MainMeasBoth.plc_lt Nat.cast e l (by have := g.1; omega))

theorem imgOf_some_iff {l : List (ℕ × ℕ)} {i j : ℕ} (hfun : ∀ j1 j2, (i, j1) ∈ l → (i, j2) ∈ l → j1 = j2) :
    imgOf l i = some j ↔ (i, j) ∈ l := by
  unfold imgOf
  cases hf : (l.filter fun p => decide (p.1 = i)).head? with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro hm
    have m : (i, j) ∈ l.filter (fun p => decide (p.1 = i)) := List.mem_filter.mpr ⟨hm, by simp⟩
    have hnil : l.filter (fun p => decide (p.1 = i)) = [] := List.head?_eq_none_iff.mp hf
    rw [hnil] at m; exact List.not_mem_nil m
  | some p =>
    have mp := List.mem_filter.mp (List.mem_of_head? hf)
    have ep1 : p.1 = i := of_decide_eq_true mp.2
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; rw [← ep1]; exact mp.1
    · intro hm; exact hfun p.2 j (by cases p; subst ep1; exact mp.1) hm

/-- Syntactic version of `Sent` on `Tm ℕ` using `imgOf`. -/
def SentN (l : List (ℕ × ℕ)) (K K' : Tm ℕ) (b : Bool) : Prop :=
  (∀ t ∈ K, ∀ i, t.1 = some i → (imgOf l i).isSome = true) ∧
  (nrm (K.map (ren fun i => (imgOf l i).getD 0)) = nrm K' ↔ b = true)

/-- Every in-range signed mover fact in `P` is decided by the positive seed pairs of that mover on `termsOf P.1`. -/
def MovsSent (P : JDat) : Prop :=
  ∀ l ∈ P.2, ∀ q ∈ l, q.1 < P.1.1 → q.2.1 < P.1.1 →
    SentN (seedPairs P.1 l) ((termsOf P.1).getD q.1 []) ((termsOf P.1).getD q.2.1 []) q.2.2

/-- **Purely syntactic closedness test for coded patterns with order, sums, and moving maps.** -/
def ClosedJ (P : JDat) : Prop :=
  SeedOrd P.1 ∧ AllBuilt P.1 ∧ IsCp P.1 (termsOf P.1) ∧ Closed (seedData P) ∧ MovsSent P

/-! ### 5. Semantic characterization of `ClosedJ` patterns -/

theorem tstage_nrm (D : Dat) (k : ℕ) :
    ∀ a < D.1, ∀ t, (tstage D k).getD a none = some t → nrm t = t := by
  induction k with
  | zero =>
    intro a ha t ht
    have : (tstage D 0).getD a none = none := by simp [tstage, List.getD_eq_getElem?_getD, ha]
    rw [this] at ht; simp at ht
  | succ k ih =>
    intro a ha t ht
    rw [tstage_getD_succ D k a ha] at ht
    unfold tstepCell at ht
    cases hcur : (tstage D k).getD a none with
    | some t0 =>
      rw [hcur] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
      exact ih a ha t0 hcur
    | none =>
      rw [hcur] at ht; dsimp only at ht
      split_ifs at ht with h0 h1 hs
      · rcases Option.some.inj ht with rfl; rfl
      · rcases Option.some.inj ht with rfl; rfl
      · rcases Option.some.inj ht with rfl; rfl
      · cases hmul : findMul D (tstage D k) a with
        | some tm =>
          rw [hmul] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
          unfold findMul at hmul
          cases hf : (D.2.filter _).head? with
          | none => rw [hf] at hmul; simp at hmul
          | some f =>
            rw [hf] at hmul; dsimp only at hmul
            cases hb : (tstage D k).getD f.1.2.1 none with
            | none => rw [hb] at hmul; simp at hmul
            | some tb =>
              rw [hb] at hmul; simp only [Option.map_some, Option.some.injEq] at hmul; subst hmul
              exact nrm_mulN (f.1.1 - 5) tb
        | none =>
          rw [hmul] at ht; dsimp only at ht
          unfold findSum at ht
          cases hf : (D.2.filter _).head? with
          | none => rw [hf] at ht; simp at ht
          | some f =>
            rw [hf] at ht; dsimp only at ht
            cases hb1 : (tstage D k).getD f.1.2.1 none with
            | none => rw [hb1] at ht; simp at ht
            | some t1 =>
              cases hb2 : (tstage D k).getD f.1.2.2.1 none with
              | none => rw [hb1, hb2] at ht; simp at ht
              | some t2 =>
                rw [hb1, hb2] at ht; dsimp only at ht; rcases Option.some.inj ht with rfl
                exact nrm_idem (t1 ++ t2)

theorem termsOf_nrm (D : Dat) (a : Fin D.1) :
    nrm ((termsOf D)[a.1]'(by rw [termsOf_len]; exact a.2)) = (termsOf D)[a.1]'(by rw [termsOf_len]; exact a.2) := by
  simp only [termsOf, List.getElem_map]
  cases ht : (tstage D D.1)[a.1]'(by rw [tstage_len]; exact a.2) with
  | none => rfl
  | some t =>
    have hget : (tstage D D.1).getD a.1 none = some t := by
      simp [List.getD_eq_getElem?_getD, tstage_len, a.2, ht]
    exact tstage_nrm D D.1 a.1 a.2 t hget

theorem seedPairs_lt {D : Dat} (hord : SeedOrd D) {l : List (ℕ × ℕ × Bool)} {i j : ℕ}
    (h : (i, j) ∈ seedPairs D l) : i < seedCount D ∧ j < seedCount D := by
  simp only [seedPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨q, ⟨_, h1, h2, _⟩, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨seedRank_lt_seedCount D q.1 hord h1, seedRank_lt_seedCount D q.2.1 hord h2⟩

/-- Canonical `Tm (Fin (seedCount P.1))` associated to point `a` of `P`. -/
def tFin (P : JDat) (hord : SeedOrd P.1) (a : Fin P.1.1) : Tm (Fin (seedCount P.1)) :=
  liftTm ((termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2)) (termsOf_seeds_lt P.1 hord a)

section ClosedJSemantics
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-- Point realization of `P` from a seed placement `ρ : Fin (seedCount P.1) → J`. -/
noncomputable def ptrJ (P : JDat) (hord : SeedOrd P.1) (ρ : Fin (seedCount P.1) → J) (a : Fin P.1.1) :
    (plus r h).Iter J :=
  pt r h ((tFin P hord a).map (ren ρ))

/-- **Exact copy characterization**: for any `ClosedJ` pattern `P`, the copies of `jpat P`
along any nonempty `J` are precisely the renamings `ptrJ r h P hC.1 ρ` by copies `ρ` of `seedData P`. -/
theorem closedJ_copy [Nonempty J] {P : JDat} (hC : ClosedJ P) (y : Fin P.1.1 → (plus r h).Iter J) :
    JCop r h (jpat P) y ↔
      ∃ ρ : Fin (seedCount P.1) → J, StrictMono ρ ∧ Ext (rel (seedData P)) ρ ∧ y = ptrJ r h P hC.1 ρ := by
  obtain ⟨hord, hb, hcp, hcl, hmov⟩ := hC
  constructor
  · rintro ⟨H, M⟩
    obtain ⟨ρ, hρ, hseed, hy⟩ := termsOf_sound r h hord hb H
    refine ⟨ρ, hρ, fun ⟨l', hl'⟩ => ?_, funext hy⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨σ, hσ, K⟩ := M (movx P.1.1 l) (List.mem_map_of_mem hl)
    refine ⟨σ, hσ, fun i j hij => ?_⟩
    simp only [rel, seedPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hij
    obtain ⟨q, ⟨hql, hq1, hq2, hqs⟩, eqij⟩ := hij
    obtain ⟨ei, ej⟩ := Prod.mk.inj eqij
    let a : Fin P.1.1 := ⟨q.1, hq1.1⟩
    let b : Fin P.1.1 := ⟨q.2.1, hq2.1⟩
    have hqmem : (a, b, true) ∈ movx P.1.1 l := mem_movx.mpr (by rwa [← hqs])
    have hext := (K (a, b, true) hqmem).mpr rfl
    dsimp only at hext
    have ea : y a = (plus r h).seed (ρ i) := by
      rw [hseed a hq1, pt_seed]
      exact congrArg (fun k => (plus r h).seed (ρ k)) (Fin.ext ei)
    have eb : y b = (plus r h).seed (ρ j) := by
      rw [hseed b hq2, pt_seed]
      exact congrArg (fun k => (plus r h).seed (ρ k)) (Fin.ext ej)
    rw [ea, eb, (plus r h).ext_seed] at hext
    exact (plus r h).seed_strict.injective hext
  · rintro ⟨ρ, hρ, hE, rfl⟩
    refine ⟨?_, ?_⟩
    · have hcop0 : Cop r h (patx P.1) (pts r h P.1.1 (termsOf P.1)) := (isCp_iff r h P.1 (termsOf P.1)).mp hcp
      have epts : pts r h P.1.1 (termsOf P.1) = fun a => pt r h ((tFin P hord a).map (ren Fin.val)) := by
        funext a
        change pt r h ((termsOf P.1).getD a.1 []) = pt r h ((tFin P hord a).map (ren Fin.val))
        rw [tFin, liftTm_val]
        simp [List.getD_eq_getElem?_getD, termsOf_len, a.2]
      rw [epts] at hcop0
      intro f hf
      have a1 := alk_names r h Fin.val_strictMono (tFin P hord) f.1 (by rcases f.1 with _ | _ | _ <;> trivial)
      have a2 := alk_names r h hρ (tFin P hord) f.1 (by rcases f.1 with _ | _ | _ <;> trivial)
      exact a2.symm.trans (a1.trans (hcop0 f hf))
    · intro l' hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨σ, hσ, K⟩ := hE ⟨seedPairs P.1 l, List.mem_map_of_mem hl⟩
      refine ⟨σ, hσ, ?_⟩
      rintro ⟨a, b, s⟩ hq
      have hql : (a.1, b.1, s) ∈ l := mem_movx.mp hq
      obtain ⟨hdom, hsent⟩ := hmov l hl (a.1, b.1, s) hql a.2 b.2
      dsimp only at hdom hsent
      have g := gapsOf_spec hcl
      have hsp_mem : seedPairs P.1 l ∈ (seedData P).2 := List.mem_map_of_mem hl
      have hfun : ∀ i < seedCount P.1, ∀ j1 j2, (i, j1) ∈ seedPairs P.1 l → (i, j2) ∈ seedPairs P.1 l → j1 = j2 :=
        fun i hi j1 j2 h1 h2 =>
          gaps_functional g hsp_mem hi (seedPairs_lt hord h1).2 (seedPairs_lt hord h2).2 h1 h2
      let ka := (termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2)
      let kb := (termsOf P.1)[b.1]'(by rw [termsOf_len]; exact b.2)
      have eka : (termsOf P.1).getD a.1 [] = ka := by simp [ka, List.getD_eq_getElem?_getD, termsOf_len, a.2]
      have ekb : (termsOf P.1).getD b.1 [] = kb := by simp [kb, List.getD_eq_getElem?_getD, termsOf_len, b.2]
      rw [eka] at hdom hsent
      rw [ekb] at hsent
      let ρ' : ℕ → J := fun n => if hn : n < seedCount P.1 then ρ ⟨n, hn⟩ else Classical.arbitrary J
      have hρ' : ∀ i : Fin (seedCount P.1), ρ' i.val = ρ i := fun i => by simp [ρ', i.2]
      have hka_img : ∀ u ∈ ka.map (ren fun i => (imgOf (seedPairs P.1 l) i).getD 0), ∀ j, u.1 = some j → j < seedCount P.1 := by
        intro u hu j hj
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        rcases t with ⟨_ | i, ex⟩
        · simp [ren] at hj
        · simp only [ren, Option.map_some, Option.some.injEq] at hj
          have hi : i < seedCount P.1 := termsOf_seeds_lt P.1 hord a (some i, ex) ht i rfl
          have his := hdom (some i, ex) ht i rfl
          cases himg : imgOf (seedPairs P.1 l) i with
          | none => rw [himg] at his; exact Bool.noConfusion his
          | some j0 =>
            rw [himg] at hj; simp only [Option.getD_some] at hj; subst hj
            have hmem := (imgOf_some_iff (hfun i hi)).mp himg
            exact (seedPairs_lt hord hmem).2
      have hpt_ext : (plus r h).ext hσ (ptrJ r h P hord ρ a) =
          pt r h ((liftTm (ka.map (ren fun i => (imgOf (seedPairs P.1 l) i).getD 0)) hka_img).map (ren ρ)) := by
        rw [ptrJ, tFin, liftTm_ren ρ ρ' hρ', ext_name, ren_comp, liftTm_ren ρ ρ' hρ', ren_comp]
        congr 1
        refine ren_congr fun t ht i hi => ?_
        have hlt : i < seedCount P.1 := termsOf_seeds_lt P.1 hord a t ht i hi
        have his := hdom t ht i hi
        cases himg : imgOf (seedPairs P.1 l) i with
        | none => rw [himg] at his; exact Bool.noConfusion his
        | some j0 =>
          have hmem := (imgOf_some_iff (hfun i hlt)).mp himg
          have hj0 : j0 < seedCount P.1 := (seedPairs_lt hord hmem).2
          change σ (ρ' i) = ρ' ((imgOf (seedPairs P.1 l) i).getD 0)
          rw [himg, Option.getD_some, hρ' ⟨i, hlt⟩, hρ' ⟨j0, hj0⟩]
          exact K ⟨i, hlt⟩ ⟨j0, hj0⟩ hmem
      rw [hpt_ext, ptrJ, tFin, ren_eq r h hρ, ← ren_eq r h Fin.val_strictMono, liftTm_val, liftTm_val, pt_eq_iff]
      exact hsent

/-- **Pointwise-least copy**: every `ClosedJ` pattern has a unique pointwise-least copy along
every nonempty ordinal `α` carrying a copy, with index-order-independent names. -/
theorem closedJ_least {α : Ordinal.{w}} [Nonempty (Iio α)] {P : JDat} (hC : ClosedJ P)
    {y : Fin P.1.1 → (plus r h).Iter (Iio α)} (hy : JCop r h (jpat P) y) :
    ∃ b : ∀ i : Fin (seedCount P.1), pl (gapsOf (seedData P)) i < α,
      JCop r h (jpat P) (ptrJ r h P hC.1 fun i => (⟨pl (gapsOf (seedData P)) i, b i⟩ : Iio α)) ∧
      ∀ z, JCop r h (jpat P) z → ∀ a,
        ptrJ r h P hC.1 (fun i => (⟨pl (gapsOf (seedData P)) i, b i⟩ : Iio α)) a ≤ z a := by
  have g := gapsOf_spec hC.2.2.2.1
  obtain ⟨ρ, h1, h2, -⟩ := (closedJ_copy r h hC y).mp hy
  obtain ⟨b, h3, h4, -⟩ := closed_least g h1 h2
  refine ⟨b, (closedJ_copy r h hC _).mpr ⟨_, h3, h4, rfl⟩, fun z hz a => ?_⟩
  obtain ⟨τ, k1, k2, rfl⟩ := (closedJ_copy r h hC z).mp hz
  obtain ⟨_, _, _, le⟩ := closed_least g k1 k2
  exact ren_mono r h le _

/-- **Occurrence characterization**: `jpat P` occurs along `α` iff its extracted seed-mover pattern does. -/
theorem closedJ_along {α : Ordinal.{w}} [Nonempty (Iio α)] {P : JDat} (hC : ClosedJ P) :
    (∃ y : Fin P.1.1 → (plus r h).Iter (Iio α), JCop r h (jpat P) y) ↔ Along α (rel (seedData P)) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ρ, h1, h2, -⟩ := (closedJ_copy r h hC y).mp hy
    exact ⟨ρ, h1, h2⟩
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨_, (closedJ_copy r h hC _).mpr ⟨ρ, h1, h2, rfl⟩⟩

/-- Every `ClosedJ` pattern occurs along every ordinal `α ≥ ω^ω`. -/
theorem closedJ_high {α : Ordinal.{w}} [Nonempty (Iio α)] (hα : ω ^ (ω : Ordinal.{w}) ≤ α) {P : JDat} (hC : ClosedJ P) :
    ∃ y : Fin P.1.1 → (plus r h).Iter (Iio α), JCop r h (jpat P) y :=
  (closedJ_along r h hC).mpr (closed_high hα hC.2.2.2.1)

/-- Below `ω^ω`, occurrence of a `ClosedJ` pattern along `sm Nat.cast A` is decided by `OccA A (seedData P)`. -/
theorem closedJ_occA {A : List ℕ} [Nonempty (Iio (sm.{w} Nat.cast A))] {P : JDat} (hC : ClosedJ P) :
    (∃ y : Fin P.1.1 → (plus r h).Iter (Iio (sm.{w} Nat.cast A)), JCop r h (jpat P) y) ↔
      OccA A (seedData P) := by
  rw [closedJ_along r h hC, occA_iff hC.2.2.2.1]

end ClosedJSemantics

/-! ### 6. Bridge to `gen`: every `gen D v N` passes `ClosedJ`, and `ClosedJ` covers every `JPat` -/

section GenBridge
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Helper: `In m (codex f)` holds for every `f : Fx m`. -/
theorem has_in_jcode {m N : ℕ} {x : Fin m → (plus r h).Iter (Fin m)} {f : Fx m} {s : Bool}
    (hf : f.In (· < N)) (hs : fholds r h x f ↔ s = true) :
    (codex f, s) ∈ (jcode (⟨ty r h N x, []⟩ : JPat m)).1.2 := by
  exact List.mem_map.mpr ⟨(f, s), (mem_ty r h).mpr ⟨hf, hs⟩, rfl⟩

/-- **Every `gen r h D v N` with `Closed D` and `Pw N (v ++ sds D.1)` satisfies `ClosedJ`.** -/
theorem gen_closedJ {D : Data} (hD : Closed D) (v : List (Tm (Fin D.1))) {N : ℕ} (hN : Pw N (v ++ sds D.1)) :
    ClosedJ (jcode (gen r h D v N)) := by
  classical
  set P := jcode (gen r h D v N)
  set X := ptl r h (nms v)
  have hjpat : jpat P = gen r h D v N := jpat_jcode _
  have hpatx : patx P.1 = ty r h N X := congrArg JPat.facts hjpat
  have hXcop : Cop r h (patx P.1) X := by
    rw [hpatx]
    exact (cop_ty r h r h X).mpr fun _ _ => Iff.rfl
  have hP1 : P.1.1 = (nms v).length := rfl
  have hmemP (f : Fx (nms v).length) (s : Bool) (hf : f.In (· < N)) (hs : fholds r h X f ↔ s = true) :
      (codex f, s) ∈ P.1.2 :=
    List.mem_map.mpr ⟨(f, s), (mem_ty r h).mpr ⟨hf, hs⟩, rfl⟩
  -- 1. Characterize HasLt and IsSeedD on P.1
  have hLt_iff (a b : Fin (nms v).length) (s : Bool) : HasLt P.1 a.1 b.1 s ↔ (X a < X b ↔ s = true) := by
    constructor
    · exact cop_hasLt r h hXcop
    · intro hs
      obtain ⟨hi, _⟩ := factx_codex (.base (.lt a b))
      exact ⟨(codex (.base (.lt a b)), s), hmemP (.base (.lt a b)) s trivial hs, hi, rfl, rfl, rfl, rfl⟩
  have hSeed_iff (a : ℕ) :
      IsSeedD P.1 a ↔ ∃ ha : a < (nms v).length, ∃ i : Fin D.1, X ⟨a, ha⟩ = pt r h [(some i, [])] := by
    constructor
    · intro ha
      have ha' : a < (nms v).length := ha.1
      have hc := cop_hasClosed r h hXcop (a := ⟨a, ha'⟩) ha.2.1
      have hi := cop_hasInd r h hXcop (a := ⟨a, ha'⟩) ha.2.2.1
      have h1 : X ⟨a, ha'⟩ ≠ pt r h [(none, [])] := fun e =>
        Bool.noConfusion ((cop_hasOne r h hXcop (a := ⟨a, ha'⟩) ha.2.2.2).mp e)
      rcases (closed_iff r h _).mp hc with h0 | h1' | ⟨i, hi'⟩
      · exact absurd h0 (ind_ne r h hi)
      · exact absurd h1' h1
      · exact ⟨ha', i, hi'.trans (pt_seed r h i).symm⟩
    · rintro ⟨ha, i, ei⟩
      refine ⟨ha, ?_, ?_, ?_⟩
      · obtain ⟨hi, _⟩ := factx_codex (.base (.closed ⟨a, ha⟩))
        exact ⟨(codex (.base (.closed ⟨a, ha⟩)), true),
          hmemP _ true trivial (iff_of_true (by change MainMeasSum.Closed r h (X ⟨a, ha⟩); rw [ei]; exact closed_base r h _) rfl),
          hi, rfl, rfl, rfl⟩
      · obtain ⟨hi, _⟩ := factx_codex (.ind ⟨a, ha⟩)
        exact ⟨(codex (.ind ⟨a, ha⟩), true),
          hmemP _ true trivial (iff_of_true (by change Ind r h (X ⟨a, ha⟩); rw [ei]; exact ind_pt r h _) rfl),
          hi, rfl, rfl, rfl⟩
      · obtain ⟨hi, _⟩ := factx_codex (.base (.one ⟨a, ha⟩))
        refine ⟨(codex (.base (.one ⟨a, ha⟩)), false), hmemP _ false trivial ?_, hi, rfl, rfl, rfl⟩
        refine iff_of_false ?_ (by decide)
        change X ⟨a, ha⟩ ≠ pt r h [(none, [])]
        rw [ei]
        intro e
        have := (pt_eq_iff r h _ _).mp e
        simp [nrm, put, nf] at this
  -- 2. SeedOrd P.1
  have hord : SeedOrd P.1 := by
    intro a ha hsa
    refine ⟨fun hlt => lt_irrefl _ (((hLt_iff ⟨a, ha⟩ ⟨a, ha⟩ true).mp hlt).mpr rfl), fun b hb hsb => ⟨?_, fun c hc hsc => ⟨?_, ?_⟩⟩⟩
    · intro h1 h2
      have n1 : ¬ X ⟨a, ha⟩ < X ⟨b, hb⟩ := fun l => h1 ((hLt_iff ⟨a, ha⟩ ⟨b, hb⟩ true).mpr (iff_of_true l rfl))
      have n2 : ¬ X ⟨b, hb⟩ < X ⟨a, ha⟩ := fun l => h2 ((hLt_iff ⟨b, hb⟩ ⟨a, ha⟩ true).mpr (iff_of_true l rfl))
      exact ⟨(hLt_iff ⟨a, ha⟩ ⟨b, hb⟩ false).mpr (iff_of_false n1 (by decide)),
             (hLt_iff ⟨b, hb⟩ ⟨a, ha⟩ false).mpr (iff_of_false n2 (by decide))⟩
    · intro hab hbc
      have l1 := ((hLt_iff ⟨a, ha⟩ ⟨b, hb⟩ true).mp hab).mpr rfl
      have l2 := ((hLt_iff ⟨b, hb⟩ ⟨c, hc⟩ true).mp hbc).mpr rfl
      exact (hLt_iff ⟨a, ha⟩ ⟨c, hc⟩ true).mpr (iff_of_true (l1.trans l2) rfl)
    · intro hab hbc hac
      have n1 : ¬ X ⟨a, ha⟩ < X ⟨b, hb⟩ := fun l => hab ((hLt_iff ⟨a, ha⟩ ⟨b, hb⟩ true).mpr (iff_of_true l rfl))
      have n2 : ¬ X ⟨b, hb⟩ < X ⟨c, hc⟩ := fun l => hbc ((hLt_iff ⟨b, hb⟩ ⟨c, hc⟩ true).mpr (iff_of_true l rfl))
      have l3 := ((hLt_iff ⟨a, ha⟩ ⟨c, hc⟩ true).mp hac).mpr rfl
      exact absurd l3 (not_lt.mpr ((not_lt.mp n2).trans (not_lt.mp n1)))
  -- 3. seedCount P.1 = D.1 and seedRank P.1 a = i.1
  have hseedRank_eq (a : Fin (nms v).length) (i : Fin D.1) (ei : X a = pt r h [(some i, [])]) :
      seedRank P.1 a.1 = i.1 := by
    let L := (List.range P.1.1).filter fun b => decide (IsSeedRep P.1 b ∧ HasLt P.1 b a.1 true)
    have hcard : L.toFinset.card = seedRank P.1 a.1 := List.toFinset_card_of_nodup (List.nodup_range.filter _)
    rw [← hcard]
    have hp_k (k : Fin i.1) : IsSeedD P.1 (seed_nms v ⟨k.1, k.2.trans i.2⟩).choose.1 :=
      (hSeed_iff _).mpr ⟨(seed_nms v ⟨k.1, k.2.trans i.2⟩).choose.2, ⟨k.1, k.2.trans i.2⟩, by
        change pt r h (nms v)[(seed_nms v ⟨k.1, k.2.trans i.2⟩).choose] = _; rw [(seed_nms v ⟨k.1, k.2.trans i.2⟩).choose_spec]⟩
    let g : Fin i.1 → ℕ := fun k => (exists_seedRep hord (hp_k k)).choose
    have hg_spec (k : Fin i.1) : IsSeedRep P.1 (g k) ∧ X ⟨g k, (exists_seedRep hord (hp_k k)).choose_spec.1.1.1⟩ = pt r h [(some ⟨k.1, k.2.trans i.2⟩, [])] := by
      let j : Fin D.1 := ⟨k.1, k.2.trans i.2⟩
      let p := (seed_nms v j).choose
      have ep : X p = pt r h [(some j, [])] := by change pt r h (nms v)[p] = _; rw [(seed_nms v j).choose_spec]
      have hspec := (exists_seedRep hord (hp_k k)).choose_spec
      refine ⟨hspec.1, ?_⟩
      have n1 : ¬ X p < X ⟨g k, hspec.1.1.1⟩ := fun l => hspec.2.1 ((hLt_iff p ⟨g k, hspec.1.1.1⟩ true).mpr (iff_of_true l rfl))
      have n2 : ¬ X ⟨g k, hspec.1.1.1⟩ < X p := fun l => hspec.2.2 ((hLt_iff ⟨g k, hspec.1.1.1⟩ p true).mpr (iff_of_true l rfl))
      exact (le_antisymm (not_lt.mp n1) (not_lt.mp n2)).trans ep
    have hmem_finset : L.toFinset = (Finset.univ : Finset (Fin i.1)).image g := by
      ext b
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hrep, hlt⟩
        obtain ⟨_, j, ej⟩ := (hSeed_iff b).mp hrep.1
        have hjl : X ⟨b, hb⟩ < X a := ((hLt_iff ⟨b, hb⟩ a true).mp hlt).mpr rfl
        rw [ej, ei, pt_seed, pt_seed] at hjl
        have hji : j < i := (plus r h).seed_strict.lt_iff_lt.mp hjl
        refine ⟨⟨j.1, hji⟩, ?_⟩
        obtain ⟨hrep', ej'⟩ := hg_spec ⟨j.1, hji⟩
        by_contra hne
        have heqX : X ⟨g ⟨j.1, hji⟩, hrep'.1.1⟩ = X ⟨b, hb⟩ := ej'.trans ej.symm
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · rcases hrep.2 _ h1 hrep'.1 with l | l
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨g ⟨j.1, hji⟩, hrep'.1.1⟩ ⟨b, hb⟩ true).mp l).mpr rfl)
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨b, hb⟩ ⟨g ⟨j.1, hji⟩, hrep'.1.1⟩ true).mp l).mpr rfl)
        · rcases hrep'.2 _ h2 hrep.1 with l | l
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨b, hb⟩ ⟨g ⟨j.1, hji⟩, hrep'.1.1⟩ true).mp l).mpr rfl)
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨g ⟨j.1, hji⟩, hrep'.1.1⟩ ⟨b, hb⟩ true).mp l).mpr rfl)
      · rintro ⟨k, rfl⟩
        obtain ⟨hrep', ej'⟩ := hg_spec k
        refine ⟨hrep'.1.1, hrep', (hLt_iff ⟨g k, hrep'.1.1⟩ a true).mpr (iff_of_true ?_ rfl)⟩
        rw [ej', ei, pt_seed, pt_seed]
        exact (plus r h).seed_strict k.2
    have hginj : Function.Injective g := by
      intro k1 k2 heq
      obtain ⟨_, e1⟩ := hg_spec k1
      obtain ⟨_, e2⟩ := hg_spec k2
      have e : pt r h [(some (⟨k1.1, k1.2.trans i.2⟩ : Fin D.1), [])] = pt r h [(some (⟨k2.1, k2.2.trans i.2⟩ : Fin D.1), [])] := by
        rw [← e1, ← e2]; congr 1; exact Fin.ext heq
      rw [pt_seed, pt_seed] at e
      have eq := (plus r h).seed_strict.injective e
      exact Fin.ext (congrArg (Fin.val (n := D.1)) eq)
    rw [hmem_finset, Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hseedCount : seedCount P.1 = D.1 := by
    let L := (List.range P.1.1).filter fun b => decide (IsSeedRep P.1 b)
    have hcard : L.toFinset.card = seedCount P.1 := List.toFinset_card_of_nodup (List.nodup_range.filter _)
    rw [← hcard]
    have hp_j (j : Fin D.1) : IsSeedD P.1 (seed_nms v j).choose.1 :=
      (hSeed_iff _).mpr ⟨(seed_nms v j).choose.2, j, by
        change pt r h (nms v)[(seed_nms v j).choose] = _; rw [(seed_nms v j).choose_spec]⟩
    let g : Fin D.1 → ℕ := fun j => (exists_seedRep hord (hp_j j)).choose
    have hg_spec (j : Fin D.1) : IsSeedRep P.1 (g j) ∧ X ⟨g j, (exists_seedRep hord (hp_j j)).choose_spec.1.1.1⟩ = pt r h [(some j, [])] := by
      let p := (seed_nms v j).choose
      have ep : X p = pt r h [(some j, [])] := by change pt r h (nms v)[p] = _; rw [(seed_nms v j).choose_spec]
      have hspec := (exists_seedRep hord (hp_j j)).choose_spec
      refine ⟨hspec.1, ?_⟩
      have n1 : ¬ X p < X ⟨g j, hspec.1.1.1⟩ := fun l => hspec.2.1 ((hLt_iff p ⟨g j, hspec.1.1.1⟩ true).mpr (iff_of_true l rfl))
      have n2 : ¬ X ⟨g j, hspec.1.1.1⟩ < X p := fun l => hspec.2.2 ((hLt_iff ⟨g j, hspec.1.1.1⟩ p true).mpr (iff_of_true l rfl))
      exact (le_antisymm (not_lt.mp n1) (not_lt.mp n2)).trans ep
    have hmem_finset : L.toFinset = (Finset.univ : Finset (Fin D.1)).image g := by
      ext b
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hrep⟩
        obtain ⟨_, j, ej⟩ := (hSeed_iff b).mp hrep.1
        refine ⟨j, ?_⟩
        obtain ⟨hrep', ej'⟩ := hg_spec j
        by_contra hne
        have heqX : X ⟨g j, hrep'.1.1⟩ = X ⟨b, hb⟩ := ej'.trans ej.symm
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · rcases hrep.2 _ h1 hrep'.1 with l | l
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨g j, hrep'.1.1⟩ ⟨b, hb⟩ true).mp l).mpr rfl)
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨b, hb⟩ ⟨g j, hrep'.1.1⟩ true).mp l).mpr rfl)
        · rcases hrep'.2 _ h2 hrep.1 with l | l
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨b, hb⟩ ⟨g j, hrep'.1.1⟩ true).mp l).mpr rfl)
          · exact lt_irrefl _ (heqX ▸ ((hLt_iff ⟨g j, hrep'.1.1⟩ ⟨b, hb⟩ true).mp l).mpr rfl)
      · rintro ⟨j, rfl⟩
        obtain ⟨hrep', _⟩ := hg_spec j
        exact ⟨hrep'.1.1, hrep'⟩
    have hginj : Function.Injective g := by
      intro j1 j2 heq
      obtain ⟨_, e1⟩ := hg_spec j1
      obtain ⟨_, e2⟩ := hg_spec j2
      have e : pt r h [(some j1, [])] = pt r h [(some j2, [])] := by
        rw [← e1, ← e2]; congr 1; exact Fin.ext heq
      rw [pt_seed, pt_seed] at e
      exact (plus r h).seed_strict.injective e
    rw [hmem_finset, Finset.card_image_of_injective _ hginj, Finset.card_fin]
  -- 4. AllBuilt P.1 via fixed point of tstage
  have hbuilt : AllBuilt P.1 := by
    have hfix := tstage_fix P.1
    let B (a : ℕ) : Prop := ((tstage P.1 P.1.1).getD a none).isSome = true
    have hstep_B (a : ℕ) (ha : a < P.1.1) : (tstepCell P.1 (tstage P.1 P.1.1) a).isSome = true → B a := by
      intro hs
      have e : (tstage P.1 (P.1.1 + 1)).getD a none = (tstage P.1 P.1.1).getD a none := by rw [hfix]
      rw [tstage_getD_succ P.1 P.1.1 a ha] at e
      show ((tstage P.1 P.1.1).getD a none).isSome = true
      rw [← e]; exact hs
    have hB_zero (a : Fin (nms v).length) (ea : X a = pt r h []) : B a.1 := by
      refine hstep_B a.1 a.2 ?_
      unfold tstepCell
      cases hcur : (tstage P.1 P.1.1).getD a.1 none with
      | some _ => rfl
      | none =>
        have hsum : HasSum P.1 a.1 a.1 a.1 := by
          obtain ⟨hi, _⟩ := factx_codex (.base (.sum a a a))
          exact ⟨(codex (.base (.sum a a a)), true),
            hmemP _ true trivial (iff_of_true (by change iadd r h (X a) (X a) = X a; rw [ea, iadd_pt]; rfl) rfl),
            hi, rfl, rfl, rfl, rfl, rfl⟩
        simp [hsum]
    have hB_one (a : Fin (nms v).length) (ea : X a = pt r h [(none, [])]) : B a.1 := by
      refine hstep_B a.1 a.2 ?_
      unfold tstepCell
      cases hcur : (tstage P.1 P.1.1).getD a.1 none with
      | some _ => rfl
      | none =>
        have hone : HasOne P.1 a.1 true := by
          obtain ⟨hi, _⟩ := factx_codex (.base (.one a))
          exact ⟨(codex (.base (.one a)), true),
            hmemP _ true trivial (iff_of_true (by change X a = pt r h [(none, [])]; exact ea) rfl),
            hi, rfl, rfl, rfl⟩
        split_ifs <;> rfl
    have hB_seed (a : Fin (nms v).length) (i : Fin D.1) (ea : X a = pt r h [(some i, [])]) : B a.1 := by
      refine hstep_B a.1 a.2 ?_
      unfold tstepCell
      cases hcur : (tstage P.1 P.1.1).getD a.1 none with
      | some _ => rfl
      | none =>
        have hsd : IsSeedD P.1 a.1 := (hSeed_iff a.1).mpr ⟨a.2, i, ea⟩
        split_ifs <;> rfl
    have hB_mul (j : ℕ) (hj : j < N) (b a : Fin (nms v).length) (hm : imul r h j (X b) = X a) (hb : B b.1) : B a.1 := by
      refine hstep_B a.1 a.2 ?_
      unfold tstepCell
      cases hcur : (tstage P.1 P.1.1).getD a.1 none with
      | some _ => rfl
      | none =>
        split_ifs
        · rfl
        · rfl
        · rfl
        · obtain ⟨hi, _⟩ := factx_codex (.mul j b a)
          have hmem : (codex (.mul j b a), true) ∈ P.1.2 := hmemP _ true hj (iff_of_true hm rfl)
          have hfilt : (codex (.mul j b a), true) ∈ P.1.2.filter (fun f => decide (In P.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a.1 ∧
              ((tstage P.1 P.1.1).getD f.1.2.1 none).isSome = true)) := by
            refine List.mem_filter.mpr ⟨hmem, decide_eq_true ⟨hi, rfl, ?_, rfl, hb⟩⟩
            simp [codex]
          cases hf : (P.1.2.filter _).head? with
          | none =>
            have hnil := List.head?_eq_none_iff.mp hf
            rw [hnil] at hfilt; exact absurd hfilt List.not_mem_nil
          | some f =>
            have hfm := List.mem_filter.mp (List.mem_of_head? hf)
            have hfp := of_decide_eq_true hfm.2
            have hmul_some : (findMul P.1 (tstage P.1 P.1.1) a.1).isSome = true := by
              unfold findMul; rw [hf]; dsimp only
              rw [Option.isSome_map]; exact hfp.2.2.2.2
            cases hfmul : findMul P.1 (tstage P.1 P.1.1) a.1 with
            | none => rw [hfmul] at hmul_some; exact Bool.noConfusion hmul_some
            | some _ => rfl
    have hB_sum (b c a : Fin (nms v).length) (hs : iadd r h (X b) (X c) = X a) (hb : B b.1) (hc : B c.1) : B a.1 := by
      refine hstep_B a.1 a.2 ?_
      unfold tstepCell
      cases hcur : (tstage P.1 P.1.1).getD a.1 none with
      | some _ => rfl
      | none =>
        split_ifs
        · rfl
        · rfl
        · rfl
        · cases hfmul : findMul P.1 (tstage P.1 P.1.1) a.1 with
          | some _ => rfl
          | none =>
            obtain ⟨hi, _⟩ := factx_codex (.base (.sum b c a))
            have hmem : (codex (.base (.sum b c a)), true) ∈ P.1.2 := hmemP _ true trivial (iff_of_true hs rfl)
            have hfilt : (codex (.base (.sum b c a)), true) ∈ P.1.2.filter (fun f => decide (In P.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a.1 ∧
                ((tstage P.1 P.1.1).getD f.1.2.1 none).isSome = true ∧ ((tstage P.1 P.1.1).getD f.1.2.2.1 none).isSome = true)) :=
              List.mem_filter.mpr ⟨hmem, decide_eq_true ⟨hi, rfl, rfl, rfl, hb, hc⟩⟩
            cases hf : (P.1.2.filter _).head? with
            | none =>
              have hnil := List.head?_eq_none_iff.mp hf
              rw [hnil] at hfilt; exact absurd hfilt List.not_mem_nil
            | some f =>
              have hfm := List.mem_filter.mp (List.mem_of_head? hf)
              have hfp := of_decide_eq_true hfm.2
              unfold findSum; rw [hf]; dsimp only
              cases hb1 : (tstage P.1 P.1.1).getD f.1.2.1 none with
              | none => rw [hb1] at hfp; exact Bool.noConfusion hfp.2.2.2.2.1
              | some _ =>
                cases hb2 : (tstage P.1 P.1.1).getD f.1.2.2.1 none with
                | none => rw [hb2] at hfp; exact Bool.noConfusion hfp.2.2.2.2.2
                | some _ => rfl
    have hterms : ∀ L ∈ v ++ sds D.1, ∀ t ∈ nrm L, ∀ l l', t.2 = l ++ l' → ∀ a : Fin (nms v).length, X a = pt r h [(t.1, l)] → B a.1 := by
      intro L hL t ht l
      induction l using List.reverseRecOn with
      | nil =>
        intro l' _ a ea
        rcases t with ⟨_ | i, ex⟩
        · exact hB_one a ea
        · exact hB_seed a i ea
      | append_singleton l j ih =>
        intro l' e a ea
        have e2 : t.2 = l ++ ([j] ++ l') := by rw [e, List.append_assoc]
        obtain ⟨b, eb, -⟩ := ptl_mem r h (v := nms v) (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, l, _, e2, rfl⟩)) : [(t.1, l)] ∈ nms v)
        have hj : j < N := hN L hL t ht j (by rw [e]; simp)
        refine hB_mul j hj b a ?_ (ih _ e2 b eb)
        rw [ea]; change imul r h j (ptl r h (nms v) b) = _; rw [eb, imul_pt]
    have hends : ∀ K : Tm (Fin D.1), ∀ L ∈ v ++ sds D.1, ∀ K', nrm L = K' ++ K → ∀ a : Fin (nms v).length, X a = pt r h K → B a.1 := by
      intro K
      induction K with
      | nil => exact fun _ _ _ _ a ea => hB_zero a ea
      | cons t K ih =>
        intro L hL K' e a ea
        have e2 : nrm L = (K' ++ [t]) ++ K := by rw [e, List.append_assoc]; rfl
        have ht : t ∈ nrm L := by rw [e]; simp
        obtain ⟨b, eb, -⟩ := ptl_mem r h (v := nms v) (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, t.2, [], (List.append_nil _).symm, rfl⟩)) : [(t.1, t.2)] ∈ nms v)
        obtain ⟨c, ec, -⟩ := ptl_mem r h (v := nms v) (mem_clo.mpr (.inr (.inl ⟨L, hL, _, e2⟩)) : K ∈ nms v)
        refine hB_sum b c a ?_ (hterms L hL t ht t.2 [] (List.append_nil _).symm b eb) (ih L hL _ e2 c ec)
        rw [ea]; change iadd r h (ptl r h (nms v) b) (ptl r h (nms v) c) = _; rw [eb, ec, iadd_pt]; rfl
    intro a ha
    let af : Fin (nms v).length := ⟨a, ha⟩
    rcases mem_clo.mp (List.getElem_mem ha : (nms v)[a] ∈ clo (v ++ sds D.1)) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t, ht, l, l', e, e'⟩
    · exact hends (nrm (nms v)[a]) (nms v)[a] m [] rfl af ((pt_eq_iff r h _ _).mpr (nrm_idem _).symm)
    · exact hends _ L hL K' e af rfl
    · exact hterms L hL t ht l l' e af (congrArg (pt r h) e')
  -- 5. Exact equality of termsOf P.1 with nrm ((nms v)[a].map (ren Fin.val)), and IsCp P.1 (termsOf P.1)
  let XN : Fin (nms v).length → (plus r h).Iter ℕ := fun a => pt r h ((nms v)[a].map (ren Fin.val))
  have hXNcop : Cop r h (patx P.1) XN := by
    intro f hf
    have a1 := alk_names r h Fin.val_strictMono (fun a : Fin (nms v).length => (nms v)[a]) f.1 (by rcases f.1 with _ | _ | _ <;> trivial)
    exact a1.symm.trans (hXcop f hf)
  obtain ⟨ρN, hρN, hseedN, hXN_eq⟩ := termsOf_sound r h hord hbuilt hXNcop
  have hρN_val (i : Fin (seedCount P.1)) : ρN i = i.1 := by
    let j : Fin D.1 := ⟨i.1, hseedCount ▸ i.2⟩
    obtain ⟨p, ep⟩ := seed_nms v j
    have hpX : X p = pt r h [(some j, [])] := by change pt r h (nms v)[p] = _; rw [ep]
    have hps : IsSeedD P.1 p.1 := (hSeed_iff p.1).mpr ⟨p.2, j, hpX⟩
    have hsr : seedRank P.1 p.1 = j.1 := hseedRank_eq p j hpX
    have e1 := hseedN p hps
    have e2 : XN p = pt r h [(some j.1, [])] := by
      change pt r h ((nms v)[p].map (ren Fin.val)) = _; rw [ep]; rfl
    rw [e2, pt_seed, pt_seed] at e1
    have eq := (plus r h).seed_strict.injective e1
    have ei : (⟨seedRank P.1 p.1, seedRank_lt_seedCount P.1 p.1 hord hps⟩ : Fin (seedCount P.1)) = i := Fin.ext hsr
    rw [ei] at eq
    exact eq.symm
  have hterms_eq (a : Fin (nms v).length) :
      (termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2) = nrm ((nms v)[a].map (ren Fin.val)) := by
    have e := hXN_eq a
    have eren : (liftTm ((termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2)) (termsOf_seeds_lt P.1 hord a)).map (ren ρN) =
        (termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2) := by
      have : ρN = Fin.val := funext hρN_val
      rw [this, liftTm_val]
    rw [eren] at e
    have en := (pt_eq_iff r h _ _).mp e
    rw [termsOf_nrm P.1 a] at en
    exact en.symm
  have hcp : IsCp P.1 (termsOf P.1) := by
    rw [isCp_iff r h P.1 (termsOf P.1)]
    have epts : pts r h P.1.1 (termsOf P.1) = XN := funext fun a => by
      change pt r h ((termsOf P.1).getD a.1 []) = pt r h ((nms v)[a].map (ren Fin.val))
      have eg : (termsOf P.1).getD a.1 [] = (termsOf P.1)[a.1]'(by rw [termsOf_len]; exact a.2) := by
        simp [List.getD_eq_getElem?_getD, termsOf_len, a.2]
      rw [eg, hterms_eq a]
      exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
    rw [epts]; exact hXNcop
  -- 6. Closed (seedData P) and MovsSent P
  obtain ⟨ρ0, hρ0, hE0⟩ := closed_high (α := ω ^ (ω : Ordinal.{u})) le_rfl hD
  have hseedPairs_iff (l : List (ℕ × ℕ)) (hl : l ∈ D.2) (i j : ℕ) :
      (i, j) ∈ seedPairs P.1 ((genM v l).map fun q => (q.1.1, q.2.1.1, q.2.2)) ↔
        i < D.1 ∧ j < D.1 ∧ (i, j) ∈ l := by
    obtain ⟨σ, hσ, hσK⟩ := hE0 ⟨l, hl⟩
    constructor
    · intro hmem
      simp only [seedPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨q, ⟨hqm, hq1, hq2, hqs⟩, eqij⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqij
      obtain ⟨⟨a', b', s'⟩, hq'm, eq'⟩ := hqm
      rcases q with ⟨qa, qb, qs⟩
      have ea : a'.1 = qa := congrArg Prod.fst eq'
      have eb : b'.1 = qb := congrArg (fun x => x.2.1) eq'
      have es : s' = qs := congrArg (fun x => x.2.2) eq'
      obtain ⟨_, i', ei'⟩ := (hSeed_iff qa).mp hq1
      obtain ⟨_, j', ej'⟩ := (hSeed_iff qb).mp hq2
      have hsr1 : seedRank P.1 qa = i'.1 := hseedRank_eq ⟨qa, hq1.1⟩ i' ei'
      have hsr2 : seedRank P.1 qb = j'.1 := hseedRank_eq ⟨qb, hq2.1⟩ j' ej'
      rw [hsr1, hsr2]
      refine ⟨i'.2, j'.2, ?_⟩
      obtain ⟨κ, hκ1, hκ2⟩ := mem_genM.mp hq'm
      have eq1 : a' = ⟨qa, hq1.1⟩ := Fin.ext ea
      have eq2 : b' = ⟨qb, hq2.1⟩ := Fin.ext eb
      have eq3 : s' = true := es.trans hqs
      subst eq1; subst eq2; subst eq3
      have en1 : nrm (nms v)[qa] = [(some i', [])] := (pt_eq_iff r h _ _).mp ei'
      obtain ⟨t0, ht0, et0⟩ := mem_nrm_fst (show (some i', []) ∈ nrm (nms v)[qa] by rw [en1]; simp)
      have hmem_l : (i'.1, (κ i').1) ∈ l := hκ1 t0 ht0 i' et0.symm
      have hκ_eq : κ i' = j' := by
        have h1 : pt r h (((nms v)[qa].map (ren κ)).map (ren ρ0)) = pt r h ((nms v)[qb].map (ren ρ0)) :=
          (ren_eq r h hρ0 _ _).mpr ((pt_eq_iff r h _ _).mpr (hκ2.mpr rfl))
        have h2 : ((nms v)[qa].map (ren κ)).map (ren ρ0) = ((nms v)[qa].map (ren ρ0)).map (ren σ) := by
          rw [ren_comp, ren_comp]
          exact ren_congr fun t ht k hk => (hσK k (κ k) (hκ1 t ht k hk)).symm
        rw [h2, ← ext_name r h hσ] at h1
        have ea' : pt r h ((nms v)[qa].map (ren ρ0)) = (plus r h).seed (ρ0 i') := by
          have ei0 : pt r h (nms v)[qa] = pt r h [(some i', [])] := ei'
          rw [(ren_eq r h hρ0 _ _).mpr ei0, List.map_singleton, ren, Option.map_some, pt_seed]
        have eb' : pt r h ((nms v)[qb].map (ren ρ0)) = (plus r h).seed (ρ0 j') := by
          have ej0 : pt r h (nms v)[qb] = pt r h [(some j', [])] := ej'
          rw [(ren_eq r h hρ0 _ _).mpr ej0, List.map_singleton, ren, Option.map_some, pt_seed]
        rw [ea', eb', (plus r h).ext_seed] at h1
        have hσeq : σ (ρ0 i') = ρ0 j' := (plus r h).seed_strict.injective h1
        have hσk : σ (ρ0 i') = ρ0 (κ i') := hσK i' (κ i') hmem_l
        exact hρ0.injective (hσk.symm.trans hσeq)
      rw [← hκ_eq]; exact hmem_l
    · rintro ⟨hi, hj, hij⟩
      let i' : Fin D.1 := ⟨i, hi⟩
      let j' : Fin D.1 := ⟨j, hj⟩
      obtain ⟨a, ea⟩ := seed_nms v i'
      obtain ⟨b, eb⟩ := seed_nms v j'
      have hsa : IsSeedD P.1 a.1 := (hSeed_iff a.1).mpr ⟨a.2, i', by change pt r h (nms v)[a] = _; rw [ea]⟩
      have hsb : IsSeedD P.1 b.1 := (hSeed_iff b.1).mpr ⟨b.2, j', by change pt r h (nms v)[b] = _; rw [eb]⟩
      have hsra : seedRank P.1 a.1 = i := hseedRank_eq a i' (by change pt r h (nms v)[a] = _; rw [ea])
      have hsrb : seedRank P.1 b.1 = j := hseedRank_eq b j' (by change pt r h (nms v)[b] = _; rw [eb])
      have hsent : Sent l (nms v)[a] (nms v)[b] true := by
        rw [ea, eb]
        refine ⟨fun _ => j', fun t ht k hk => ?_, iff_of_true rfl rfl⟩
        rw [List.mem_singleton.mp ht] at hk
        rcases Option.some.inj hk with rfl
        exact hij
      simp only [seedPairs, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(a.1, b.1, true), ⟨⟨(a, b, true), mem_genM.mpr hsent, rfl⟩, hsa, hsb, rfl⟩,
        Prod.ext hsra hsrb⟩
  have hcl : Closed (seedData P) := by
    obtain ⟨e, he, gD⟩ := hD
    refine ⟨e, ?_, ?_⟩
    · simpa [seedData, hseedCount] using he
    · refine ⟨by simpa [seedData, hseedCount] using gD.1, ?_, ?_⟩
      · intro i hi
        have hi' : i < D.1 - 1 := by simpa [seedData, hseedCount] using hi
        rcases gD.2.1 i hi' with h0 | ⟨l, hl, h1, t, ht, h2, b, hb, hbt, h3⟩
        · exact Or.inl h0
        · refine Or.inr ⟨seedPairs P.1 ((genM v l).map fun q => (q.1.1, q.2.1.1, q.2.2)), ?_, ?_, t, ht, h2, b, hb, hbt, ?_⟩
          · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
          · exact (hseedPairs_iff l hl (i + 1) (i + 1)).mpr ⟨by omega, by omega, h1⟩
          · exact (hseedPairs_iff l hl b i).mpr ⟨by omega, by omega, h3⟩
      · intro l' hl' p hp q hq hp1 hp2 hq1 hq2
        simp only [seedData, hseedCount] at hp1 hp2 hq1 hq2 ⊢
        obtain ⟨lP, hlP, rfl⟩ := List.mem_map.mp hl'
        obtain ⟨lM, hlM, rfl⟩ := List.mem_map.mp hlP
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlM
        have hp' := (hseedPairs_iff l hl p.1 p.2).mp hp
        have hq' := (hseedPairs_iff l hl q.1 q.2).mp hq
        exact gD.2.2 l hl p hp'.2.2 q hq'.2.2 hp1 hp2 hq1 hq2
  -- 7. MovsSent P
  have hmov : MovsSent P := by
    intro lP hlP q hq hq1 hq2
    obtain ⟨lM, hlM, rfl⟩ := List.mem_map.mp hlP
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlM
    obtain ⟨⟨a', b', s'⟩, hq'm, eq'⟩ := List.mem_map.mp hq
    rcases q with ⟨qa, qb, qs⟩
    have ea : a'.1 = qa := congrArg Prod.fst eq'
    have eb : b'.1 = qb := congrArg (fun x => x.2.1) eq'
    have es : s' = qs := congrArg (fun x => x.2.2) eq'
    obtain ⟨κ, hκ1, hκ2⟩ := mem_genM.mp hq'm
    have eq1 : a' = ⟨qa, hq1⟩ := Fin.ext ea
    have eq2 : b' = ⟨qb, hq2⟩ := Fin.ext eb
    subst eq1; subst eq2; subst es
    let sp := seedPairs P.1 ((genM v l).map fun r => (r.1.1, r.2.1.1, r.2.2))
    have gD := gapsOf_spec hD
    have hfun (i : ℕ) (hi : i < D.1) (j1 j2 : ℕ) (h1 : (i, j1) ∈ sp) (h2 : (i, j2) ∈ sp) : j1 = j2 := by
      have p1 := (hseedPairs_iff l hl i j1).mp h1
      have p2 := (hseedPairs_iff l hl i j2).mp h2
      exact gaps_functional gD hl hi p1.2.1 p2.2.1 p1.2.2 p2.2.2
    have eka : (termsOf P.1).getD qa [] = nrm ((nms v)[qa].map (ren Fin.val)) := by
      have eg : (termsOf P.1).getD qa [] = (termsOf P.1)[qa]'(by rw [termsOf_len]; exact hq1) := by
        simp [List.getD_eq_getElem?_getD, termsOf_len, hq1]
      rw [eg, hterms_eq ⟨qa, hq1⟩]; rfl
    have ekb : (termsOf P.1).getD qb [] = nrm ((nms v)[qb].map (ren Fin.val)) := by
      have eg : (termsOf P.1).getD qb [] = (termsOf P.1)[qb]'(by rw [termsOf_len]; exact hq2) := by
        simp [List.getD_eq_getElem?_getD, termsOf_len, hq2]
      rw [eg, hterms_eq ⟨qb, hq2⟩]; rfl
    rw [SentN, eka, ekb]
    have hdom_eq : ∀ t ∈ nrm ((nms v)[qa].map (ren Fin.val)), ∀ i, t.1 = some i →
        ∃ hi : i < D.1, imgOf sp i = some (κ ⟨i, hi⟩).1 := by
      intro t ht i hi
      obtain ⟨u, hu, eu⟩ := mem_nrm_fst ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      rcases w with ⟨_ | k, ex⟩
      · simp [ren] at eu; rw [hi] at eu; simp at eu
      · simp only [ren, Option.map_some] at eu
        have ek : k.1 = i := Option.some.inj (eu.symm.trans hi)
        subst ek
        refine ⟨k.2, (imgOf_some_iff (hfun k.1 k.2)).mpr ?_⟩
        exact (hseedPairs_iff l hl k.1 (κ k).1).mpr ⟨k.2, (κ k).2, hκ1 (some k, ex) hw k rfl⟩
    refine ⟨fun t ht i hi => ?_, ?_⟩
    · obtain ⟨_, eimg⟩ := hdom_eq t ht i hi
      rw [eimg]; rfl
    · obtain ⟨σ, hσ, hσK⟩ := hE0 ⟨l, hl⟩
      have hne0 : Nonempty (Iio (ω ^ (ω : Ordinal.{u}))) := ⟨⟨0, opow_pos _ omega0_pos⟩⟩
      let ρ0' : ℕ → Iio (ω ^ (ω : Ordinal.{u})) := fun n => if hn : n < D.1 then ρ0 ⟨n, hn⟩ else Classical.arbitrary _
      have hρ0' (i : Fin D.1) : ρ0' i.1 = ρ0 i := by simp [ρ0', i.2]
      have hL1 : ∀ u ∈ nrm ((nms v)[qa].map (ren Fin.val)), ∀ i, u.1 = some i → i < D.1 := by
        intro u hu i hi; exact (hdom_eq u hu i hi).1
      have hL1' : ∀ u ∈ (nrm ((nms v)[qa].map (ren Fin.val))).map (ren fun i => (imgOf sp i).getD 0), ∀ j, u.1 = some j → j < D.1 := by
        intro u hu j hj
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        rcases t with ⟨_ | i, ex⟩
        · simp [ren] at hj
        · simp only [ren, Option.map_some, Option.some.injEq] at hj
          obtain ⟨hi, eimg⟩ := hdom_eq (some i, ex) ht i rfl
          rw [eimg, Option.getD_some] at hj; subst hj
          exact (κ ⟨i, hi⟩).2
      have hL2 : ∀ u ∈ nrm ((nms v)[qb].map (ren Fin.val)), ∀ i, u.1 = some i → i < D.1 := by
        intro u hu i hi
        obtain ⟨w, hw, ew⟩ := mem_nrm_fst hu
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
        rcases z with ⟨_ | k, ex⟩
        · simp [ren] at ew; rw [hi] at ew; simp at ew
        · simp only [ren, Option.map_some] at ew
          have ek : k.1 = i := Option.some.inj (ew.symm.trans hi)
          subst ek; exact k.2
      have hpt1 : pt r h (((nrm ((nms v)[qa].map (ren Fin.val))).map (ren fun i => (imgOf sp i).getD 0)).map (ren ρ0')) =
          pt r h (((nms v)[qa].map (ren κ)).map (ren ρ0)) := by
        have hstep1 : ((nrm ((nms v)[qa].map (ren Fin.val))).map (ren fun i => (imgOf sp i).getD 0)).map (ren ρ0') =
            ((nrm ((nms v)[qa].map (ren Fin.val))).map (ren ρ0')).map (ren σ) := by
          rw [ren_comp, ren_comp]
          refine ren_congr fun t ht i hi => ?_
          obtain ⟨hlt, eimg⟩ := hdom_eq t ht i hi
          change ρ0' ((imgOf sp i).getD 0) = σ (ρ0' i)
          rw [eimg, Option.getD_some, hρ0' ⟨i, hlt⟩, hρ0' (κ ⟨i, hlt⟩)]
          have hmem_l := ((hseedPairs_iff l hl i (κ ⟨i, hlt⟩).1).mp ((imgOf_some_iff (hfun i hlt)).mp eimg)).2.2
          exact (hσK ⟨i, hlt⟩ (κ ⟨i, hlt⟩) hmem_l).symm
        rw [hstep1, ← ext_name r h hσ]
        have hL0 : ∀ u ∈ (nms v)[qa].map (ren Fin.val), ∀ i, u.1 = some i → i < D.1 := by
          intro u hu i hi
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
          rcases z with ⟨_ | k, ex⟩
          · simp [ren] at hi
          · simp only [ren, Option.map_some, Option.some.injEq] at hi; subst hi; exact k.2
        rw [pt_nrm_ren r h hρ0 hρ0' hL0, ren_comp]
        have hr0 : ((nms v)[qa].map (ren (ρ0' ∘ Fin.val))) = (nms v)[qa].map (ren ρ0) :=
          ren_congr fun _ _ k _ => hρ0' k
        rw [hr0, ext_name r h hσ, ren_comp, ren_comp]
        congr 1
        exact ren_congr fun t ht k hk => hσK k (κ k) (hκ1 t ht k hk)
      have hpt2 : pt r h ((nrm ((nms v)[qb].map (ren Fin.val))).map (ren ρ0')) =
          pt r h ((nms v)[qb].map (ren ρ0)) := by
        have hL0' : ∀ u ∈ (nms v)[qb].map (ren Fin.val), ∀ i, u.1 = some i → i < D.1 := by
          intro u hu i hi
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
          rcases z with ⟨_ | k, ex⟩
          · simp [ren] at hi
          · simp only [ren, Option.map_some, Option.some.injEq] at hi; subst hi; exact k.2
        rw [pt_nrm_ren r h hρ0 hρ0' hL0', ren_comp]
        congr 1
        exact ren_congr fun _ _ k _ => hρ0' k
      have heq_iff : nrm ((nrm ((nms v)[qa].map (ren Fin.val))).map (ren fun i => (imgOf sp i).getD 0)) =
          nrm (nrm ((nms v)[qb].map (ren Fin.val))) ↔
          nrm ((nms v)[qa].map (ren κ)) = nrm (nms v)[qb] := by
        rw [← pt_eq_iff r h (I := ℕ), ← pt_eq_iff r h (I := Fin D.1)]
        rw [← ren_eq r h hρ0, ← hpt1, ← hpt2]
        rw [← liftTm_ren ρ0 ρ0' hρ0' _ hL1', ← liftTm_ren ρ0 ρ0' hρ0' _ hL2, ren_eq r h hρ0]
        rw [← ren_eq r h Fin.val_strictMono, liftTm_val, liftTm_val]
      exact heq_iff.trans hκ2
  exact ⟨hord, hbuilt, hcp, hcl, hmov⟩

/-- **Completeness of `ClosedJ`**: every copy of any `JPat n` along any nonempty ordinal `α`
lies inside a copy of a `ClosedJ` pattern containing it. -/
theorem closedJ_in {α : Ordinal.{w}} [Nonempty (Iio α)] {n : ℕ} (P : JPat n)
    (x : Fin n → (plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (Q : JDat) (e : Fin n → Fin Q.1.1) (y : Fin Q.1.1 → (plus r h).Iter (Iio α)),
      ClosedJ Q ∧ P.In (jpat Q) e ∧ JCop r h (jpat Q) y ∧ y ∘ e = x := by
  obtain ⟨D, v, N, e, y, hD, hN, hIn, hy, hye⟩ := gen_in r h P x hx
  refine ⟨jcode (gen r h D v N), e, y, gen_closedJ r h hD v hN, ?_, ?_, hye⟩
  · rwa [jpat_jcode]
  · rwa [jpat_jcode]

end GenBridge

/-! ### 7. Primitive recursiveness of `ClosedJ` (`closedJ_primrec`) -/

section PrimrecClosedJ

theorem pr_replicate_none : Primrec fun n : ℕ => List.replicate n (none : Option (Tm ℕ)) :=
  (Primrec.list_map Primrec.list_range (Primrec.const (none : Option (Tm ℕ))).to₂).of_eq fun n => by
    simp

theorem pr_in_cd {A : Type*} [Primcodable A] {n : A → ℕ} {c : A → Cd} (hn : Primrec n) (hc : Primrec c) :
    PrimrecPred fun x => In (n x) (c x) :=
  (pr_lt (Primrec.fst.comp (Primrec.snd.comp hc)) hn).and
    ((pr_lt (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn).and
      (pr_lt (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn))

theorem hasLt_primrec : PrimrecPred fun x : Dat × ℕ × ℕ × Bool => HasLt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold HasLt
  refine pr_ex (Primrec.snd.comp Primrec.fst) ?_
  have D1 : Primrec fun y : (Dat × ℕ × ℕ × Bool) × (Cd × Bool) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f1 : Primrec fun y : (Dat × ℕ × ℕ × Bool) × (Cd × Bool) => y.2.1 := Primrec.fst.comp Primrec.snd
  have f2 : Primrec fun y : (Dat × ℕ × ℕ × Bool) × (Cd × Bool) => y.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_in_cd D1 f1).and
    ((pr_eq (Primrec.fst.comp f1) (Primrec.const 0)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp f1)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).and
        ((pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp f1))) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).and
          (Primrec.eq.comp f2 (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))

theorem hasSum_primrec : PrimrecPred fun x : Dat × ℕ × ℕ × ℕ => HasSum x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold HasSum
  refine pr_ex (Primrec.snd.comp Primrec.fst) ?_
  have D1 : Primrec fun y : (Dat × ℕ × ℕ × ℕ) × (Cd × Bool) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f1 : Primrec fun y : (Dat × ℕ × ℕ × ℕ) × (Cd × Bool) => y.2.1 := Primrec.fst.comp Primrec.snd
  have f2 : Primrec fun y : (Dat × ℕ × ℕ × ℕ) × (Cd × Bool) => y.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_in_cd D1 f1).and
    ((pr_eq (Primrec.fst.comp f1) (Primrec.const 1)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp f1)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).and
        ((pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp f1))) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).and
          ((pr_eq (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp f1))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).and
            (Primrec.eq.comp f2 (Primrec.const true))))))

theorem hasClosed_primrec : PrimrecPred fun x : Dat × ℕ => HasClosed x.1 x.2 := by
  unfold HasClosed
  refine pr_ex (Primrec.snd.comp Primrec.fst) ?_
  have D1 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f1 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.2.1 := Primrec.fst.comp Primrec.snd
  have f2 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_in_cd D1 f1).and
    ((pr_eq (Primrec.fst.comp f1) (Primrec.const 2)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp f1)) (Primrec.snd.comp Primrec.fst)).and
        (Primrec.eq.comp f2 (Primrec.const true))))

theorem hasOne_primrec : PrimrecPred fun x : Dat × ℕ × Bool => HasOne x.1 x.2.1 x.2.2 := by
  unfold HasOne
  refine pr_ex (Primrec.snd.comp Primrec.fst) ?_
  have D1 : Primrec fun y : (Dat × ℕ × Bool) × (Cd × Bool) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f1 : Primrec fun y : (Dat × ℕ × Bool) × (Cd × Bool) => y.2.1 := Primrec.fst.comp Primrec.snd
  have f2 : Primrec fun y : (Dat × ℕ × Bool) × (Cd × Bool) => y.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_in_cd D1 f1).and
    ((pr_eq (Primrec.fst.comp f1) (Primrec.const 3)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp f1)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).and
        (Primrec.eq.comp f2 (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))

theorem hasInd_primrec : PrimrecPred fun x : Dat × ℕ => HasInd x.1 x.2 := by
  unfold HasInd
  refine pr_ex (Primrec.snd.comp Primrec.fst) ?_
  have D1 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f1 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.2.1 := Primrec.fst.comp Primrec.snd
  have f2 : Primrec fun y : (Dat × ℕ) × (Cd × Bool) => y.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_in_cd D1 f1).and
    ((pr_eq (Primrec.fst.comp f1) (Primrec.const 4)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp f1)) (Primrec.snd.comp Primrec.fst)).and
        (Primrec.eq.comp f2 (Primrec.const true))))

theorem isSeedD_primrec : PrimrecRel IsSeedD := by
  unfold IsSeedD
  exact (pr_lt Primrec.snd (Primrec.fst.comp Primrec.fst)).and
    (hasClosed_primrec.and
      (hasInd_primrec.and
        (hasOne_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const false))))))

theorem isSeedRep_primrec : PrimrecRel IsSeedRep := by
  unfold IsSeedRep
  refine isSeedD_primrec.and (pr_all_lt Primrec.snd ?_)
  have pD : Primrec fun y : (Dat × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have pb : Primrec fun y : (Dat × ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  have pc : Primrec fun y : (Dat × ℕ) × ℕ => y.2 := Primrec.snd
  exact pr_imp (isSeedD_primrec.comp pD pc)
    ((hasLt_primrec.comp (Primrec.pair pD (Primrec.pair pc (Primrec.pair pb (Primrec.const true))))).or
      (hasLt_primrec.comp (Primrec.pair pD (Primrec.pair pb (Primrec.pair pc (Primrec.const true))))))

theorem seedOrd_primrec : PrimrecPred SeedOrd := by
  unfold SeedOrd
  refine pr_all_lt Primrec.fst ?_
  have pD : Primrec fun y : Dat × ℕ => y.1 := Primrec.fst
  have pa : Primrec fun y : Dat × ℕ => y.2 := Primrec.snd
  refine pr_imp (isSeedD_primrec.comp pD pa) ?_
  refine (hasLt_primrec.comp (Primrec.pair pD (Primrec.pair pa (Primrec.pair pa (Primrec.const true))))).not.and ?_
  refine pr_all_lt (Primrec.fst.comp pD) ?_
  have pD2 : Primrec fun z : (Dat × ℕ) × ℕ => z.1.1 := pD.comp Primrec.fst
  have pa2 : Primrec fun z : (Dat × ℕ) × ℕ => z.1.2 := pa.comp Primrec.fst
  have pb2 : Primrec fun z : (Dat × ℕ) × ℕ => z.2 := Primrec.snd
  refine pr_imp (isSeedD_primrec.comp pD2 pb2) ?_
  have h1 : PrimrecPred fun z : (Dat × ℕ) × ℕ =>
      ¬ HasLt z.1.1 z.1.2 z.2 true → ¬ HasLt z.1.1 z.2 z.1.2 true → HasLt z.1.1 z.1.2 z.2 false ∧ HasLt z.1.1 z.2 z.1.2 false :=
    pr_imp (hasLt_primrec.comp (Primrec.pair pD2 (Primrec.pair pa2 (Primrec.pair pb2 (Primrec.const true))))).not
      (pr_imp (hasLt_primrec.comp (Primrec.pair pD2 (Primrec.pair pb2 (Primrec.pair pa2 (Primrec.const true))))).not
        ((hasLt_primrec.comp (Primrec.pair pD2 (Primrec.pair pa2 (Primrec.pair pb2 (Primrec.const false))))).and
          (hasLt_primrec.comp (Primrec.pair pD2 (Primrec.pair pb2 (Primrec.pair pa2 (Primrec.const false)))))))
  refine h1.and (pr_all_lt (Primrec.fst.comp pD2) ?_)
  have pD3 : Primrec fun w : ((Dat × ℕ) × ℕ) × ℕ => w.1.1.1 := pD2.comp Primrec.fst
  have pa3 : Primrec fun w : ((Dat × ℕ) × ℕ) × ℕ => w.1.1.2 := pa2.comp Primrec.fst
  have pb3 : Primrec fun w : ((Dat × ℕ) × ℕ) × ℕ => w.1.2 := pb2.comp Primrec.fst
  have pc3 : Primrec fun w : ((Dat × ℕ) × ℕ) × ℕ => w.2 := Primrec.snd
  refine pr_imp (isSeedD_primrec.comp pD3 pc3) ?_
  have lt_ab := hasLt_primrec.comp (Primrec.pair pD3 (Primrec.pair pa3 (Primrec.pair pb3 (Primrec.const true))))
  have lt_bc := hasLt_primrec.comp (Primrec.pair pD3 (Primrec.pair pb3 (Primrec.pair pc3 (Primrec.const true))))
  have lt_ac := hasLt_primrec.comp (Primrec.pair pD3 (Primrec.pair pa3 (Primrec.pair pc3 (Primrec.const true))))
  exact (pr_imp lt_ab (pr_imp lt_bc lt_ac)).and (pr_imp lt_ab.not (pr_imp lt_bc.not lt_ac.not))

theorem seedRank_primrec : Primrec₂ seedRank := by
  have R : PrimrecRel fun (b : ℕ) (x : Dat × ℕ) => IsSeedRep x.1 b ∧ HasLt x.1 b x.2 true :=
    (isSeedRep_primrec.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).and
      (hasLt_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const true)))))
  exact (Primrec.list_length.comp (R.listFilter.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) Primrec.id)).of_eq
    fun x => by simp [seedRank]

theorem seedCount_primrec : Primrec seedCount := by
  have R : PrimrecRel fun (b : ℕ) (D : Dat) => IsSeedRep D b :=
    isSeedRep_primrec.comp Primrec.snd Primrec.fst
  exact (Primrec.list_length.comp (R.listFilter.comp (Primrec.list_range.comp Primrec.fst) Primrec.id)).of_eq
    fun D => by
      simp only [seedCount, id_eq]; rfl

theorem pr_getD_opt {A : Type*} [Primcodable A] {l : A → List (Option (Tm ℕ))} {i : A → ℕ}
    (hl : Primrec l) (hi : Primrec i) : Primrec fun x => (l x).getD (i x) none :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const none) Primrec.snd.to₂).of_eq fun x => by
    simp [List.getD_eq_getElem?_getD]
    cases (l x)[i x]? <;> rfl

theorem pr_isSome {A B : Type*} [Primcodable A] [Primcodable B] {f : A → Option B} (hf : Primrec f) :
    Primrec fun x => (f x).isSome :=
  (Primrec.option_casesOn hf (Primrec.const false) (Primrec.const true).to₂).of_eq fun x => by
    cases f x <;> rfl

theorem findMul_primrec : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => findMul x.1.1 x.1.2 x.2 := by
  have R : PrimrecRel fun (f : Cd × Bool) (x : (Dat × List (Option (Tm ℕ))) × ℕ) =>
      In x.1.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = x.2 ∧ ((x.1.2).getD f.1.2.1 none).isSome = true := by
    have pD1 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have pcur : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have pa : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.2 :=
      Primrec.snd.comp Primrec.snd
    have pf1 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.1.1 :=
      Primrec.fst.comp Primrec.fst
    have pf2 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact (pr_in_cd pD1 pf1).and
      ((Primrec.eq.comp pf2 (Primrec.const true)).and
        ((pr_le (Primrec.const 5) (Primrec.fst.comp pf1)).and
          ((pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pf1))) pa).and
            (Primrec.eq.comp (pr_isSome (pr_getD_opt pcur (Primrec.fst.comp (Primrec.snd.comp pf1)))) (Primrec.const true)))))
  have hhd : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      (x.1.1.2.filter fun f => decide (In x.1.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = x.2 ∧
        (x.1.2.getD f.1.2.1 none).isSome = true)).head? :=
    (Primrec.list_head?.comp (R.listFilter.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.id)).of_eq
      fun x => by congr
  have hbody : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) =>
      match y.1.1.2.getD y.2.1.2.1 none with
      | some t => some (mulN (y.2.1.1 - 5) t)
      | none => none := by
    have pcur : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) => y.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have pf1 : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) => y.2.1 :=
      Primrec.fst.comp Primrec.snd
    exact (Primrec.option_casesOn (pr_getD_opt pcur (Primrec.fst.comp (Primrec.snd.comp pf1)))
      (Primrec.const none)
      (Primrec.option_some.comp (mulN_primrec.comp
        (Primrec.nat_sub.comp (Primrec.fst.comp (pf1.comp Primrec.fst)) (Primrec.const 5)) Primrec.snd)).to₂).of_eq fun y => by
      cases y.1.1.2.getD y.2.1.2.1 none <;> rfl
  exact (Primrec.option_casesOn hhd (Primrec.const none) hbody.to₂).of_eq fun x => by
    unfold findMul
    cases (x.1.1.2.filter _).head? with
    | none => rfl
    | some f => dsimp only; cases x.1.2.getD f.1.2.1 none <;> rfl

theorem findSum_primrec : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => findSum x.1.1 x.1.2 x.2 := by
  have R : PrimrecRel fun (f : Cd × Bool) (x : (Dat × List (Option (Tm ℕ))) × ℕ) =>
      In x.1.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = x.2 ∧
        ((x.1.2).getD f.1.2.1 none).isSome = true ∧ ((x.1.2).getD f.1.2.2.1 none).isSome = true := by
    have pD1 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have pcur : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have pa : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.2.2 :=
      Primrec.snd.comp Primrec.snd
    have pf1 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.1.1 :=
      Primrec.fst.comp Primrec.fst
    have pf2 : Primrec fun y : (Cd × Bool) × ((Dat × List (Option (Tm ℕ))) × ℕ) => y.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact (pr_in_cd pD1 pf1).and
      ((Primrec.eq.comp pf2 (Primrec.const true)).and
        ((pr_eq (Primrec.fst.comp pf1) (Primrec.const 1)).and
          ((pr_eq (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pf1))) pa).and
            ((Primrec.eq.comp (pr_isSome (pr_getD_opt pcur (Primrec.fst.comp (Primrec.snd.comp pf1)))) (Primrec.const true)).and
              (Primrec.eq.comp (pr_isSome (pr_getD_opt pcur (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pf1))))) (Primrec.const true))))))
  have hhd : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      (x.1.1.2.filter fun f => decide (In x.1.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = x.2 ∧
        (x.1.2.getD f.1.2.1 none).isSome = true ∧ (x.1.2.getD f.1.2.2.1 none).isSome = true)).head? :=
    (Primrec.list_head?.comp (R.listFilter.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.id)).of_eq
      fun x => by congr
  have hinner : Primrec fun z : (((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool)) × Tm ℕ =>
      match z.1.1.1.2.getD z.1.2.1.2.2.1 none with
      | some t2 => some (nrm (z.2 ++ t2))
      | none => none := by
    have pcur2 : Primrec fun z : (((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool)) × Tm ℕ => z.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have pf12 : Primrec fun z : (((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool)) × Tm ℕ => z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact (Primrec.option_casesOn (pr_getD_opt pcur2 (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pf12))))
      (Primrec.const none)
      (Primrec.option_some.comp (nrm_pr.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).of_eq fun z => by
      cases z.1.1.1.2.getD z.1.2.1.2.2.1 none <;> rfl
  have hbody : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) =>
      match y.1.1.2.getD y.2.1.2.1 none, y.1.1.2.getD y.2.1.2.2.1 none with
      | some t1, some t2 => some (nrm (t1 ++ t2))
      | _, _ => none := by
    have pcur : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) => y.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have pf1 : Primrec fun y : ((Dat × List (Option (Tm ℕ))) × ℕ) × (Cd × Bool) => y.2.1 :=
      Primrec.fst.comp Primrec.snd
    exact (Primrec.option_casesOn (pr_getD_opt pcur (Primrec.fst.comp (Primrec.snd.comp pf1)))
      (Primrec.const none) hinner.to₂).of_eq fun y => by
      cases y.1.1.2.getD y.2.1.2.1 none with
      | none => rfl
      | some t1 => dsimp only; cases y.1.1.2.getD y.2.1.2.2.1 none <;> rfl
  exact (Primrec.option_casesOn hhd (Primrec.const none) hbody.to₂).of_eq fun x => by
    unfold findSum
    cases (x.1.1.2.filter _).head? <;> rfl

theorem tstepCell_primrec : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => tstepCell x.1.1 x.1.2 x.2 := by
  have pD : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have pcur : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have pa : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ => x.2 := Primrec.snd
  have hmulsum : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      match findMul x.1.1 x.1.2 x.2 with | some t => some t | none => findSum x.1.1 x.1.2 x.2 :=
    (Primrec.option_casesOn findMul_primrec findSum_primrec (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun x => by
      cases findMul x.1.1 x.1.2 x.2 <;> rfl
  have hseed : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      if IsSeedD x.1.1 x.2 then some [(some (seedRank x.1.1 x.2), [])]
      else match findMul x.1.1 x.1.2 x.2 with | some t => some t | none => findSum x.1.1 x.1.2 x.2 :=
    Primrec.ite (isSeedD_primrec.comp pD pa)
      (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.pair (Primrec.option_some.comp (seedRank_primrec.comp pD pa)) (Primrec.const []))
        (Primrec.const [])))
      hmulsum
  have hone : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      if HasOne x.1.1 x.2 true then some [(none, [])]
      else if IsSeedD x.1.1 x.2 then some [(some (seedRank x.1.1 x.2), [])]
      else match findMul x.1.1 x.1.2 x.2 with | some t => some t | none => findSum x.1.1 x.1.2 x.2 :=
    Primrec.ite (hasOne_primrec.comp (Primrec.pair pD (Primrec.pair pa (Primrec.const true))))
      (Primrec.const (some [(none, [])])) hseed
  have hzero : Primrec fun x : (Dat × List (Option (Tm ℕ))) × ℕ =>
      if HasSum x.1.1 x.2 x.2 x.2 then some []
      else if HasOne x.1.1 x.2 true then some [(none, [])]
      else if IsSeedD x.1.1 x.2 then some [(some (seedRank x.1.1 x.2), [])]
      else match findMul x.1.1 x.1.2 x.2 with | some t => some t | none => findSum x.1.1 x.1.2 x.2 :=
    Primrec.ite (hasSum_primrec.comp (Primrec.pair pD (Primrec.pair pa (Primrec.pair pa pa))))
      (Primrec.const (some [])) hone
  exact (Primrec.option_casesOn (pr_getD_opt pcur pa) hzero (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun x => by
    unfold tstepCell
    cases x.1.2.getD x.2 none <;> rfl

theorem tstep_primrec : Primrec₂ tstep :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) tstepCell_primrec

theorem tstage_primrec : Primrec₂ tstage := by
  have hf : Primrec fun D : Dat => List.replicate D.1 (none : Option (Tm ℕ)) :=
    pr_replicate_none.comp Primrec.fst
  have hg : Primrec₂ fun (D : Dat) (p : ℕ × List (Option (Tm ℕ))) => tstep D p.2 :=
    tstep_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec hf hg).of_eq fun D k => by
    induction k with
    | zero => rfl
    | succ k ih => simpa [tstage] using congrArg (tstep D) ih

theorem termsOf_primrec : Primrec termsOf :=
  Primrec.list_map (tstage_primrec.comp Primrec.id Primrec.fst)
    ((Primrec.option_casesOn Primrec.snd (Primrec.const []) Primrec.snd.to₂).of_eq fun y => by cases y.2 <;> rfl)

theorem allBuilt_primrec : PrimrecPred AllBuilt := by
  unfold AllBuilt
  refine pr_all_lt Primrec.fst ?_
  exact Primrec.eq.comp
    (pr_isSome (pr_getD_opt (tstage_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const true)

theorem seedPairs_primrec : Primrec₂ seedPairs := by
  have R : PrimrecRel fun (q : ℕ × ℕ × Bool) (x : Dat × List (ℕ × ℕ × Bool)) =>
      IsSeedD x.1 q.1 ∧ IsSeedD x.1 q.2.1 ∧ q.2.2 = true :=
    (isSeedD_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).and
      ((isSeedD_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).and
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const true)))
  have hfilt : Primrec fun x : Dat × List (ℕ × ℕ × Bool) =>
      x.2.filter fun q => decide (IsSeedD x.1 q.1 ∧ IsSeedD x.1 q.2.1 ∧ q.2.2 = true) :=
    (R.listFilter.comp Primrec.snd Primrec.id).of_eq fun x => by
      exact List.filter_congr fun _ _ => by simp
  have hmap : Primrec₂ fun (x : Dat × List (ℕ × ℕ × Bool)) (q : ℕ × ℕ × Bool) =>
      (seedRank x.1 q.1, seedRank x.1 q.2.1) :=
    Primrec.pair (seedRank_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (seedRank_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.list_map hfilt hmap).of_eq fun x => by rfl

theorem seedData_primrec : Primrec seedData :=
  Primrec.pair (seedCount_primrec.comp Primrec.fst)
    (Primrec.list_map Primrec.snd (seedPairs_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem imgOf_primrec : Primrec₂ imgOf := by
  have R : PrimrecRel fun (p : ℕ × ℕ) (x : List (ℕ × ℕ) × ℕ) => p.1 = x.2 :=
    pr_eq (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have hhd : Primrec fun x : List (ℕ × ℕ) × ℕ => (x.1.filter fun p => decide (p.1 = x.2)).head? :=
    (Primrec.list_head?.comp (R.listFilter.comp Primrec.fst Primrec.id)).of_eq fun x => by congr
  exact (Primrec.option_casesOn hhd (Primrec.const none) (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun x => by unfold imgOf; cases (x.1.filter _).head? <;> rfl

theorem sentN_primrec : PrimrecPred fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool =>
    SentN x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold SentN
  have pl : Primrec fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool => x.1 := Primrec.fst
  have pK : Primrec fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool => x.2.1 := Primrec.fst.comp Primrec.snd
  have pK' : Primrec fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pb : Primrec fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 : PrimrecPred fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool =>
      ∀ t ∈ x.2.1, ∀ i, t.1 = some i → (imgOf x.1 i).isSome = true := by
    have h1' : PrimrecPred fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool =>
        ∀ t ∈ x.2.1, (match t.1 with | none => true | some i => (imgOf x.1 i).isSome) = true := by
      refine pr_all pK ?_
      refine Primrec.eq.comp ?_ (Primrec.const true)
      refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const true)
        (pr_isSome (imgOf_primrec.comp (pl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂).of_eq fun y => by
        cases y.2.1 <;> rfl
    exact h1'.of_eq fun x => by
      refine forall_congr' fun t => imp_congr_right fun _ => ?_
      cases t.1 with
      | none => simp
      | some i => simp
  have hren : Primrec fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool =>
      x.2.1.map (ren fun i => (imgOf x.1 i).getD 0) := by
    refine (Primrec.list_map pK ?_).of_eq fun x => by rfl
    refine Primrec.pair ?_ (Primrec.snd.comp Primrec.snd)
    have himg0 : Primrec fun z : ((List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool) × Nm ℕ) × ℕ =>
        some ((imgOf z.1.1.1 z.2).getD 0) :=
      Primrec.option_some.comp
        ((Primrec.option_casesOn (imgOf_primrec.comp (pl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.const 0) Primrec.snd.to₂).of_eq fun z => by cases imgOf z.1.1.1 z.2 <;> rfl)
    exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const none) himg0.to₂).of_eq fun y => by
      cases y.2.1 <;> rfl
  have heq : PrimrecPred fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool =>
      nrm (x.2.1.map (ren fun i => (imgOf x.1 i).getD 0)) = nrm x.2.2.1 :=
    Primrec.eq.comp (nrm_pr.comp hren) (nrm_pr.comp pK')
  have hbt : PrimrecPred fun x : List (ℕ × ℕ) × Tm ℕ × Tm ℕ × Bool => x.2.2.2 = true :=
    Primrec.eq.comp pb (Primrec.const true)
  exact h1.and (((pr_imp heq hbt).and (pr_imp hbt heq)).of_eq fun x => iff_iff_implies_and_implies.symm)

theorem pr_getD_tm {A : Type*} [Primcodable A] {l : A → List (Tm ℕ)} {i : A → ℕ}
    (hl : Primrec l) (hi : Primrec i) : Primrec fun x => (l x).getD (i x) [] :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const []) Primrec.snd.to₂).of_eq fun x => by
    simp [List.getD_eq_getElem?_getD]
    cases (l x)[i x]? <;> rfl

theorem movsSent_primrec : PrimrecPred MovsSent := by
  unfold MovsSent
  refine pr_all Primrec.snd ?_
  refine pr_all Primrec.snd ?_
  have pP1 : Primrec fun z : (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool) => z.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pl : Primrec fun z : (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool) => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have pq1 : Primrec fun z : (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool) => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have pq2 : Primrec fun z : (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool) => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pqs : Primrec fun z : (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool) => z.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine pr_imp (pr_lt pq1 (Primrec.fst.comp pP1)) (pr_imp (pr_lt pq2 (Primrec.fst.comp pP1)) ?_)
  exact sentN_primrec.comp
    (Primrec.pair (seedPairs_primrec.comp pP1 pl)
      (Primrec.pair (pr_getD_tm (termsOf_primrec.comp pP1) pq1)
        (Primrec.pair (pr_getD_tm (termsOf_primrec.comp pP1) pq2) pqs)))

/-- **`ClosedJ` is a primitive recursive test on arbitrary coded patterns `JDat`.** -/
theorem closedJ_primrec : PrimrecPred ClosedJ := by
  unfold ClosedJ
  exact (seedOrd_primrec.comp Primrec.fst).and
    ((allBuilt_primrec.comp Primrec.fst).and
      ((isCp_primrec.comp Primrec.fst (termsOf_primrec.comp Primrec.fst)).and
        ((closed_primrec.comp seedData_primrec).and movsSent_primrec)))

/-- For every fixed `A : List ℕ`, occurrence of `ClosedJ` patterns along `sm Nat.cast A` is primitive recursive. -/
theorem closedJ_occA_primrec (A : List ℕ) : PrimrecPred fun P : JDat => ClosedJ P ∧ OccA A (seedData P) :=
  closedJ_primrec.and ((occA_primrec A).comp seedData_primrec)

end PrimrecClosedJ

#print axioms closedJ_primrec
#print axioms closedJ_copy
#print axioms closedJ_least
#print axioms closedJ_along
#print axioms closedJ_high
#print axioms closedJ_occA
#print axioms closedJ_occA_primrec
#print axioms gen_closedJ
#print axioms closedJ_in

end LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec

