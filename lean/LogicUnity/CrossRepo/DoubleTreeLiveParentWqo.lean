import LogicUnity.CrossRepo.DotDoubleTreeHistoryRank

/-!
# DOUBLETREE: WQO Dichotomy for Live-Parent Enriched Covers

Advances `ROADMAP.md` Queue target `DOUBLETREE` (components 5, 8, 10), resolving the
open joint-WQO question left by `2026-12-17-1759-dot-doubletree-live-parent.md`.

## Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Positive WQO + rank monotonicity for product covers (`RankCover` and `UnsyncCover`):**
   - `blocks_wqo`: the live-parent block certificate `Blocks` on ordinary forests `F` is a
     well-quasi-order (transferred from `RnRespectingForestWQO.gForest_wqo 1`).
   - `rawPositive_wqo`: raw positive live-parent embeddings `∃ g, RawPositive (pat x) (pat y) g`
     are also a well-quasi-order on `F` (every `GTree 1 Empty` forest embedding induces a
     strictly increasing `RawPositive` map preserving `LiveAnc`).
   - `rankCover_wqo` and `RankCover.sound`: the product cover
     `RankCover P Q := DoubleCover P.diagram Q.diagram ∧ Blocks P.live Q.live` is **both**
     rank-monotone on ordinary-forest tapes and a well-quasi-order (for every `k : ℕ`).
   - `unsyncCover_wqo`: the unsynchronized raw cover
     `DoubleCover P.diagram Q.diagram ∧ ∃ g, RawPositive P.tape Q.tape g` is likewise a WQO.

2. **Negative obstruction — `Synchronized` fails WQO for every `k ≥ 1`:**
   - `antiFull_synchronized_eq`: an explicit sequence `antiFull k hk : ℕ → Full k` of
     ordinary-forest tapes with unit-width `CopyHistory` (`derivedPins = List.range (2*n + 9)`,
     so `pinPerm = Equiv.refl _`) and constant level tags `0 : Fin k` satisfies
     `Synchronized (antiFull k hk m) (antiFull k hk n) → m = n`.
   - `synchronized_not_wqo`: for every `k ≥ 1`, `¬ WellQuasiOrdered (Synchronized (k := k))`.
   - Scope note: `antiFull` uses arbitrary unit-width `CopyHistory` (which the `Full k` /
     `Synchronized` interface permits), not a single-anchor `Logged` `Eiter` run.

3. **Exact ranks and `< ε₀` `R1Calculator` checks (`by decide`):**
   - `antiForest_o` & `antiForest_rank`: `(antiForest n).o = ω * (n + 1 : ℕ) + 2` and
     `HasRankRaw (pat (antiForest n)) (ω * (n + 1 : ℕ) + 2)`.
   - `r1calc_antichain_checks`: `R1Calculator.endpoint` and `intervalCheck` verified by
     `decide` on `ω + 2`, `ω · 2 + 2`, and `ω · 3 + 2`.
-/

namespace LogicUnity.CrossRepo.DoubleTreeLiveParentWqo

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw Proofs.N61
open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO RankLowerBounds
open RnRespectingForestWQO
open scoped Ordinal

/-! ### 1. Live-Parent Definitions (matching `DotDoubleTreeLiveParent` / `Sync`) -/

/-- Decoded live parent address of an ordinary or request-form row. -/
def liveParent (r : Row × ℕ) : ℕ :=
  if r.2 = 2 then 0 else fromEnd r.1 3

@[simp] theorem parent_node (p j : ℕ) : liveParent (nodeRow p j) = p := by
  by_cases h : p = 0
  · simp [liveParent, nodeRow, h]
  · simp [liveParent, nodeRow, h, fromEnd, List.getD]

def tags : F → ℕ → ℕ → List ℕ
  | .nil, _, _ => []
  | .snoc i k, p, j =>
    tags i p j ++ p :: tags k (j + size i) (j + size i + 1)

theorem tags_actual : ∀ (x : F) (p j : ℕ), (enc x p j).map liveParent = tags x p j
  | .nil, _, _ => rfl
  | .snoc i k, p, j => by
    simp [enc, tags, tags_actual i, tags_actual k]

theorem pat_tags_actual (x : F) : ((pat x).drop 2).map liveParent = tags x 0 3 := by
  simp [pat, base, tags_actual]

theorem tags_length : ∀ (x : F) (p j : ℕ), (tags x p j).length = size x
  | .nil, _, _ => rfl
  | .snoc i k, p, j => by
    simp [tags, size, tags_length i, tags_length k]
    omega

def TapeParents (P : Pat) : List ℕ := (P.drop 2).map liveParent

/-- Immediate links in the actual extracted parent column (zero-based relative to `start`). -/
def parentEdge (P : List ℕ) (start i j : ℕ) : Prop :=
  i < j ∧ j < P.length ∧ P.getD j 0 = start + i

/-- Transitive closure of immediate live-parent links. -/
def LiveAnc (P : List ℕ) (start i j : ℕ) : Prop :=
  Relation.TransGen (parentEdge P start) i j

/-- Strictly increasing map on raw rows preserving positive live-parent ancestry. -/
def RawPositive (P Q : Pat) (f : ℕ → ℕ) : Prop :=
  (∀ i < (TapeParents P).length, f i < (TapeParents Q).length) ∧
  (∀ i j, i < j → j < (TapeParents P).length → f i < f j) ∧
  (∀ i j, i < (TapeParents P).length → j < (TapeParents P).length →
    LiveAnc (TapeParents P) 3 i j → LiveAnc (TapeParents Q) 3 (f i) (f j))

abbrev unit (k : F) : F := .snoc .nil k
abbrev append (x y : F) : F := fapp x y

/-- Recursive block certificate between two extracted live-parent forests. -/
inductive Blocks : F → F → Prop
  | nil (y) : Blocks .nil y
  | join {x y x' y'} : Blocks x y → Blocks x' y' → Blocks (append x x') (append y y')
  | hide {x k} : Blocks x k → Blocks x (unit k)
  | keep {c r k} : Blocks (append c r) k → Blocks (append (unit c) r) (unit k)

theorem o_lt_eps (x : F) : x.o < ε_ (0 : Ordinal.{0}) := by
  induction x with
  | nil => exact Ordinal.epsilon_pos _
  | snoc i c hi hc =>
    have clos : IsPrincipal (· + ·) (ε_ (0 : Ordinal.{0})) := by
      rw [← omega0_opow_epsilon 0]; exact isPrincipal_add_omega0_opow _
    exact clos hi (((isNormal_opow one_lt_omega0).strictMono hc).trans_eq (omega0_opow_epsilon 0))

theorem o_lt_power (x : F) : x.o < (ω : Ordinal.{0}) ^ x.o := by
  by_contra! r
  have E := le_antisymm r (right_le_opow _ one_lt_omega0)
  obtain ⟨b, eq⟩ := epsilon_in_range E
  exact (o_lt_eps x).not_ge (((isNormal_veblen 1).monotone zero_le).trans_eq eq)

theorem o_pos_of_nonempty {x : F} (h : x ≠ .nil) : 0 < x.o := by
  cases x with
  | nil => exact (h rfl).elim
  | snoc i k =>
    exact (opow_pos k.o omega0_pos).trans_le le_add_self

@[simp] theorem o_unit (c : F) : (unit c).o = (ω : Ordinal.{0}) ^ c.o := by simp [F.o]

theorem Blocks.rank {x y : F} (H : Blocks x y) : x.o ≤ y.o := by
  induction H with
  | nil => exact zero_le
  | join _ _ hx hy => simpa only [o_fapp] using add_le_add hx hy
  | hide _ ih => rw [o_unit]; exact ih.trans (right_le_opow _ one_lt_omega0)
  | @keep c r k _ ih =>
    simp only [o_fapp, o_unit]
    have hlo : c.o + r.o ≤ k.o := by simpa only [o_fapp] using ih
    by_cases n : r = .nil
    · subst r
      simpa [F.o] using opow_le_opow_right omega0_pos (show c.o ≤ k.o by simpa [F.o] using hlo)
    · have l : c.o < k.o := (lt_add_of_pos_right _ (o_pos_of_nonempty n)).trans_le hlo
      have l' : r.o < (ω : Ordinal.{0}) ^ k.o := (le_add_self.trans hlo).trans_lt (o_lt_power k)
      exact (isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono l) l').le

structure Marked (k : ℕ) where
  diagram : DerivedQiDiagram k
  tape : Pat
  live : F
  actual : pat live = tape

def RankCover {k : ℕ} (P Q : Marked k) : Prop :=
  DoubleCover P.diagram Q.diagram ∧ Blocks P.live Q.live

def UnsyncCover {k : ℕ} (P Q : Marked k) : Prop :=
  DoubleCover P.diagram Q.diagram ∧ ∃ g, RawPositive P.tape Q.tape g

theorem RankCover.sound {k : ℕ} {P Q : Marked k} (e : RankCover P Q)
    {α β : Ordinal.{0}} (hp : HasRankRaw P.tape α) (hq : HasRankRaw Q.tape β) : α ≤ β := by
  rw [← P.actual] at hp
  rw [← Q.actual] at hq
  have lp := hasRankRaw_unique hp (repr_ofF P.live ▸ forest_rank_is_notation P.live)
  have lq := hasRankRaw_unique hq (repr_ofF Q.live ▸ forest_rank_is_notation Q.live)
  simpa only [lp, lq] using e.2.rank

structure Full (k : ℕ) extends Marked k where
  row_bound : ∀ i < (TapeParents tape).length, i + 3 < diagram.M + 1

def AffineWitness {k : ℕ} (P Q : DerivedQiDiagram k)
    (f : Fin (P.M + 1) → Fin (Q.M + 1)) : Prop :=
  StrictMono f ∧
  (∀ i j : Fin (P.M + 1), DerivedR1 P.hist P.M P.lvl i.val j.val →
    DerivedR1 Q.hist Q.M Q.lvl (f i).val (f j).val) ∧
  (∀ i j : Fin (P.M + 1), DerivedR2 P.hist P.M P.lvl i.val j.val →
    DerivedR2 Q.hist Q.M Q.lvl (f i).val (f j).val) ∧
  (∀ i : Fin (P.M + 1), DerivedLvl P.hist P.M P.lvl i.val =
    DerivedLvl Q.hist Q.M Q.lvl (f i).val)

def pinAt {k : ℕ} (D : DerivedQiDiagram k) (i : Fin (D.M + 1)) : Fin (D.M + 1) :=
  ⟨(derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt),
    Nat.lt_succ_of_le (mem_derivedPins_iff.mp (List.getElem_mem _))⟩

noncomputable def pinPerm {k : ℕ} (D : DerivedQiDiagram k) : Fin (D.M + 1) ≃ Fin (D.M + 1) :=
  Equiv.ofBijective (pinAt D) (Finite.injective_iff_bijective.mp (by
    intro i j e
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (derivedPins_nodup D.hist D.M D.lvl)).mp
      (congrArg Fin.val e)))

noncomputable def rawImage {k : ℕ} {P Q : DerivedQiDiagram k}
    (f : Fin (P.M + 1) → Fin (Q.M + 1)) (i : Fin (P.M + 1)) : Fin (Q.M + 1) :=
  pinPerm Q (f ((pinPerm P).symm i))

noncomputable def Synchronized {k : ℕ} (P Q : Full k) : Prop :=
  ∃ f : Fin (P.diagram.M + 1) → Fin (Q.diagram.M + 1), AffineWitness P.diagram Q.diagram f ∧
  ∃ g : ℕ → ℕ, RawPositive P.tape Q.tape g ∧
    ∀ i (h : i < (TapeParents P.tape).length), (rawImage f ⟨i + 3, P.row_bound i h⟩).val = g i + 3

/-! ### 2. Positive WQO Theorems: `Blocks`, `RawPositive`, `RankCover`, `UnsyncCover` -/

/-- Dickson's product lemma for any two WQO relations (where the first is transitive). -/
theorem wqo_prod {α β : Type*} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h1 : WellQuasiOrdered R₁) (h2 : WellQuasiOrdered R₂)
    (htrans1 : ∀ a b c, R₁ a b → R₁ b c → R₁ a c) :
    WellQuasiOrdered (fun (x y : α × β) => R₁ x.1 y.1 ∧ R₂ x.2 y.2) := by
  classical
  intro seq
  have hbad_fin : ∃ N, ∀ n ≥ N, ∃ m > n, R₁ (seq n).1 (seq m).1 := by
    by_contra h
    push Not at h
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (h 0))
      (fun _ prev => Classical.choose (h (prev + 1)))
    have hφ_sm : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      change φ k < Classical.choose (h (φ k + 1))
      have := (Classical.choose_spec (h (φ k + 1))).1
      omega
    have hφ_bad : ∀ k m, m > φ k → ¬ R₁ (seq (φ k)).1 (seq m).1 := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (h 0)).2
      | succ k => exact (Classical.choose_spec (h (φ k + 1))).2
    obtain ⟨i, j, hij, hRij⟩ := h1 (fun k => (seq (φ k)).1)
    exact hφ_bad i (φ j) (hφ_sm hij) hRij
  obtain ⟨N, hN⟩ := hbad_fin
  let ψ : ℕ → { m : ℕ // N ≤ m } :=
    Nat.rec ⟨N, le_rfl⟩ (fun _ prev =>
      ⟨Classical.choose (hN prev.1 prev.2),
        le_trans prev.2 (le_of_lt (Classical.choose_spec (hN prev.1 prev.2)).1)⟩)
  have hψ_step : ∀ k, (ψ k).1 < (ψ (k + 1)).1 ∧ R₁ (seq (ψ k).1).1 (seq (ψ (k + 1)).1).1 := by
    intro k
    exact Classical.choose_spec (hN (ψ k).1 (ψ k).2)
  have hψ_sm : StrictMono (fun k => (ψ k).1) := strictMono_nat_of_lt_succ fun k => (hψ_step k).1
  have hψ_R1 : ∀ i j, i < j → R₁ (seq (ψ i).1).1 (seq (ψ j).1).1 := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact (hψ_step i).2
      · exact htrans1 _ _ _ (ih hlt) (hψ_step j).2
  obtain ⟨i, j, hij, hR2⟩ := h2 (fun k => (seq (ψ k).1).2)
  exact ⟨(ψ i).1, (ψ j).1, hψ_sm hij, hψ_R1 i j hij, hR2⟩

/-- Convert an ordinary forest `F` into a `List (GTree 1 Empty)`. -/
def forestToGForest : F → List (GTree 1 Empty)
  | .nil => []
  | .snoc i k => forestToGForest i ++ [.node 0 (forestToGForest k)]

/-- Convert a `GTree 1 Empty` back to a single-root ordinary forest `F`. -/
def ofGTree : GTree 1 Empty → F
  | .leaf e => Empty.elim e
  | .node _ cs => unit (cs.foldr (fun t acc => append (ofGTree t) acc) .nil)

/-- Convert a `List (GTree 1 Empty)` back to an ordinary forest `F`. -/
def ofGForest (L : List (GTree 1 Empty)) : F :=
  L.foldr (fun t acc => append (ofGTree t) acc) .nil

@[simp] theorem ofGForest_nil : ofGForest [] = .nil := rfl
@[simp] theorem ofGForest_cons (t : GTree 1 Empty) (ts : List (GTree 1 Empty)) :
    ofGForest (t :: ts) = append (ofGTree t) (ofGForest ts) := rfl
@[simp] theorem ofGTree_node (l : Fin 1) (cs : List (GTree 1 Empty)) :
    ofGTree (.node l cs) = unit (ofGForest cs) := by
  simp [ofGTree, ofGForest]

theorem fapp_nil_left (x : F) : fapp .nil x = x := by
  induction x with
  | nil => rfl
  | snoc i k ih => simp [fapp, ih]

theorem fapp_assoc (x y z : F) : fapp (fapp x y) z = fapp x (fapp y z) := by
  induction z with
  | nil => rfl
  | snoc i k ih => simp [fapp, ih]

theorem ofGForest_append (L₁ L₂ : List (GTree 1 Empty)) :
    ofGForest (L₁ ++ L₂) = append (ofGForest L₁) (ofGForest L₂) := by
  induction L₁ with
  | nil => simp [ofGForest, append, fapp_nil_left]
  | cons t ts ih => simp only [List.cons_append, ofGForest_cons, ih, append, fapp_assoc]

theorem ofGForest_forestToGForest (x : F) : ofGForest (forestToGForest x) = x := by
  induction x with
  | nil => rfl
  | snoc i k ih1 ih2 =>
    rw [forestToGForest, ofGForest_append, ih1, ofGForest_cons, ofGForest_nil, ofGTree_node, ih2]
    rfl

theorem Blocks.append_left {x y : F} (h : Blocks x y) (z : F) : Blocks x (append z y) := by
  simpa [append, fapp_nil_left] using Blocks.join (Blocks.nil z) h

theorem Blocks.append_right {x y : F} (h : Blocks x y) (z : F) : Blocks x (append y z) := by
  simpa [append, fapp] using Blocks.join h (Blocks.nil z)

theorem Blocks.of_mem_gForest {t : GTree 1 Empty} {L : List (GTree 1 Empty)}
    (ht : t ∈ L) {x : F} (h : Blocks x (ofGTree t)) : Blocks x (ofGForest L) := by
  induction L with
  | nil => cases ht
  | cons a as ih =>
    rw [ofGForest_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact h.append_right _
    · exact (ih hmem).append_left _

theorem gEmb_implies_blocks {t₁ t₂ : GTree 1 Empty} (h : GEmb Empty.elim t₁ t₂) :
    Blocks (ofGTree t₁) (ofGTree t₂) := by
  have aux : ∀ n (t₁ t₂ : GTree 1 Empty), t₂.size ≤ n →
      GEmb Empty.elim t₁ t₂ → Blocks (ofGTree t₁) (ofGTree t₂) := by
    intro n
    induction n with
    | zero => intro _ t₂ ht _; exact absurd t₂.size_pos (by omega)
    | succ n ih =>
      intro t₁ t₂ ht₂ hemb
      cases hemb with
      | @leaf q₁ _ _ => exact Empty.elim q₁
      | @diveLeaf q _ _ _ _ _ => exact Empty.elim q
      | @diveNode l₁ l₂ cs₁ cs₂ c _ hc hsub =>
        have hcsz := GTree.size_lt_node_of_mem (l := l₂) hc
        have hblk := ih _ c (by omega) hsub
        rw [ofGTree_node l₂ cs₂]
        exact Blocks.hide (Blocks.of_mem_gForest hc hblk)
      | @matchNode l cs₁ cs₂ hsub =>
        have hlist : ∀ (xs ys : List (GTree 1 Empty)),
            (∀ y ∈ ys, y.size ≤ n) →
            List.SublistForall₂ (GEmb Empty.elim) xs ys →
            Blocks (ofGForest xs) (ofGForest ys) := by
          intro xs ys hysz hsf
          induction hsf with
          | nil => exact Blocks.nil _
          | cons hab _ ihsf =>
            rw [ofGForest_cons, ofGForest_cons]
            exact Blocks.join (ih _ _ (hysz _ List.mem_cons_self) hab)
              (ihsf fun y hy => hysz y (List.mem_cons_of_mem _ hy))
          | cons_right _ ihsf =>
            rw [ofGForest_cons]
            exact (ihsf fun y hy => hysz y (List.mem_cons_of_mem _ hy)).append_left _
        have hcs := hlist cs₁ cs₂ (fun y hy => by
          have := GTree.size_lt_node_of_mem (l := l) hy; omega) hsub
        rw [ofGTree_node, ofGTree_node]
        have hkeep : Blocks (append (unit (ofGForest cs₁)) .nil) (unit (ofGForest cs₂)) :=
          Blocks.keep (by simpa [append, fapp] using hcs)
        simpa [append, fapp] using hkeep
  exact aux t₂.size t₁ t₂ le_rfl h

theorem gForest_emb_implies_blocks {L₁ L₂ : List (GTree 1 Empty)}
    (h : List.SublistForall₂ (GEmb Empty.elim) L₁ L₂) :
    Blocks (ofGForest L₁) (ofGForest L₂) := by
  induction h with
  | nil => exact Blocks.nil _
  | cons hab _ ih =>
    rw [ofGForest_cons, ofGForest_cons]
    exact Blocks.join (gEmb_implies_blocks hab) ih
  | cons_right _ ih =>
    rw [ofGForest_cons]
    exact ih.append_left _

/-- **Live-parent `Blocks` is a well-quasi-order on all ordinary forests `F`.** -/
theorem blocks_wqo : WellQuasiOrdered Blocks := by
  intro seq
  obtain ⟨i, j, hij, hsub⟩ := gForest_wqo 1 (fun n => forestToGForest (seq n))
  refine ⟨i, j, hij, ?_⟩
  have := gForest_emb_implies_blocks hsub
  rwa [ofGForest_forestToGForest, ofGForest_forestToGForest] at this

theorem sublistForall₂_trans {α : Type*} {P : α → α → Prop}
    (htr : ∀ a b c, P a b → P b c → P a c) {xs ys zs : List α}
    (h1 : List.SublistForall₂ P xs ys) (h2 : List.SublistForall₂ P ys zs) :
    List.SublistForall₂ P xs zs := by
  induction h2 generalizing xs with
  | nil => cases h1; exact .nil
  | cons hbc _ ih =>
    cases h1 with
    | nil => exact .nil
    | cons hab h1' => exact .cons (htr _ _ _ hab hbc) (ih h1')
    | cons_right h1' => exact .cons_right (ih h1')
  | cons_right _ ih => exact .cons_right (ih h1)

/-- **`RankCover` (`DoubleCover ∧ Blocks`) is a well-quasi-order on `Marked k` for every `k`.** -/
theorem rankCover_wqo (k : ℕ) : WellQuasiOrdered (RankCover (k := k)) := by
  intro seq
  have h1 : WellQuasiOrdered (List.SublistForall₂ (GEmb (k := k) (Q := Empty) Empty.elim)) :=
    gForest_wqo k
  have h2 : WellQuasiOrdered (List.SublistForall₂ (GEmb (k := 1) (Q := Empty) Empty.elim)) :=
    gForest_wqo 1
  have htr1 : ∀ a b c : List (GTree k Empty),
      List.SublistForall₂ (GEmb Empty.elim) a b →
      List.SublistForall₂ (GEmb Empty.elim) b c →
      List.SublistForall₂ (GEmb Empty.elim) a c :=
    fun _ _ _ h1 h2 => sublistForall₂_trans (fun _ _ _ => GEmb.trans (fun e => e.elim)) h1 h2
  let pairSeq : ℕ → List (GTree k Empty) × List (GTree 1 Empty) :=
    fun n => (qForestToGForest (buildForest (seq n).diagram.hist (seq n).diagram.M (seq n).diagram.lvl),
              forestToGForest (seq n).live)
  obtain ⟨i, j, hij, hcov, hblk⟩ := wqo_prod h1 h2 htr1 pairSeq
  refine ⟨i, j, hij, gForest_emb_implies_doubleCover (seq i).diagram (seq j).diagram hcov, ?_⟩
  have hb := gForest_emb_implies_blocks hblk
  rwa [ofGForest_forestToGForest, ofGForest_forestToGForest] at hb

/-! ### 2b. `RawPositive` is also WQO (hence `UnsyncCover` is WQO) -/

theorem size_append (x y : F) : size (append x y) = size x + size y := by
  induction y with
  | nil => simp [append, fapp, size]
  | snoc i k ih => simp [append, fapp, size, ih]; omega

theorem tags_append (x y : F) (p j : ℕ) :
    tags (append x y) p j = tags x p j ++ tags y p (j + size x) := by
  induction y generalizing p j with
  | nil => simp [append, fapp, tags]
  | snoc i k ih1 _ =>
    simp only [append, fapp, tags, ih1, size_append, List.append_assoc, Nat.add_assoc]

theorem tags_unit (c : F) (p j : ℕ) : tags (unit c) p j = p :: tags c j (j + 1) := by
  simp [tags, size]

theorem tags_getD_lt_or_ge (x : F) (p j : ℕ) (hpj : p < j) :
    ∀ i < size x, (tags x p j).getD i 0 = p ∨ j ≤ (tags x p j).getD i 0 := by
  induction x generalizing p j with
  | nil => intro i hi; simp [size] at hi
  | snoc a b iha ihb =>
    intro i hi
    simp only [size] at hi
    rw [tags]
    rcases lt_trichotomy i (size a) with hlt | rfl | hgt
    · rw [List.getD_append _ _ _ _ (by rw [tags_length]; exact hlt)]
      exact iha p j hpj i hlt
    · rw [List.getD_append_right _ _ _ _ (by rw [tags_length]), tags_length, Nat.sub_self]
      exact Or.inl rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [tags_length]; omega), tags_length]
      have hsub : i - size a = (i - size a - 1) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      rcases ihb (j + size a) (j + size a + 1) (by omega) (i - size a - 1) (by omega) with h | h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)

theorem parentEdge_append_left {x y : F} {p j a b : ℕ}
    (h : parentEdge (tags x p j) j a b) :
    parentEdge (tags (append x y) p j) j a b := by
  obtain ⟨hab, hbl, hget⟩ := h
  rw [tags_length] at hbl
  refine ⟨hab, by rw [tags_length, size_append]; omega, ?_⟩
  rw [tags_append, List.getD_append _ _ _ _ (by rw [tags_length]; exact hbl)]
  exact hget

theorem parentEdge_append_right {x y : F} {p j a b : ℕ}
    (h : parentEdge (tags y p (j + size x)) (j + size x) a b) :
    parentEdge (tags (append x y) p j) j (size x + a) (size x + b) := by
  obtain ⟨hab, hbl, hget⟩ := h
  rw [tags_length] at hbl
  refine ⟨by omega, by rw [tags_length, size_append]; omega, ?_⟩
  rw [tags_append, List.getD_append_right _ _ _ _ (by rw [tags_length]; omega),
    tags_length, Nat.add_sub_cancel_left, hget]
  omega

theorem liveAnc_append_left {x y : F} {p j a b : ℕ}
    (h : LiveAnc (tags x p j) j a b) :
    LiveAnc (tags (append x y) p j) j a b :=
  h.lift id (fun _ _ e => parentEdge_append_left e)

theorem liveAnc_append_right {x y : F} {p j a b : ℕ}
    (h : LiveAnc (tags y p (j + size x)) (j + size x) a b) :
    LiveAnc (tags (append x y) p j) j (size x + a) (size x + b) :=
  h.lift (fun t => size x + t) (fun _ _ e => parentEdge_append_right e)

theorem parentEdge_unit_succ {c : F} {p j a b : ℕ}
    (h : parentEdge (tags c j (j + 1)) (j + 1) a b) :
    parentEdge (tags (unit c) p j) j (a + 1) (b + 1) := by
  obtain ⟨hab, hbl, hget⟩ := h
  rw [tags_length] at hbl
  refine ⟨by omega, by rw [tags_unit, List.length_cons, tags_length]; omega, ?_⟩
  rw [tags_unit, List.getD_cons_succ, hget]
  omega

theorem liveAnc_unit_succ {c : F} {p j a b : ℕ}
    (h : LiveAnc (tags c j (j + 1)) (j + 1) a b) :
    LiveAnc (tags (unit c) p j) j (a + 1) (b + 1) :=
  h.lift (fun t => t + 1) (fun _ _ e => parentEdge_unit_succ e)

theorem liveAnc_unit_root (c : F) (p j : ℕ) :
    ∀ b < size c, LiveAnc (tags (unit c) p j) j 0 (b + 1) := by
  induction c generalizing p j with
  | nil => intro b hb; simp [size] at hb
  | snoc x k ihx ihk =>
    intro b hb
    simp only [size] at hb
    rcases lt_trichotomy b (size x) with hlt | rfl | hgt
    · -- `b` lies in `x`, and `tags (unit (.snoc x k)) p j = p :: tags x j (j+1) ++ ...`
      have hx := ihx p j b hlt
      -- lift `LiveAnc` from `tags (unit x) p j` into `tags (unit (.snoc x k)) p j`
      have hprefix : ∀ u v, parentEdge (tags (unit x) p j) j u v →
          parentEdge (tags (unit (.snoc x k)) p j) j u v := by
        rintro u v ⟨huv, hvl, hget⟩
        rw [tags_unit, List.length_cons, tags_length] at hvl
        refine ⟨huv, by rw [tags_unit, List.length_cons, tags_length, size]; omega, ?_⟩
        cases v with
        | zero => omega
        | succ v' =>
          rw [tags_unit, List.getD_cons_succ] at hget ⊢
          rw [tags, List.getD_append _ _ _ _ (by rw [tags_length]; omega)]
          exact hget
      exact hx.lift id hprefix
    · -- `b = size x`: the root of `k` has immediate parent `j = j + 0`!
      apply Relation.TransGen.single
      refine ⟨by omega, by rw [tags_unit, List.length_cons, tags_length, size]; omega, ?_⟩
      rw [tags_unit, List.getD_cons_succ, tags,
        List.getD_append_right _ _ _ _ (by rw [tags_length]), tags_length, Nat.sub_self]
      rfl
    · -- `b > size x`: `b - size x - 1 < size k`, so `size x + 1` is an ancestor of `b + 1`,
      -- and `0` is an immediate parent of `size x + 1`!
      have hroot : parentEdge (tags (unit (.snoc x k)) p j) j 0 (size x + 1) := by
        refine ⟨by omega, by rw [tags_unit, List.length_cons, tags_length, size]; omega, ?_⟩
        rw [tags_unit, List.getD_cons_succ, tags,
          List.getD_append_right _ _ _ _ (by rw [tags_length]), tags_length, Nat.sub_self]
        rfl
      have hk := ihk j (j + 1 + size x) (b - size x - 1) (by omega)
      have hlift : ∀ u v, parentEdge (tags (unit k) j (j + 1 + size x)) (j + 1 + size x) u v →
          parentEdge (tags (unit (.snoc x k)) p j) j (size x + 1 + u) (size x + 1 + v) := by
        rintro u v ⟨huv, hvl, hget⟩
        rw [tags_unit, List.length_cons, tags_length] at hvl
        refine ⟨by omega, by rw [tags_unit, List.length_cons, tags_length, size]; omega, ?_⟩
        have hstep : size x + 1 + v = (size x + v) + 1 := by omega
        rw [hstep, tags_unit, List.getD_cons_succ, tags,
          List.getD_append_right _ _ _ _ (by rw [tags_length]; omega), tags_length,
          Nat.add_sub_cancel_left]
        cases v with
        | zero => omega
        | succ v' =>
          rw [tags_unit, List.getD_cons_succ] at hget
          rw [List.getD_cons_succ, hget]
          omega
      have hchain := hk.lift (fun t => size x + 1 + t) hlift
      have heq : size x + 1 + (b - size x - 1 + 1) = b + 1 := by omega
      rw [heq] at hchain
      exact Relation.TransGen.head hroot hchain

/-- Tag-level positive live-parent embedding between two ordinary forests `x, y : F`. -/
def TagPos (x y : F) : Prop :=
  ∀ p₁ j₁ p₂ j₂ : ℕ, p₁ < j₁ → p₂ < j₂ →
    ∃ g : ℕ → ℕ,
      (∀ i < size x, g i < size y) ∧
      (∀ i j, i < j → j < size x → g i < g j) ∧
      (∀ i j, i < size x → j < size x →
        LiveAnc (tags x p₁ j₁) j₁ i j → LiveAnc (tags y p₂ j₂) j₂ (g i) (g j))

theorem tagPos_append_left {x y : F} (h : TagPos x y) (z : F) : TagPos x (append z y) := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc⟩ := h p₁ j₁ p₂ (j₂ + size z) h1 (by omega)
  refine ⟨fun i => size z + g i,
    fun i hi => by dsimp only; rw [size_append]; have := hlt i hi; omega,
    fun i j hij hj => by dsimp only; have := hsm i j hij hj; omega,
    fun i j hi hj ha => liveAnc_append_right (hanc i j hi hj ha)⟩

theorem tagPos_append_right {x y : F} (h : TagPos x y) (z : F) : TagPos x (append y z) := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc⟩ := h p₁ j₁ p₂ j₂ h1 h2
  refine ⟨g,
    fun i hi => by rw [size_append]; have := hlt i hi; omega,
    hsm,
    fun i j hi hj ha => liveAnc_append_left (hanc i j hi hj ha)⟩

theorem tagPos_of_mem_gForest {t : GTree 1 Empty} {L : List (GTree 1 Empty)}
    (ht : t ∈ L) {x : F} (h : TagPos x (ofGTree t)) : TagPos x (ofGForest L) := by
  induction L with
  | nil => cases ht
  | cons a as ih =>
    rw [ofGForest_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact tagPos_append_right h _
    · exact tagPos_append_left (ih hmem) _

theorem tagPos_hide {x c : F} (h : TagPos x c) : TagPos x (unit c) := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc⟩ := h p₁ j₁ j₂ (j₂ + 1) h1 (by omega)
  refine ⟨fun i => g i + 1,
    fun i hi => by dsimp only; simp [size]; exact hlt i hi,
    fun i j hij hj => by dsimp only; have := hsm i j hij hj; omega,
    fun i j hi hj ha => liveAnc_unit_succ (hanc i j hi hj ha)⟩

theorem liveAnc_append_split {x y : F} {p j a b : ℕ} (hpj : p < j)
    (h : LiveAnc (tags (append x y) p j) j a b) :
    (a < size x ∧ b < size x ∧ LiveAnc (tags x p j) j a b) ∨
    (size x ≤ a ∧ size x ≤ b ∧ LiveAnc (tags y p (j + size x)) (j + size x) (a - size x) (b - size x)) := by
  have hstep : ∀ u v, parentEdge (tags (append x y) p j) j u v →
      (u < size x ∧ v < size x ∧ parentEdge (tags x p j) j u v) ∨
      (size x ≤ u ∧ size x ≤ v ∧
        parentEdge (tags y p (j + size x)) (j + size x) (u - size x) (v - size x)) := by
    rintro u v ⟨huv, hvl, hget⟩
    rw [tags_length, size_append] at hvl
    by_cases hv : v < size x
    · left
      refine ⟨by omega, hv, huv, by rw [tags_length]; exact hv, ?_⟩
      rw [tags_append, List.getD_append _ _ _ _ (by rw [tags_length]; exact hv)] at hget
      exact hget
    · right
      have hv' : size x ≤ v := Nat.le_of_not_lt hv
      rw [tags_append, List.getD_append_right _ _ _ _ (by rw [tags_length]; exact hv'),
        tags_length] at hget
      have hge := tags_getD_lt_or_ge y p (j + size x) (by omega) (v - size x) (by omega)
      have hu' : size x ≤ u := by
        rcases hge with h1 | h2 <;> omega
      refine ⟨hu', hv', by omega, by rw [tags_length]; omega, ?_⟩
      omega
  induction h with
  | single e =>
    rcases hstep _ _ e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, Relation.TransGen.single h3⟩
    · exact Or.inr ⟨h1, h2, Relation.TransGen.single h3⟩
  | tail _ e ih =>
    rcases ih with ⟨ha, hm, h1⟩ | ⟨ha, hm, h1⟩
    · rcases hstep _ _ e with ⟨_, hb, h2⟩ | ⟨hm', _, _⟩
      · exact Or.inl ⟨ha, hb, Relation.TransGen.tail h1 h2⟩
      · omega
    · rcases hstep _ _ e with ⟨hm', _, _⟩ | ⟨_, hb, h2⟩
      · omega
      · exact Or.inr ⟨ha, hb, Relation.TransGen.tail h1 h2⟩

theorem tagPos_join {x₁ x₂ y₁ y₂ : F} (h1 : TagPos x₁ y₁) (h2 : TagPos x₂ y₂) :
    TagPos (append x₁ x₂) (append y₁ y₂) := by
  intro p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g₁, hlt₁, hsm₁, hanc₁⟩ := h1 p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g₂, hlt₂, hsm₂, hanc₂⟩ := h2 p₁ (j₁ + size x₁) p₂ (j₂ + size y₁) (by omega) (by omega)
  let g : ℕ → ℕ := fun i => if i < size x₁ then g₁ i else size y₁ + g₂ (i - size x₁)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    rw [size_append] at hi ⊢
    dsimp [g]
    split_ifs with hix
    · have := hlt₁ i hix; omega
    · have := hlt₂ (i - size x₁) (by omega); omega
  · intro i j hij hj
    rw [size_append] at hj
    dsimp [g]
    split_ifs with hi1 hj1 hj1
    · exact hsm₁ i j hij hj1
    · have := hlt₁ i hi1; omega
    · omega
    · have := hsm₂ (i - size x₁) (j - size x₁) (by omega) (by omega); omega
  · intro i j hi hj ha
    rw [size_append] at hi hj
    rcases liveAnc_append_split hp1 ha with ⟨hi1, hj1, h1'⟩ | ⟨hi2, hj2, h2'⟩
    · dsimp [g]; rw [if_pos hi1, if_pos hj1]
      exact liveAnc_append_left (hanc₁ i j hi1 hj1 h1')
    · dsimp [g]; rw [if_neg (by omega), if_neg (by omega)]
      exact liveAnc_append_right (hanc₂ (i - size x₁) (j - size x₁) (by omega) (by omega) h2')

theorem liveAnc_unit_tail {c : F} {p j a b : ℕ}
    (h : LiveAnc (tags (unit c) p j) j (a + 1) (b + 1)) :
    LiveAnc (tags c j (j + 1)) (j + 1) a b := by
  have haux : ∀ u v, LiveAnc (tags (unit c) p j) j u v → 0 < u →
      LiveAnc (tags c j (j + 1)) (j + 1) (u - 1) (v - 1) := by
    intro u v huv hu
    induction huv with
    | @single w e =>
      obtain ⟨huv, hvl, hget⟩ := e
      rw [tags_unit, List.length_cons, tags_length] at hvl
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0) with ⟨v', rfl⟩
      rw [tags_unit, List.getD_cons_succ] at hget
      apply Relation.TransGen.single
      refine ⟨by omega, by rw [tags_length]; omega, ?_⟩
      simp only [Nat.succ_sub_one]; omega
    | @tail m w h1 e ih =>
      obtain ⟨hmv, hvl, hget⟩ := e
      have hpos : 0 < m := by
        have hlt : ∀ x y, LiveAnc (tags (unit c) p j) j x y → x < y := by
          intro x y hxy
          induction hxy with
          | single e' => exact e'.1
          | tail _ e' ih' => exact ih'.trans e'.1
        exact lt_trans hu (hlt u m h1)
      rw [tags_unit, List.length_cons, tags_length] at hvl
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0) with ⟨v', rfl⟩
      rw [tags_unit, List.getD_cons_succ] at hget
      exact Relation.TransGen.tail ih ⟨by omega, by rw [tags_length]; omega, by simp only [Nat.succ_sub_one]; omega⟩
  simpa using haux (a + 1) (b + 1) h (by omega)

theorem tagPos_unit {c₁ c₂ : F} (h : TagPos c₁ c₂) : TagPos (unit c₁) (unit c₂) := by
  intro p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g, hlt, hsm, hanc⟩ := h j₁ (j₁ + 1) j₂ (j₂ + 1) (by omega) (by omega)
  let g' : ℕ → ℕ := fun i => if i = 0 then 0 else g (i - 1) + 1
  refine ⟨g', ?_, ?_, ?_⟩
  · intro i hi
    simp only [size, Nat.zero_add] at hi ⊢
    dsimp [g']
    split_ifs with h0
    · omega
    · have := hlt (i - 1) (by omega); omega
  · intro i j hij hj
    simp only [size, Nat.zero_add] at hj
    dsimp [g']
    split_ifs with hi0 hj0 hj0
    · omega
    · omega
    · omega
    · have := hsm (i - 1) (j - 1) (by omega) (by omega); omega
  · intro i j hi hj ha
    simp only [size, Nat.zero_add] at hi hj
    dsimp [g']
    cases i with
    | zero =>
      cases j with
      | zero =>
        exfalso
        have hlt' : ∀ x y, LiveAnc (tags (unit c₁) p₁ j₁) j₁ x y → x < y := by
          intro x y hxy; induction hxy with | single e => exact e.1 | tail _ e ih => exact ih.trans e.1
        exact Nat.lt_irrefl 0 (hlt' 0 0 ha)
      | succ j' =>
        simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        exact liveAnc_unit_root c₂ p₂ j₂ (g j') (hlt j' (by omega))
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hlt' : ∀ x y, LiveAnc (tags (unit c₁) p₁ j₁) j₁ x y → x < y := by
          intro x y hxy; induction hxy with | single e => exact e.1 | tail _ e ih => exact ih.trans e.1
        have := hlt' (i' + 1) 0 ha; omega
      | succ j' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        exact liveAnc_unit_succ (hanc i' j' (by omega) (by omega) (liveAnc_unit_tail ha))

theorem gEmb_implies_tagPos {t₁ t₂ : GTree 1 Empty} (h : GEmb Empty.elim t₁ t₂) :
    TagPos (ofGTree t₁) (ofGTree t₂) := by
  have aux : ∀ n (t₁ t₂ : GTree 1 Empty), t₂.size ≤ n →
      GEmb Empty.elim t₁ t₂ → TagPos (ofGTree t₁) (ofGTree t₂) := by
    intro n
    induction n with
    | zero => intro _ t₂ ht _; exact absurd t₂.size_pos (by omega)
    | succ n ih =>
      intro t₁ t₂ ht₂ hemb
      cases hemb with
      | @leaf q₁ _ _ => exact Empty.elim q₁
      | @diveLeaf q _ _ _ _ _ => exact Empty.elim q
      | @diveNode l₁ l₂ cs₁ cs₂ c _ hc hsub =>
        have hcsz := GTree.size_lt_node_of_mem (l := l₂) hc
        have htp := ih _ c (by omega) hsub
        rw [ofGTree_node l₂ cs₂]
        exact tagPos_hide (tagPos_of_mem_gForest hc htp)
      | @matchNode l cs₁ cs₂ hsub =>
        have hlist : ∀ (xs ys : List (GTree 1 Empty)),
            (∀ y ∈ ys, y.size ≤ n) →
            List.SublistForall₂ (GEmb Empty.elim) xs ys →
            TagPos (ofGForest xs) (ofGForest ys) := by
          intro xs ys hysz hsf
          induction hsf with
          | nil =>
            intro _ _ _ _ _ _
            exact ⟨id, fun i hi => by simp [ofGForest, size] at hi,
              fun _ j _ hj => by simp [ofGForest, size] at hj,
              fun i _ hi => by simp [ofGForest, size] at hi⟩
          | cons hab _ ihsf =>
            rw [ofGForest_cons, ofGForest_cons]
            exact tagPos_join (ih _ _ (hysz _ List.mem_cons_self) hab)
              (ihsf fun y hy => hysz y (List.mem_cons_of_mem _ hy))
          | cons_right _ ihsf =>
            rw [ofGForest_cons]
            exact tagPos_append_left (ihsf fun y hy => hysz y (List.mem_cons_of_mem _ hy)) _
        have hcs := hlist cs₁ cs₂ (fun y hy => by
          have := GTree.size_lt_node_of_mem (l := l) hy; omega) hsub
        rw [ofGTree_node, ofGTree_node]
        exact tagPos_unit hcs
  exact aux t₂.size t₁ t₂ le_rfl h

theorem gForest_emb_implies_tagPos {L₁ L₂ : List (GTree 1 Empty)}
    (h : List.SublistForall₂ (GEmb Empty.elim) L₁ L₂) :
    TagPos (ofGForest L₁) (ofGForest L₂) := by
  induction h with
  | nil =>
    intro _ _ _ _ _ _
    exact ⟨id, fun i hi => by simp [ofGForest, size] at hi,
      fun _ j _ hj => by simp [ofGForest, size] at hj,
      fun i _ hi => by simp [ofGForest, size] at hi⟩
  | cons hab _ ih =>
    rw [ofGForest_cons, ofGForest_cons]
    exact tagPos_join (gEmb_implies_tagPos hab) ih
  | cons_right _ ih =>
    rw [ofGForest_cons]
    exact tagPos_append_left ih _

theorem tagPos_implies_rawPositive {x y : F} (h : TagPos x y) :
    ∃ g, RawPositive (pat x) (pat y) g := by
  obtain ⟨g, h1, h2, h3⟩ := h 0 3 0 3 (by decide) (by decide)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    unfold TapeParents at hi ⊢
    rw [pat_tags_actual, tags_length] at hi ⊢
    exact h1 i hi
  · intro i j hij hj
    unfold TapeParents at hj
    rw [pat_tags_actual, tags_length] at hj
    exact h2 i j hij hj
  · intro i j hi hj ha
    unfold TapeParents at hi hj ha ⊢
    rw [pat_tags_actual, tags_length] at hi hj
    rw [pat_tags_actual] at ha ⊢
    exact h3 i j hi hj ha

/-- **Raw positive live-parent embeddings are WQO on all ordinary forests `F`.** -/
theorem rawPositive_wqo : WellQuasiOrdered (fun x y : F => ∃ g, RawPositive (pat x) (pat y) g) := by
  intro seq
  obtain ⟨i, j, hij, hsub⟩ := gForest_wqo 1 (fun n => forestToGForest (seq n))
  refine ⟨i, j, hij, tagPos_implies_rawPositive ?_⟩
  have := gForest_emb_implies_tagPos hsub
  rwa [ofGForest_forestToGForest, ofGForest_forestToGForest] at this

/-- **`UnsyncCover` (`DoubleCover ∧ ∃ g, RawPositive`) is a WQO on `Marked k` for every `k`.** -/
theorem unsyncCover_wqo (k : ℕ) : WellQuasiOrdered (UnsyncCover (k := k)) := by
  intro seq
  have h1 : WellQuasiOrdered (List.SublistForall₂ (GEmb (k := k) (Q := Empty) Empty.elim)) :=
    gForest_wqo k
  have h2 : WellQuasiOrdered (List.SublistForall₂ (GEmb (k := 1) (Q := Empty) Empty.elim)) :=
    gForest_wqo 1
  have htr1 : ∀ a b c : List (GTree k Empty),
      List.SublistForall₂ (GEmb Empty.elim) a b →
      List.SublistForall₂ (GEmb Empty.elim) b c →
      List.SublistForall₂ (GEmb Empty.elim) a c :=
    fun _ _ _ h1 h2 => sublistForall₂_trans (fun _ _ _ => GEmb.trans (fun e => e.elim)) h1 h2
  let pairSeq : ℕ → List (GTree k Empty) × List (GTree 1 Empty) :=
    fun n => (qForestToGForest (buildForest (seq n).diagram.hist (seq n).diagram.M (seq n).diagram.lvl),
              forestToGForest (seq n).live)
  obtain ⟨i, j, hij, hcov, hsub⟩ := wqo_prod h1 h2 htr1 pairSeq
  refine ⟨i, j, hij, gForest_emb_implies_doubleCover (seq i).diagram (seq j).diagram hcov, ?_⟩
  have htp := gForest_emb_implies_tagPos hsub
  rw [ofGForest_forestToGForest, ofGForest_forestToGForest] at htp
  rw [← (seq i).actual, ← (seq j).actual]
  exact tagPos_implies_rawPositive htp


/-! ### 3. Negative Obstruction: Explicit Infinite Antichain for `Synchronized` (all `k ≥ 1`) -/

/-- A unit-width copy step assigning parent `p` to the single fresh pin `p + 1`. -/
def unitStep (p : ℕ) (hp : 0 < p) : CopyStep :=
  ⟨p - 1, p, by omega⟩

theorem unitStep_parent (p : ℕ) (hp : 0 < p) (j : ℕ) :
    (unitStep p hp).parent j = if j = p + 1 then some p else none := by
  unfold CopyStep.parent unitStep
  dsimp only
  split_ifs with h1 h2 h2
  · congr 1; omega
  · omega
  · omega
  · rfl

/-- Interior disjoint unit-width pairs `(2*t + 6) → (2*t + 7)` for `t < n`. -/
def pairSteps : ℕ → CopyHistory
  | 0 => []
  | n + 1 => unitStep (2 * n + 6) (by omega) :: pairSteps n

theorem histParent_pairSteps (n j : ℕ) :
    histParent (pairSteps n) j =
      if ∃ t < n, j = 2 * t + 7 then some (j - 1) else none := by
  induction n with
  | zero => simp [pairSteps, histParent]
  | succ n ih =>
    simp only [pairSteps, histParent, unitStep_parent]
    by_cases hj : j = 2 * n + 7
    · subst hj
      have hex : ∃ t < n + 1, 2 * n + 7 = 2 * t + 7 := ⟨n, by omega, rfl⟩
      rw [if_pos rfl, if_pos hex]
      rfl
    · rw [if_neg (by omega), ih]
      by_cases hex : ∃ t < n, j = 2 * t + 7
      · have hex' : ∃ t < n + 1, j = 2 * t + 7 := by
          obtain ⟨t, ht, rfl⟩ := hex; exact ⟨t, by omega, rfl⟩
        rw [if_pos hex, if_pos hex']
      · have hex' : ¬ ∃ t < n + 1, j = 2 * t + 7 := by
          rintro ⟨t, ht, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hex ⟨t, hlt, rfl⟩
          · exact hj rfl
        rw [if_neg hex, if_neg hex']

/-- Unit-width copy history for the `n`-th antichain member (`M = 2*n + 8`):
- left depth-2 chain `3 → 4 → 5`,
- interior depth-1 pairs `(2*t + 6) → (2*t + 7)` for `t < n`,
- right depth-2 chain `(2*n + 6) → (2*n + 7) → (2*n + 8)`. -/
def antiHist (n : ℕ) : CopyHistory :=
  unitStep 3 (by decide) ::
  unitStep 4 (by decide) ::
  unitStep (2 * n + 6) (by omega) ::
  unitStep (2 * n + 7) (by omega) ::
  pairSteps n

theorem histParent_antiHist (n j : ℕ) :
    histParent (antiHist n) j =
      if j = 4 ∨ j = 5 ∨ j = 2 * n + 7 ∨ j = 2 * n + 8 ∨ (∃ t < n, j = 2 * t + 7)
      then some (j - 1) else none := by
  unfold antiHist
  simp only [histParent, unitStep_parent, histParent_pairSteps]
  by_cases h4 : j = 4
  · subst h4; simp
  · rw [if_neg (by omega)]
    by_cases h5 : j = 5
    · subst h5; simp
    · rw [if_neg (by omega)]
      by_cases h7 : j = 2 * n + 7
      · subst h7; simp
      · rw [if_neg (by omega)]
        by_cases h8 : j = 2 * n + 8
        · subst h8; simp
        · rw [if_neg (by omega)]
          by_cases hp : ∃ t < n, j = 2 * t + 7
          · rw [if_pos hp, if_pos (Or.inr (Or.inr (Or.inr (Or.inr hp))))]
          · rw [if_neg hp, if_neg (by rintro (h | h | h | h | h) <;> contradiction)]

theorem antiHist_parent_is_pred {n j p : ℕ} (h : histParent (antiHist n) j = some p) :
    p + 1 = j := by
  rw [histParent_antiHist] at h
  split_ifs at h with hc
  · injection h with hp
    rcases hc with rfl | rfl | rfl | rfl | ⟨t, _, rfl⟩ <;> omega

theorem antiHist_parent_iff (n j p : ℕ) :
    histParent (antiHist n) j = some p ↔
      j = p + 1 ∧ (p = 3 ∨ p = 4 ∨ p = 2 * n + 6 ∨ p = 2 * n + 7 ∨ ∃ t < n, p = 2 * t + 6) := by
  rw [histParent_antiHist]
  constructor
  · intro h
    split_ifs at h with hc
    · injection h with hp
      rcases hc with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, by omega⟩)))⟩
  · rintro ⟨rfl, hp⟩
    have hc : p + 1 = 4 ∨ p + 1 = 5 ∨ p + 1 = 2 * n + 7 ∨ p + 1 = 2 * n + 8 ∨
        ∃ t < n, p + 1 = 2 * t + 7 := by
      rcases hp with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))
    rw [if_pos hc]
    simp

/-- Exact characterization of `CopyAnc (antiHist n)`: the only non-trivial edges are
`(3,4), (4,5), (3,5)`, `(2t+6, 2t+7)` for `t < n`, and `(2n+6,2n+7), (2n+7,2n+8), (2n+6,2n+8)`. -/
theorem copyAnc_antiHist_strict {n x y : ℕ} (hxy : x < y) (h : CopyAnc (antiHist n) x y) :
    (x = 3 ∧ (y = 4 ∨ y = 5)) ∨
    (x = 4 ∧ y = 5) ∨
    (∃ t < n, x = 2 * t + 6 ∧ y = 2 * t + 7) ∨
    (x = 2 * n + 6 ∧ (y = 2 * n + 7 ∨ y = 2 * n + 8)) ∨
    (x = 2 * n + 7 ∧ y = 2 * n + 8) := by
  induction h with
  | refl => omega
  | @tail b c hab hbc ih =>
    have hbp := (antiHist_parent_iff n c b).mp hbc
    rcases Nat.eq_or_lt_of_le (copyAnc_isIncreasing (antiHist n) hab) with rfl | hxb
    · rcases hbp.2 with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl hbp.1⟩
      · exact Or.inr (Or.inl ⟨rfl, hbp.1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hbp.1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hbp.1⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, rfl, hbp.1⟩))
    · rcases ih hxb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ |
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega
      · rcases hbp.2 with h1 | h1 | h1 | h1 | ⟨s, _, h1⟩ <;> omega

/-- The ONLY strict 3-element chains `x < y < z` in `CopyAnc (antiHist n)` are
`(3, 4, 5)` and `(2*n + 6, 2*n + 7, 2*n + 8)`. -/
theorem copyAnc_antiHist_triple {n x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (h1 : CopyAnc (antiHist n) x y) (h2 : CopyAnc (antiHist n) y z) :
    (x = 3 ∧ y = 4 ∧ z = 5) ∨ (x = 2 * n + 6 ∧ y = 2 * n + 7 ∧ z = 2 * n + 8) := by
  have c1 := copyAnc_antiHist_strict hxy h1
  have c2 := copyAnc_antiHist_strict hyz h2
  rcases c1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · rcases c2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨s, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- For every unit-width history where `histParent h j = some p → p + 1 = j`,
`derivedPins h M lvl` is strictly increasing and therefore equals `List.range (M + 1)`. -/
theorem derivedPins_eq_range_of_pred {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k}
    (hpred : ∀ j p, histParent h j = some p → p + 1 = j) :
    derivedPins h M lvl = List.range (M + 1) := by
  -- Show `derivedPins h M lvl` is strictly sorted (`Pairwise (· < ·)`); since it is a
  -- permutation of `List.range (M + 1)`, it equals `List.range (M + 1)`.
  have htree_sorted : ∀ r, r ≤ M → (buildTree h M lvl r).pins.Pairwise (· < ·) ∧
      ∀ x ∈ (buildTree h M lvl r).pins, r ≤ x ∧ ∀ y, r ≤ y → y ≤ x → y ∈ (buildTree h M lvl r).pins := by
    intro r
    induction hr_wf : M - r using Nat.strong_induction_on generalizing r with
    | h d ih =>
      intro hrM
      have hch : childrenOf h M r = [] ∨ childrenOf h M r = [r + 1] := by
        have hsub : ∀ c ∈ childrenOf h M r, c = r + 1 := by
          intro c hc
          have := hpred c r (mem_childrenOf_iff.mp hc).2
          omega
        have hnd : (childrenOf h M r).Nodup := List.nodup_range.filter _
        cases hlist : childrenOf h M r with
        | nil => exact Or.inl rfl
        | cons a as =>
          have ha : a = r + 1 := hsub a (by rw [hlist]; simp)
          subst ha
          cases as with
          | nil => exact Or.inr rfl
          | cons b bs =>
            have hb : b = r + 1 := hsub b (by rw [hlist]; simp)
            subst hb
            rw [hlist, List.nodup_cons] at hnd
            exact absurd List.mem_cons_self hnd.1
      rw [buildTree_pins]
      rcases hch with hnil | hsing
      · rw [hnil]
        refine ⟨by simp, fun x hx => ?_⟩
        simp only [List.map_nil, List.flatten_nil, List.mem_singleton] at hx
        subst x
        exact ⟨le_rfl, fun y h1 h2 => by
          have hyr : y = r := le_antisymm h2 h1
          subst hyr; simp⟩
      · rw [hsing]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
        have hr1M : r + 1 ≤ M := (mem_childrenOf_iff.mp (by rw [hsing]; simp)).1
        obtain ⟨hsort, hcont⟩ := ih (M - (r + 1)) (by omega) (r + 1) rfl hr1M
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => by
          have := (hcont x hx).1; omega, hsort⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨le_rfl, fun y h1 h2 => by
            have : y = x := le_antisymm h2 h1
            subst this; exact List.mem_cons_self⟩
        · obtain ⟨h1, h2⟩ := hcont x hx'
          refine ⟨by omega, fun y hy1 hy2 => ?_⟩
          rcases Nat.eq_or_lt_of_le hy1 with rfl | hlt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 y (by omega) hy2)
  -- Distinct roots `r₁ < r₂` have every element of `buildTree r₁` strictly less than `r₂`
  -- (otherwise `r₂` would lie in `buildTree r₁`, making `r₂` a descendant of `r₁`).
  have hsorted : (derivedPins h M lvl).Pairwise (· < ·) := by
    unfold derivedPins qForestPins buildForest
    rw [List.map_map]
    have hrt_sorted : (rootsOf h M).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have haux : ∀ L : List ℕ, (∀ r ∈ L, r ∈ rootsOf h M) → L.Pairwise (· < ·) →
        (L.map fun r => (buildTree h M lvl r).pins).flatten.Pairwise (· < ·) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons r rs ihL =>
        intro hmem hpw
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.flatten_cons]
        rw [List.pairwise_append]
        have hrM : r ≤ M := (mem_rootsOf_iff.mp (hmem r List.mem_cons_self)).1
        refine ⟨(htree_sorted r hrM).1,
          ihL (fun s hs => hmem s (List.mem_cons_of_mem _ hs)) hpw.2, ?_⟩
        intro a ha b hb
        rw [List.mem_flatten] at hb
        obtain ⟨xs, hxs, hbxs⟩ := hb
        rw [List.mem_map] at hxs
        obtain ⟨s, hs, rfl⟩ := hxs
        have hsM : s ≤ M := (mem_rootsOf_iff.mp (hmem s (List.mem_cons_of_mem _ hs))).1
        have hrs : r < s := hpw.1 s hs
        have hsb : s ≤ b := ((htree_sorted s hsM).2 b hbxs).1
        by_contra hge
        have hsa : s ≤ a := by omega
        have hs_in : s ∈ (buildTree h M lvl r).pins := ((htree_sorted r hrM).2 a ha).2 s (by omega) hsa
        have hr_anc_s : CopyAnc h r s := ((mem_buildTree_pins_iff hrM).mp hs_in).2
        have heq := root_ancestor_unique
          (mem_rootsOf_iff.mp (hmem r List.mem_cons_self)).2
          (mem_rootsOf_iff.mp (hmem s (List.mem_cons_of_mem _ hs))).2
          hr_anc_s Relation.ReflTransGen.refl
        omega
    exact haux (rootsOf h M) (fun _ hr => hr) hrt_sorted
  have hperm : (derivedPins h M lvl).Perm (List.range (M + 1)) := by
    refine (List.perm_ext_iff_of_nodup (derivedPins_nodup h M lvl) List.nodup_range).mpr ?_
    intro j
    rw [mem_derivedPins_iff, List.mem_range, Nat.lt_succ_iff]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    hsorted List.pairwise_lt_range

theorem derivedPins_antiHist (n : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    derivedPins (antiHist n) (2 * n + 8) lvl = List.range (2 * n + 9) :=
  derivedPins_eq_range_of_pred (fun _ _ hp => antiHist_parent_is_pred hp)

/-- Single-node leaf forest. -/
def leafF : F := unit .nil
/-- Two-node parent-child pair forest (`root` with one leaf child). -/
def pairF : F := unit (unit .nil)

/-- `m` consecutive `pairF` blocks. -/
def repPair : ℕ → F
  | 0 => .nil
  | m + 1 => append (repPair m) pairF

/-- Ordinary forest for the `n`-th antichain member (`2*n + 6` nodes):
two leaves, then `n + 1` consecutive 2-node pairs `(2*t + 2) → (2*t + 3)` for `t ≤ n`,
then two leaves. -/
def antiForest (n : ℕ) : F :=
  append (append (append leafF leafF) (repPair (n + 1))) (append leafF leafF)

theorem size_leafF : size leafF = 1 := rfl
theorem size_pairF : size pairF = 2 := rfl

theorem size_repPair (m : ℕ) : size (repPair m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repPair, size_append, ih, size_pairF]; omega

theorem size_antiForest (n : ℕ) : size (antiForest n) = 2 * n + 6 := by
  simp only [antiForest, size_append, size_leafF, size_repPair]
  omega

theorem tags_repPair_getD (m p j i : ℕ) (hi : i < 2 * m) :
    (tags (repPair m) p j).getD i 0 = if i % 2 = 0 then p else j + (i - 1) := by
  induction m generalizing j i with
  | zero => omega
  | succ m ih =>
    rw [repPair, tags_append, size_repPair]
    by_cases hlt : i < 2 * m
    · rw [List.getD_append _ _ _ _ (by rw [tags_length, size_repPair]; exact hlt)]
      exact ih j i hlt
    · rw [List.getD_append_right _ _ _ _ (by rw [tags_length, size_repPair]; omega),
        tags_length, size_repPair]
      have hpair : tags pairF p (j + 2 * m) = [p, j + 2 * m] := rfl
      rw [hpair]
      have hcases : i - 2 * m = 0 ∨ i - 2 * m = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]; simp [show i % 2 = 0 by omega]
      · rw [h1]; simp [show i % 2 ≠ 0 by omega]; omega

theorem tags_antiForest_getD (n i : ℕ) (hi : i < 2 * n + 6) :
    (tags (antiForest n) 0 3).getD i 0 =
      if ∃ t ≤ n, i = 2 * t + 3 then 3 + (i - 1) else 0 := by
  unfold antiForest
  have h1 : tags (append leafF leafF) 0 3 = [0, 0] := rfl
  have h2 : tags (append leafF leafF) 0 (3 + (1 + 1 + 2 * (n + 1))) = [0, 0] := rfl
  simp only [tags_append, size_append, size_leafF, size_repPair, h1, h2]
  by_cases hi2 : i < 2
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, tags_length, size_repPair]; simp; omega)]
    rw [List.getD_append _ _ _ _ (by simp; omega)]
    have hno : ¬ ∃ t ≤ n, i = 2 * t + 3 := by rintro ⟨t, _, rfl⟩; omega
    rw [if_neg hno]
    interval_cases i <;> rfl
  · by_cases hi_mid : i < 2 + 2 * (n + 1)
    · rw [List.getD_append _ _ _ _ (by rw [List.length_append, tags_length, size_repPair]; simp; omega)]
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [tags_repPair_getD (n + 1) 0 (3 + 2) (i - 2) (by omega)]
      by_cases hodd : (i - 2) % 2 = 0
      · have hno : ¬ ∃ t ≤ n, i = 2 * t + 3 := by rintro ⟨t, _, rfl⟩; omega
        rw [if_pos hodd, if_neg hno]
      · have hex : ∃ t ≤ n, i = 2 * t + 3 := ⟨(i - 3) / 2, by omega, by omega⟩
        rw [if_neg hodd, if_pos hex]
        omega
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, tags_length, size_repPair]; simp; omega)]
      have hlen : ([0, 0] ++ tags (repPair (n + 1)) 0 (3 + (1 + 1))).length = 2 * n + 4 := by
        rw [List.length_append, tags_length, size_repPair]; simp; omega
      rw [hlen]
      have hno : ¬ ∃ t ≤ n, i = 2 * t + 3 := by rintro ⟨t, _, rfl⟩; omega
      rw [if_neg hno]
      have hcases : i - (2 * n + 4) = 0 ∨ i - (2 * n + 4) = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl

theorem parentEdge_antiForest_iff (n a b : ℕ) :
    parentEdge (TapeParents (pat (antiForest n))) 3 a b ↔
      ∃ t ≤ n, a = 2 * t + 2 ∧ b = 2 * t + 3 := by
  unfold parentEdge TapeParents
  rw [pat_tags_actual, tags_length, size_antiForest]
  constructor
  · rintro ⟨hab, hb, hget⟩
    rw [tags_antiForest_getD n b hb] at hget
    split_ifs at hget with hex
    · obtain ⟨t, ht, rfl⟩ := hex
      exact ⟨t, ht, by omega, rfl⟩
    · omega
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [tags_antiForest_getD n (2 * t + 3) (by omega), if_pos ⟨t, ht, rfl⟩]
    omega

/-- Exact characterization of `LiveAnc` on `pat (antiForest n)`:
only the `n + 1` disjoint pairs `(2*t + 2) → (2*t + 3)` for `t ≤ n`. -/
theorem liveAnc_antiForest_iff (n a b : ℕ) :
    LiveAnc (TapeParents (pat (antiForest n))) 3 a b ↔
      ∃ t ≤ n, a = 2 * t + 2 ∧ b = 2 * t + 3 := by
  constructor
  · intro h
    induction h with
    | single e => exact (parentEdge_antiForest_iff n _ _).mp e
    | tail _ e ih =>
      obtain ⟨t₁, _, _, hb1⟩ := ih
      obtain ⟨t₂, _, hb2, _⟩ := (parentEdge_antiForest_iff n _ _).mp e
      omega
  · intro h
    exact Relation.TransGen.single ((parentEdge_antiForest_iff n a b).mpr h)

/-- The `n`-th antichain member of `Full k` (for any `k ≥ 1`), with constant level `0 : Fin k`. -/
def antiFull (k : ℕ) (hk : 0 < k) (n : ℕ) : Full k where
  diagram := ⟨antiHist n, 2 * n + 8, fun _ => ⟨0, hk⟩⟩
  tape := pat (antiForest n)
  live := antiForest n
  actual := rfl
  row_bound := by
    intro i hi
    unfold TapeParents at hi
    rw [pat_tags_actual, tags_length, size_antiForest] at hi
    dsimp only
    omega

/-- **Exact antichain rigidity:** `Synchronized (antiFull k hk m) (antiFull k hk n)` forces `m = n`. -/
theorem antiFull_synchronized_eq {k : ℕ} (hk : 0 < k) {m n : ℕ}
    (h : Synchronized (antiFull k hk m) (antiFull k hk n)) : m = n := by
  obtain ⟨f, ⟨hf_sm, hf_r1, _, _⟩, g, ⟨hg_lt, hg_sm, hg_anc⟩, hsync⟩ := h
  -- First, `pinPerm` is the identity on both sides because `derivedPins = List.range (2*· + 9)`.
  have hpin : ∀ (r : ℕ) (i : Fin (2 * r + 8 + 1)),
      pinAt (antiFull k hk r).diagram i = i := by
    intro r i
    apply Fin.ext
    simp only [pinAt, antiFull, derivedPins_antiHist, List.getElem_range]
  have hperm_eq : ∀ (r : ℕ), pinPerm (antiFull k hk r).diagram = Equiv.refl _ := by
    intro r
    ext i
    exact congrArg Fin.val (hpin r i)
  have hraw : ∀ i : Fin (2 * m + 8 + 1), rawImage f i = f i := by
    intro i
    simp [rawImage, hperm_eq m, hperm_eq n]
  -- Extract `m ≤ n` from `StrictMono f`.
  have hmn : m ≤ n := by
    have hcard := Fintype.card_le_of_injective f hf_sm.injective
    change Fintype.card (Fin (2 * m + 8 + 1)) ≤ Fintype.card (Fin (2 * n + 8 + 1)) at hcard
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  -- Translate `DerivedR1` to `CopyAnc (antiHist ·)`.
  have hr1_copy : ∀ (r : ℕ) (a b : Fin (2 * r + 8 + 1)),
      DerivedR1 (antiFull k hk r).diagram.hist (antiFull k hk r).diagram.M
        (antiFull k hk r).diagram.lvl a.1 b.1 ↔ CopyAnc (antiHist r) a.1 b.1 := by
    intro r a b
    unfold DerivedR1
    simp only [antiFull, derivedPins_antiHist, List.length_range, List.getElem_range]
    constructor
    · rintro (heq | ⟨_, _, hanc⟩)
      · rw [heq]; exact Relation.ReflTransGen.refl
      · exact hanc
    · intro hanc
      exact Or.inr ⟨a.2, b.2, hanc⟩
  have hf_anc : ∀ a b : Fin (2 * m + 8 + 1),
      CopyAnc (antiHist m) a.1 b.1 → CopyAnc (antiHist n) (f a).1 (f b).1 := by
    intro a b hab
    exact (hr1_copy n (f a) (f b)).mp (hf_r1 a b ((hr1_copy m a b).mpr hab))
  -- Build the two 3-element CopyAnc chains in `antiHist m`.
  have h34 : CopyAnc (antiHist m) 3 4 :=
    Relation.ReflTransGen.single ((antiHist_parent_iff m 4 3).mpr ⟨rfl, Or.inl rfl⟩)
  have h45 : CopyAnc (antiHist m) 4 5 :=
    Relation.ReflTransGen.single ((antiHist_parent_iff m 5 4).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩)
  have h67 : CopyAnc (antiHist m) (2 * m + 6) (2 * m + 7) :=
    Relation.ReflTransGen.single
      ((antiHist_parent_iff m (2 * m + 7) (2 * m + 6)).mpr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  have h78 : CopyAnc (antiHist m) (2 * m + 7) (2 * m + 8) :=
    Relation.ReflTransGen.single
      ((antiHist_parent_iff m (2 * m + 8) (2 * m + 7)).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
  let i3 : Fin (2 * m + 8 + 1) := ⟨3, by omega⟩
  let i4 : Fin (2 * m + 8 + 1) := ⟨4, by omega⟩
  let i5 : Fin (2 * m + 8 + 1) := ⟨5, by omega⟩
  let i6 : Fin (2 * m + 8 + 1) := ⟨2 * m + 6, by omega⟩
  let i7 : Fin (2 * m + 8 + 1) := ⟨2 * m + 7, by omega⟩
  let i8 : Fin (2 * m + 8 + 1) := ⟨2 * m + 8, by omega⟩
  have ht_left := copyAnc_antiHist_triple
    (hf_sm (show i3 < i4 by simp [i3, i4]))
    (hf_sm (show i4 < i5 by simp [i4, i5]))
    (hf_anc i3 i4 h34) (hf_anc i4 i5 h45)
  have ht_right := copyAnc_antiHist_triple
    (hf_sm (show i6 < i7 by simp [i6, i7]))
    (hf_sm (show i7 < i8 by simp [i7, i8]))
    (hf_anc i6 i7 h67) (hf_anc i7 i8 h78)
  have h56 : (f i5).1 < (f i6).1 := hf_sm (show i5 < i6 by simp [i5, i6])
  have hf5 : (f i5).1 = 5 := by
    rcases ht_left with ⟨_, _, h5⟩ | ⟨_, _, h5⟩
    · exact h5
    · rcases ht_right with ⟨h6, _, _⟩ | ⟨h6, _, _⟩ <;> omega
  have hf6_top : (f i6).1 = 2 * n + 6 := by
    rcases ht_right with ⟨h6, _, _⟩ | ⟨h6, _, _⟩
    · rcases ht_left with ⟨_, _, h5⟩ | ⟨_, _, h5⟩ <;> omega
    · exact h6
  -- Synchronization identity: `(f ⟨i + 3, _⟩).1 = g i + 3` for `i < 2*m + 6`.
  have hsync' : ∀ (i : ℕ) (hi : i < 2 * m + 6),
      (f (⟨i + 3, by omega⟩ : Fin (2 * m + 8 + 1))).1 = g i + 3 := by
    intro i hi
    have hi' : i < (TapeParents (antiFull k hk m).tape).length := by
      unfold TapeParents antiFull
      rw [pat_tags_actual, tags_length, size_antiForest]
      exact hi
    have hs := hsync i hi'
    have hraw_i := hraw ⟨i + 3, by omega⟩
    have heq_idx : (⟨i + 3, (antiFull k hk m).row_bound i hi'⟩ : Fin ((antiFull k hk m).diagram.M + 1)) =
        (⟨i + 3, by omega⟩ : Fin (2 * m + 8 + 1)) := rfl
    rw [heq_idx, hraw_i] at hs
    exact hs
  -- Key step: `LiveAnc` forces `g (2*t + 2) = 2*t + 2 → g (2*t + 3) = 2*t + 3`.
  have hstep_live : ∀ t ≤ m, g (2 * t + 2) = 2 * t + 2 → g (2 * t + 3) = 2 * t + 3 := by
    intro t ht hgt
    have ha : LiveAnc (TapeParents (antiFull k hk m).tape) 3 (2 * t + 2) (2 * t + 3) :=
      (liveAnc_antiForest_iff m _ _).mpr ⟨t, ht, rfl, rfl⟩
    have hb : LiveAnc (TapeParents (antiFull k hk n).tape) 3 (g (2 * t + 2)) (g (2 * t + 3)) :=
      hg_anc (2 * t + 2) (2 * t + 3)
        (by unfold TapeParents antiFull; rw [pat_tags_actual, tags_length, size_antiForest]; omega)
        (by unfold TapeParents antiFull; rw [pat_tags_actual, tags_length, size_antiForest]; omega)
        ha
    rw [hgt] at hb
    obtain ⟨s, _, hs1, hs2⟩ := (liveAnc_antiForest_iff n _ _).mp hb
    omega
  -- Inductive propagation: for all `t ≤ m`, `(f ⟨2*t + 5, _⟩).1 = 2*t + 5`.
  have hprop : ∀ (t : ℕ) (ht : t ≤ m),
      (f (⟨2 * t + 5, by omega⟩ : Fin (2 * m + 8 + 1))).1 = 2 * t + 5 := by
    intro t
    induction t with
    | zero => intro _; simpa [i5] using hf5
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hgt2 : g (2 * t + 2) = 2 * t + 2 := by
        have hs := hsync' (2 * t + 2) (by omega)
        have heq : (⟨2 * t + 2 + 3, by omega⟩ : Fin (2 * m + 8 + 1)) = ⟨2 * t + 5, by omega⟩ :=
          Fin.ext rfl
        rw [heq, hprev] at hs
        omega
      have hgt3 := hstep_live t (by omega) hgt2
      have hf6 : (f (⟨2 * t + 6, by omega⟩ : Fin (2 * m + 8 + 1))).1 = 2 * t + 6 := by
        have hs := hsync' (2 * t + 3) (by omega)
        have heq : (⟨2 * t + 3 + 3, by omega⟩ : Fin (2 * m + 8 + 1)) = ⟨2 * t + 6, by omega⟩ :=
          Fin.ext rfl
        rw [heq] at hs
        omega
      -- Now use `CopyAnc (antiHist m) (2*t + 6) (2*t + 7)`.
      have hcopy : CopyAnc (antiHist m) (2 * t + 6) (2 * t + 7) :=
        Relation.ReflTransGen.single
          ((antiHist_parent_iff m (2 * t + 7) (2 * t + 6)).mpr
            ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, by omega, rfl⟩)))⟩)
      have hcopy' := hf_anc ⟨2 * t + 6, by omega⟩ ⟨2 * t + 7, by omega⟩ hcopy
      have hlt' : (f (⟨2 * t + 6, by omega⟩ : Fin (2 * m + 8 + 1))).1 <
          (f (⟨2 * t + 7, by omega⟩ : Fin (2 * m + 8 + 1))).1 :=
        hf_sm (show (⟨2 * t + 6, by omega⟩ : Fin (2 * m + 8 + 1)) < ⟨2 * t + 7, by omega⟩ from
          by simp [Fin.lt_def])
      rw [hf6] at hcopy' hlt'
      have hstrict := copyAnc_antiHist_strict hlt' hcopy'
      have hval : (f (⟨2 * t + 7, by omega⟩ : Fin (2 * m + 8 + 1))).1 = 2 * t + 7 := by
        rcases hstrict with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨s, _, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have heq : (⟨2 * (t + 1) + 5, by omega⟩ : Fin (2 * m + 8 + 1)) = ⟨2 * t + 7, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, hval]
      omega
  -- Apply `hprop m le_rfl` and one last `LiveAnc` step to get `(f i6).1 = 2*m + 6`.
  have hlast := hprop m le_rfl
  have hgm2 : g (2 * m + 2) = 2 * m + 2 := by
    have hs := hsync' (2 * m + 2) (by omega)
    have heq : (⟨2 * m + 2 + 3, by omega⟩ : Fin (2 * m + 8 + 1)) = ⟨2 * m + 5, by omega⟩ :=
      Fin.ext rfl
    rw [heq, hlast] at hs
    omega
  have hgm3 := hstep_live m le_rfl hgm2
  have hf6_bot : (f i6).1 = 2 * m + 6 := by
    have hs := hsync' (2 * m + 3) (by omega)
    have heq : (⟨2 * m + 3 + 3, by omega⟩ : Fin (2 * m + 8 + 1)) = i6 :=
      Fin.ext (by simp [i6])
    rw [heq] at hs
    omega
  omega

/-- **MAIN NEGATIVE THEOREM (`DOUBLETREE`):**
Single-map `Synchronized` is **not** a well-quasi-order on `Full k` for any `k ≥ 1`. -/
theorem synchronized_not_wqo {k : ℕ} (hk : 0 < k) :
    ¬ WellQuasiOrdered (Synchronized (k := k)) := by
  intro hwqo
  obtain ⟨i, j, hij, hsync⟩ := hwqo (antiFull k hk)
  exact absurd (antiFull_synchronized_eq hk hsync) (Nat.ne_of_lt hij)

/-! ### 4. Exact Ordinal Ranks of `antiForest n` & `< ε₀` `R1Calculator` Checks -/

theorem repPair_o (m : ℕ) : (repPair m).o = ω * (m : Ordinal.{0}) := by
  induction m with
  | zero => simp [repPair, F.o]
  | succ m ih =>
    rw [repPair, o_fapp, ih]
    have hp : pairF.o = ω := by simp [pairF, unit, F.o]
    rw [hp, Nat.cast_succ, mul_add_one]

theorem antiForest_o (n : ℕ) : (antiForest n).o = ω * ((n + 1 : ℕ) : Ordinal.{0}) + 2 := by
  unfold antiForest
  simp only [append, o_fapp, repPair_o]
  have hl : leafF.o = 1 := by simp [leafF, unit, F.o]
  rw [hl]
  have h12 : (1 : Ordinal.{0}) + 1 = 2 := by norm_num
  rw [h12]
  have habsorb : (2 : Ordinal.{0}) + ω * ((n + 1 : ℕ) : Ordinal.{0}) =
      ω * ((n + 1 : ℕ) : Ordinal.{0}) := by
    have h2w : (2 : Ordinal.{0}) + ω = ω := by
      simpa using Ordinal.natCast_add_omega0 2
    have hdecomp : ω * ((n + 1 : ℕ) : Ordinal.{0}) = ω + ω * (n : Ordinal.{0}) := by
      rw [show ((n + 1 : ℕ) : Ordinal.{0}) = 1 + (n : Ordinal.{0}) by
        rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]]
      rw [mul_add, mul_one]
    rw [hdecomp, ← add_assoc, h2w]
  rw [habsorb]

theorem antiForest_rank (n : ℕ) :
    HasRankRaw (pat (antiForest n)) (ω * ((n + 1 : ℕ) : Ordinal.{0}) + 2) := by
  have h := repr_ofF (antiForest n) ▸ forest_rank_is_notation (antiForest n)
  rwa [antiForest_o n] at h

open R1Calculator in
private def noteOne : ONote := .oadd .zero 1 .zero
open R1Calculator in
private def noteTwo : ONote := .oadd .zero 2 .zero
open R1Calculator in
private def noteW1P2 : ONote := .oadd noteOne 1 noteTwo
open R1Calculator in
private def noteW2P2 : ONote := .oadd noteOne 2 noteTwo
open R1Calculator in
private def noteW3P2 : ONote := .oadd noteOne 3 noteTwo

/-- Concrete `< ε₀` `R1Calculator` checks (`by decide`) on the first three antichain ranks
`ω + 2`, `ω · 2 + 2`, `ω · 3 + 2`. -/
theorem r1calc_antichain_checks :
    R1Calculator.endpoint noteW1P2 = noteW1P2 ∧
    R1Calculator.endpoint noteW2P2 = noteW2P2 ∧
    R1Calculator.endpoint noteW3P2 = noteW3P2 ∧
    R1Calculator.intervalCheck ⟨noteW1P2, by decide⟩ ⟨noteW2P2, by decide⟩ = false ∧
    R1Calculator.intervalCheck ⟨noteW2P2, by decide⟩ ⟨noteW3P2, by decide⟩ = false ∧
    R1Calculator.intervalCheck ⟨noteW1P2, by decide⟩ ⟨noteW1P2, by decide⟩ = true := by
  decide

/-! ### Axiom Audits -/

#print axioms wqo_prod
#print axioms Blocks.rank
#print axioms RankCover.sound
#print axioms blocks_wqo
#print axioms rankCover_wqo
#print axioms rawPositive_wqo
#print axioms unsyncCover_wqo
#print axioms derivedPins_antiHist
#print axioms liveAnc_antiForest_iff
#print axioms antiFull_synchronized_eq
#print axioms synchronized_not_wqo
#print axioms antiForest_o
#print axioms antiForest_rank
#print axioms r1calc_antichain_checks

end LogicUnity.CrossRepo.DoubleTreeLiveParentWqo
