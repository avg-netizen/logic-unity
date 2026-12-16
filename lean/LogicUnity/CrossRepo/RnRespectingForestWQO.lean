import Mathlib.Order.WellFoundedSet
import LogicUnity.CrossRepo.RnKruskalCover
import LogicUnity.CrossRepo.RnKappaIndexValue
import R1Calculator

/-!
# Carlson–Wilken Covering-WQO for Order-1 Patterns (`RF₁`) and Bounded-`≤₂`-Depth Order-2 Patterns (`RF₂(k)`)

Components 3 & 5 of the I-1 programme.

## Main results

1. **Finite-label gap-condition Kruskal's Theorem (`gTree_wqo`, `gForest_wqo`).**
   For every `k : ℕ`, ordered trees `GTree k Q` whose internal nodes carry labels in `Fin k`
   and leaves carry labels in a WQO preorder `(Q, R)` are well-quasi-ordered under the
   gap-condition homeomorphic embedding `GEmb R`. Proved by elementary induction on `k`
   using Nash-Williams minimal bad sequences and Mathlib's Higman lemma
   (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`), requiring no BQO.

2. **Exact `RF₂` / `depth2` gap characterization of valid order-2 patterns (`rel2_iff_depth2_gap`).**
   For every valid order-2 pattern `pattern 2 c`, `rel c 1` is an interval-closed ordered forest,
   `rel c 2 ⊆ rel c 1` is a forest respecting `rel c 1`, and for `i < j < size c`:
   `rel c 2 i j ↔ rel c 1 i j ∧ ∀ m, i < m → rel c 1 i m → rel c 1 m j → depth2 c i < depth2 c m`.

3. **Faithful `GTree` forest encoding (`forest_gEmb_implies_codeCovers`).**
   Every valid order-2 pattern with `∀ i < size c, depth2 c i < k` encodes as a
   `List (GTree k Empty)` such that `List.SublistForall₂ (GEmb Empty.elim)` implies
   `CodeCovers c d` (Carlson's order-2 covering). Similarly, every `pattern 1 c` encodes
   as `List (GTree 1 Empty)` with `List.SublistForall₂ (GEmb Empty.elim) → CodeCovers1 c d`.

4. **Covering-WQO and value/κ-index monotonicity:**
   * `pattern1_wqo` & `pattern1_wqo_value`: ALL valid order-1 patterns (`pattern 1 c`) are
     well-quasi-ordered under `CodeCovers1`, with monotonicity of `valueIs rows 1`.
   * `pattern2_boundedDepth_wqo`, `pattern2_boundedDepth_wqo_value`,
     `pattern2_boundedDepth_wqo_valueIndex`: for every `k : ℕ`, ALL valid order-2 patterns
     (`pattern 2 c`) with `<₂`-chain depth `< k` are well-quasi-ordered under `CodeCovers`,
     with monotonicity of `canonicalValue 2` and `valueIndex` (Carlson's κ-index).

5. **Concrete `< ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck`
   (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnRespectingForestWQO

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnKappaIndex
open Proofs.N61

/-! ### 1. Finite-label gap-condition Kruskal's Theorem -/

/-- Ordered trees with internal node labels in `Fin k` and leaf labels in `Q`. -/
inductive GTree (k : ℕ) (Q : Type u) : Type u
  | leaf (q : Q)
  | node (l : Fin k) (cs : List (GTree k Q))

mutual
/-- Total number of leaves and internal nodes in a `GTree`. -/
def GTree.size {k : ℕ} {Q : Type u} : GTree k Q → ℕ
  | .leaf _ => 1
  | .node _ cs => 1 + GTree.sizeList cs

/-- Sum of sizes of a list of `GTree`s. -/
def GTree.sizeList {k : ℕ} {Q : Type u} : List (GTree k Q) → ℕ
  | [] => 0
  | t :: ts => t.size + GTree.sizeList ts
end

theorem GTree.size_pos {k : ℕ} {Q : Type u} (t : GTree k Q) : 0 < t.size := by
  cases t <;> simp [GTree.size]

theorem GTree.size_lt_sizeList_of_mem {k : ℕ} {Q : Type u} {c : GTree k Q}
    {cs : List (GTree k Q)} (hc : c ∈ cs) : c.size ≤ GTree.sizeList cs := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    simp only [GTree.sizeList]
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem GTree.size_lt_node_of_mem {k : ℕ} {Q : Type u} {l : Fin k} {c : GTree k Q}
    {cs : List (GTree k Q)} (hc : c ∈ cs) : c.size < (GTree.node l cs).size := by
  have := GTree.size_lt_sizeList_of_mem hc
  simp only [GTree.size]; omega

/-- Homeomorphic tree embedding with Friedman's finite-label gap condition:
a node with label `l₁` may dive under a node with label `l₂` only when `l₁ ≤ l₂`,
and matches only nodes of equal label `l₁ = l₂` with children embedded via
`List.SublistForall₂`. Leaves may dive under any internal node. -/
inductive GEmb {k : ℕ} {Q : Type u} (R : Q → Q → Prop) : GTree k Q → GTree k Q → Prop
  | leaf {q₁ q₂ : Q} : R q₁ q₂ → GEmb R (.leaf q₁) (.leaf q₂)
  | diveLeaf {q : Q} {l : Fin k} {cs : List (GTree k Q)} {c : GTree k Q} :
      c ∈ cs → GEmb R (.leaf q) c → GEmb R (.leaf q) (.node l cs)
  | diveNode {l₁ l₂ : Fin k} {cs₁ cs₂ : List (GTree k Q)} {c : GTree k Q} :
      l₁ ≤ l₂ → c ∈ cs₂ → GEmb R (.node l₁ cs₁) c → GEmb R (.node l₁ cs₁) (.node l₂ cs₂)
  | matchNode {l : Fin k} {cs₁ cs₂ : List (GTree k Q)} :
      List.SublistForall₂ (GEmb R) cs₁ cs₂ → GEmb R (.node l cs₁) (.node l cs₂)

theorem GEmb.refl {k : ℕ} {Q : Type u} {R : Q → Q → Prop} (hrefl : ∀ q, R q q) :
    ∀ t : GTree k Q, GEmb R t t := by
  intro t
  have aux : ∀ n (t : GTree k Q), t.size ≤ n → GEmb R t t := by
    intro n
    induction n with
    | zero => intro t ht; exact absurd t.size_pos (by omega)
    | succ n ih =>
      intro t ht
      cases t with
      | leaf q => exact .leaf (hrefl q)
      | node l cs =>
        refine .matchNode ?_
        have hmem : ∀ c ∈ cs, GEmb R c c := fun c hc =>
          ih c (by have := GTree.size_lt_node_of_mem (l := l) hc; omega)
        clear ht ih
        induction cs with
        | nil => exact .nil
        | cons a as iha =>
          exact .cons (hmem a (by simp)) (iha fun c hc => hmem c (by simp [hc]))
  exact aux t.size t le_rfl

private theorem sublistForall₂_exists_mem {α : Type u} {P : α → α → Prop}
    {xs ys : List α} (h : List.SublistForall₂ P xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, P x y := by
  induction h with
  | nil => cases hx
  | cons hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
  | cons_right _ ih =>
    obtain ⟨y, hy, hxy⟩ := ih hx
    exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem sublistForall₂_trans_with {α : Type u} {P : α → α → Prop}
    {xs ys zs : List α}
    (htr : ∀ a ∈ xs, ∀ b ∈ ys, ∀ c ∈ zs, P a b → P b c → P a c)
    (h1 : List.SublistForall₂ P xs ys) (h2 : List.SublistForall₂ P ys zs) :
    List.SublistForall₂ P xs zs := by
  induction h2 generalizing xs with
  | nil => cases h1; exact .nil
  | cons hbc _ ih =>
    cases h1 with
    | nil => exact .nil
    | cons hab h1' =>
      exact .cons (htr _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self hab hbc)
        (ih (fun a ha b hb c hc => htr a (List.mem_cons_of_mem _ ha)
          b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)) h1')
    | cons_right h1' =>
      exact .cons_right (ih (fun a ha b hb c hc => htr a ha
        b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)) h1')
  | cons_right _ ih =>
    exact .cons_right (ih (fun a ha b hb c hc => htr a ha b hb
      c (List.mem_cons_of_mem _ hc)) h1)

theorem GEmb.trans {k : ℕ} {Q : Type u} {R : Q → Q → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {t₁ t₂ t₃ : GTree k Q} (h₁ : GEmb R t₁ t₂) (h₂ : GEmb R t₂ t₃) : GEmb R t₁ t₃ := by
  have aux : ∀ n (t₁ t₂ t₃ : GTree k Q), t₃.size ≤ n →
      GEmb R t₁ t₂ → GEmb R t₂ t₃ → GEmb R t₁ t₃ := by
    intro n
    induction n with
    | zero => intro _ _ t₃ ht₃ _ _; exact absurd t₃.size_pos (by omega)
    | succ n ih =>
      intro t₁ t₂ t₃ ht₃ h1 h2
      cases h2 with
      | leaf hR23 =>
        cases h1 with
        | leaf hR12 => exact .leaf (htrans _ _ _ hR12 hR23)
      | diveLeaf hc h2' =>
        rename_i q_ l_ cs_ c_
        have hcs : c_.size < (GTree.node l_ cs_).size := GTree.size_lt_node_of_mem hc
        cases h1 with
        | leaf hR12 =>
          exact .diveLeaf hc (ih _ _ _ (by omega) (.leaf hR12) h2')
      | diveNode hle23 hc h2' =>
        rename_i l1_ l2_ cs1_ cs2_ c_
        have hcs : c_.size < (GTree.node l2_ cs2_).size := GTree.size_lt_node_of_mem hc
        cases h1 with
        | diveLeaf hc1 h1' =>
          exact .diveLeaf hc (ih _ _ _ (by omega) (.diveLeaf hc1 h1') h2')
        | diveNode hle12 hc1 h1' =>
          exact .diveNode (hle12.trans hle23) hc
            (ih _ _ _ (by omega) (.diveNode hle12 hc1 h1') h2')
        | matchNode hsub12 =>
          exact .diveNode hle23 hc (ih _ _ _ (by omega) (.matchNode hsub12) h2')
      | matchNode hsub23 =>
        rename_i l_ cs1_ cs2_
        cases h1 with
        | diveLeaf hc1 h1' =>
          obtain ⟨c', hc', hcc'⟩ := sublistForall₂_exists_mem hsub23 hc1
          have hcs : c'.size < (GTree.node l_ cs2_).size := GTree.size_lt_node_of_mem hc'
          exact .diveLeaf hc' (ih _ _ _ (by omega) h1' hcc')
        | diveNode hle12 hc1 h1' =>
          obtain ⟨c', hc', hcc'⟩ := sublistForall₂_exists_mem hsub23 hc1
          have hcs : c'.size < (GTree.node l_ cs2_).size := GTree.size_lt_node_of_mem hc'
          exact .diveNode hle12 hc' (ih _ _ _ (by omega) h1' hcc')
        | matchNode hsub12 =>
          refine .matchNode (sublistForall₂_trans_with ?_ hsub12 hsub23)
          intro a _ b _ c hc hab hbc
          have hcs : c.size < (GTree.node l_ cs2_).size := GTree.size_lt_node_of_mem hc
          exact ih a b c (by omega) hab hbc
  exact aux t₃.size t₁ t₂ t₃ le_rfl h₁ h₂

/-- Helper: if a predicate on `ℕ` splits into 3 cases, one case occurs infinitely often. -/
private theorem exists_strictMono_of_three_cases (P₀ P₁ P₂ : ℕ → Prop)
    (hcov : ∀ n, P₀ n ∨ P₁ n ∨ P₂ n) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P₀ (φ m)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P₁ (φ m)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P₂ (φ m)) := by
  have extract : ∀ (P : ℕ → Prop), (∀ N, ∃ n ≥ N, P n) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m) := by
    intro P hinf
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
      (fun _ prev => Classical.choose (hinf (prev + 1)))
    refine ⟨φ, strictMono_nat_of_lt_succ (fun m => ?_), fun m => ?_⟩
    · change φ m < Classical.choose (hinf (φ m + 1))
      have := (Classical.choose_spec (hinf (φ m + 1))).1; omega
    · cases m with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ m => exact (Classical.choose_spec (hinf (φ m + 1))).2
  by_cases h0 : ∀ N, ∃ n ≥ N, P₀ n
  · exact Or.inl (extract P₀ h0)
  · push Not at h0; obtain ⟨N₀, hN₀⟩ := h0
    by_cases h1 : ∀ N, ∃ n ≥ N, P₁ n
    · exact Or.inr (Or.inl (extract P₁ h1))
    · push Not at h1; obtain ⟨N₁, hN₁⟩ := h1
      refine Or.inr (Or.inr (extract P₂ fun N => ⟨max N (max N₀ N₁), le_max_left _ _, ?_⟩))
      have hge0 : N₀ ≤ max N (max N₀ N₁) := (le_max_left _ _).trans (le_max_right _ _)
      have hge1 : N₁ ≤ max N (max N₀ N₁) := (le_max_right _ _).trans (le_max_right _ _)
      rcases hcov (max N (max N₀ N₁)) with h | h | h
      · exact absurd h (hN₀ _ hge0)
      · exact absurd h (hN₁ _ hge1)
      · exact h

section GTreeWQO

variable {Q : Type u} {R : Q → Q → Prop}

/-- A bad sequence for `GEmb R` on `GTree k Q`. -/
private def IsBad {k : ℕ} (R : Q → Q → Prop) (f : ℕ → GTree k Q) : Prop :=
  ∀ i j, i < j → ¬ GEmb R (f i) (f j)

/-- A prefix `p : Fin n → GTree k Q` extends to a bad sequence. -/
private def ExtendsBad {k : ℕ} (R : Q → Q → Prop) {n : ℕ} (p : Fin n → GTree k Q) : Prop :=
  ∃ g : ℕ → GTree k Q, IsBad R g ∧ ∀ i : Fin n, g i.1 = p i

/-- Extend a prefix `p : Fin n → GTree k Q` by one element `t`. -/
private def snocPrefix {k : ℕ} {n : ℕ} (p : Fin n → GTree k Q) (t : GTree k Q) :
    Fin (n + 1) → GTree k Q :=
  fun i => if h : i.1 < n then p ⟨i.1, h⟩ else t

/-- Nash-Williams minimal bad prefix of length `n` built by structural recursion on `n`. -/
private noncomputable def minBadPrefix {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) :
    (n : ℕ) → { p : Fin n → GTree k Q // ExtendsBad R p }
  | 0 => ⟨Fin.elim0, by obtain ⟨g, hg⟩ := hbad; exact ⟨g, hg, fun i => Fin.elim0 i⟩⟩
  | n + 1 => by
    classical
    let prev := minBadPrefix R hbad n
    have hex : ∃ m : ℕ, ∃ t : GTree k Q, t.size = m ∧ ExtendsBad R (snocPrefix prev.1 t) := by
      obtain ⟨g, hg, hgp⟩ := prev.2
      refine ⟨(g n).size, g n, rfl, g, hg, fun i => ?_⟩
      unfold snocPrefix
      by_cases hi : i.1 < n
      · rw [dif_pos hi]; exact hgp ⟨i.1, hi⟩
      · rw [dif_neg hi]; exact congrArg g (by omega)
    let m₀ := Nat.find hex
    have hm₀ := Nat.find_spec hex
    exact ⟨snocPrefix prev.1 (Classical.choose hm₀), (Classical.choose_spec hm₀).2⟩

private theorem minBadPrefix_eq_of_lt {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) :
    ∀ {m n : ℕ} (i : ℕ) (him : i < m) (hmn : m ≤ n),
      (minBadPrefix R hbad n).1 ⟨i, lt_of_lt_of_le him hmn⟩ =
        (minBadPrefix R hbad m).1 ⟨i, him⟩ := by
  intro m n
  induction n with
  | zero => intro i him hmn; omega
  | succ n ih =>
    intro i him hmn
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := by omega
      have hin : i < n := lt_of_lt_of_le him hmn'
      change snocPrefix (minBadPrefix R hbad n).1 _ ⟨i, _⟩ = _
      simp only [snocPrefix, dif_pos hin]
      exact ih i him hmn'

private noncomputable def minBadSeq {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) (n : ℕ) : GTree k Q :=
  (minBadPrefix R hbad (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩

private theorem minBadSeq_extends {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) (n : ℕ) :
    ∃ g : ℕ → GTree k Q, IsBad R g ∧ ∀ i ≤ n, g i = minBadSeq R hbad i := by
  obtain ⟨g, hg, hgp⟩ := (minBadPrefix R hbad (n + 1)).2
  refine ⟨g, hg, fun i hi => ?_⟩
  have hgi := hgp ⟨i, by omega⟩
  rw [hgi]
  exact minBadPrefix_eq_of_lt R hbad i (Nat.lt_succ_self i) (by omega)

private theorem minBadSeq_isBad {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) : IsBad R (minBadSeq R hbad) := by
  intro i j hij
  obtain ⟨g, hg, hge⟩ := minBadSeq_extends R hbad j
  rw [← hge i (by omega), ← hge j le_rfl]
  exact hg i j hij

private theorem minBadSeq_minimal {k : ℕ} (R : Q → Q → Prop)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) (n : ℕ)
    (g : ℕ → GTree k Q) (hg : IsBad R g) (hpre : ∀ i < n, g i = minBadSeq R hbad i) :
    (minBadSeq R hbad n).size ≤ (g n).size := by
  classical
  have hex : ∃ t : GTree k Q, t.size = (g n).size ∧
      ExtendsBad R (snocPrefix (minBadPrefix R hbad n).1 t) := by
    refine ⟨g n, rfl, g, hg, fun i => ?_⟩
    unfold snocPrefix
    by_cases hi : i.1 < n
    · rw [dif_pos hi, hpre i.1 hi]
      exact (minBadPrefix_eq_of_lt R hbad i.1 (Nat.lt_succ_self i.1) (by omega)).symm
    · rw [dif_neg hi]; exact congrArg g (by omega)
  change (snocPrefix (minBadPrefix R hbad n).1 _ ⟨n, Nat.lt_succ_self n⟩).size ≤ (g n).size
  simp only [snocPrefix, lt_irrefl, ↓reduceDIte]
  have hle : Nat.find (p := fun m => ∃ t : GTree k Q, t.size = m ∧
      ExtendsBad R (snocPrefix (minBadPrefix R hbad n).1 t)) ⟨(g n).size, hex⟩ ≤ (g n).size :=
    Nat.find_min' ⟨(g n).size, hex⟩ hex
  have hspec := (Classical.choose_spec (Nat.find_spec (p := fun m => ∃ t : GTree k Q, t.size = m ∧
    ExtendsBad R (snocPrefix (minBadPrefix R hbad n).1 t)) ⟨(g n).size, hex⟩)).1
  rw [hspec]; exact hle

/-- Subtrees strictly smaller than some `T n` and embedding into `T n`. -/
private def IsSmall {k : ℕ} (R : Q → Q → Prop) (T : ℕ → GTree k Q) (u : GTree k Q) : Prop :=
  ∃ n, u.size < (T n).size ∧ GEmb R u (T n)

/-- Every minimal bad sequence makes `IsSmall R T` well-quasi-ordered under `GEmb R`. -/
private theorem isSmall_wqo {k : ℕ} (htrans : ∀ a b c, R a b → R b c → R a c)
    (hbad : ∃ f : ℕ → GTree k Q, IsBad R f) :
    WellQuasiOrdered (fun (a b : { u : GTree k Q // IsSmall R (minBadSeq R hbad) u }) =>
      GEmb R a.1 b.1) := by
  classical
  set T := minBadSeq R hbad
  intro f
  by_contra hnbad
  push Not at hnbad
  let idx : ℕ → ℕ := fun m => Classical.choose (f m).2
  have hidx_size : ∀ m, (f m).1.size < (T (idx m)).size :=
    fun m => (Classical.choose_spec (f m).2).1
  have hidx_emb : ∀ m, GEmb R (f m).1 (T (idx m)) :=
    fun m => (Classical.choose_spec (f m).2).2
  have hex : ∃ n, ∃ m, idx m = n := ⟨idx 0, 0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ m, n₀ ≤ idx m := fun m => Nat.find_min' hex ⟨m, rfl⟩
  let g : ℕ → GTree k Q := fun i => if i < n₀ then T i else (f (m₀ + (i - n₀))).1
  have hg_bad : IsBad R g := by
    intro i j hij hemb
    by_cases hj : j < n₀
    · have hi : i < n₀ := hij.trans hj
      simp only [g, if_pos hi, if_pos hj] at hemb
      exact minBadSeq_isBad R hbad i j hij hemb
    · by_cases hi : i < n₀
      · simp only [g, if_pos hi, if_neg hj] at hemb
        have htr := GEmb.trans htrans hemb (hidx_emb (m₀ + (j - n₀)))
        have hlt : i < idx (m₀ + (j - n₀)) := lt_of_lt_of_le hi (hmin _)
        exact minBadSeq_isBad R hbad i (idx (m₀ + (j - n₀))) hlt htr
      · simp only [g, if_neg hi, if_neg hj] at hemb
        exact hnbad (m₀ + (i - n₀)) (m₀ + (j - n₀)) (by omega) hemb
  have hle : (T n₀).size ≤ (g n₀).size :=
    minBadSeq_minimal R hbad n₀ g hg_bad (fun i hi => by simp [g, hi, T])
  have hlt : (g n₀).size < (T n₀).size := by
    simp only [g, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_zero]
    have h0 : idx m₀ = n₀ := hm₀
    rw [← h0]; exact hidx_size m₀
  omega

/-- Trees in `GTree (k + 1) Q` whose `.leaf` and `.node 0` subtrees are `IsSmall`. -/
private def Liftable {k : ℕ} (R : Q → Q → Prop) (T : ℕ → GTree (k + 1) Q) :
    GTree (k + 1) Q → Prop
  | .leaf q => IsSmall R T (.leaf q)
  | .node l cs => if l = 0 then IsSmall R T (.node l cs) else ∀ c ∈ cs, Liftable R T c

/-- Lifting `GTree (k + 1) Q` (when `Liftable`) into `GTree k { u // IsSmall R T u }`. -/
private def toUpper {k : ℕ} {T : ℕ → GTree (k + 1) Q} :
    (u : GTree (k + 1) Q) → Liftable R T u →
    GTree k { v : GTree (k + 1) Q // IsSmall R T v }
  | .leaf q, h => .leaf ⟨.leaf q, by simpa [Liftable] using h⟩
  | .node l cs, h =>
    if hl : l = 0 then
      .leaf ⟨.node l cs, by simpa [Liftable, hl] using h⟩
    else
      .node (l.pred hl)
        (cs.attach.map fun ⟨c, hc⟩ => toUpper c (by
          have h' : ∀ c ∈ cs, Liftable R T c := by simpa [Liftable, hl] using h
          exact h' c hc))

/-- Reflection lemma: `GEmb` on `toUpper` reflects back to `GEmb R`. -/
private theorem gEmb_of_toUpper {k : ℕ} {T : ℕ → GTree (k + 1) Q}
    {s t : GTree (k + 1) Q} {hs : Liftable R T s} {ht : Liftable R T t}
    (h : GEmb (fun a b : { v // IsSmall R T v } => GEmb R a.1 b.1)
      (toUpper (R := R) s hs) (toUpper (R := R) t ht)) :
    GEmb R s t := by
  have aux : ∀ n (s t : GTree (k + 1) Q) (hs : Liftable R T s) (ht : Liftable R T t),
      t.size ≤ n →
      GEmb (fun a b : { v // IsSmall R T v } => GEmb R a.1 b.1)
        (toUpper (R := R) s hs) (toUpper (R := R) t ht) →
      GEmb R s t := by
    intro n
    induction n with
    | zero => intro _ t _ _ ht _; exact absurd t.size_pos (by omega)
    | succ n ih =>
      intro s t hs ht htsz hemb
      cases t with
      | leaf qt =>
        cases s with
        | leaf qs =>
          simp only [toUpper] at hemb
          cases hemb with
          | leaf h' => exact h'
        | node ls css =>
          simp only [toUpper] at hemb
          split_ifs at hemb with hls
          · cases hemb with
            | leaf h' => exact h'
          · cases hemb
      | node lt cst =>
        by_cases hlt : lt = 0
        · cases s with
          | leaf qs =>
            simp only [toUpper, dif_pos hlt] at hemb
            cases hemb with
            | leaf h' => exact h'
          | node ls css =>
            simp only [toUpper, dif_pos hlt] at hemb
            split_ifs at hemb with hls
            · cases hemb with
              | leaf h' => exact h'
            · cases hemb
        · simp only [toUpper, dif_neg hlt] at hemb
          cases s with
          | leaf qs =>
            simp only [toUpper] at hemb
            cases hemb with
            | diveLeaf hc h' =>
              simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
              obtain ⟨c, hcmem, rfl⟩ := hc
              have hcsz := GTree.size_lt_node_of_mem (l := lt) hcmem
              exact .diveLeaf hcmem (ih (.leaf qs) c hs _ (by omega) (by simpa [toUpper] using h'))
          | node ls css =>
            by_cases hls : ls = 0
            · simp only [toUpper, dif_pos hls] at hemb
              cases hemb with
              | diveLeaf hc h' =>
                simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
                obtain ⟨c, hcmem, rfl⟩ := hc
                have hcsz := GTree.size_lt_node_of_mem (l := lt) hcmem
                exact .diveNode (by subst hls; exact Fin.zero_le lt) hcmem
                  (ih (.node ls css) c hs _ (by omega) (by simpa [toUpper, dif_pos hls] using h'))
            · simp only [toUpper, dif_neg hls] at hemb
              have hls_pos : 0 < ls.val := Fin.pos_iff_ne_zero.mpr hls
              have hlt_pos : 0 < lt.val := Fin.pos_iff_ne_zero.mpr hlt
              generalize heq_l : ls.pred hls = ls' at hemb
              generalize heq_r : lt.pred hlt = lt' at hemb
              cases hemb with
              | diveNode hle hc h' =>
                simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
                obtain ⟨c, hcmem, rfl⟩ := hc
                have hcsz := GTree.size_lt_node_of_mem (l := lt) hcmem
                have hle' : ls ≤ lt := by
                  have h1 : (ls.pred hls).val ≤ (lt.pred hlt).val := by rw [heq_l, heq_r]; exact hle
                  simp only [Fin.val_pred] at h1
                  exact Fin.le_def.mpr (by omega)
                exact .diveNode hle' hcmem
                  (ih (.node ls css) c hs _ (by omega) (by rw [toUpper, dif_neg hls, heq_l]; exact h'))
              | matchNode hsub =>
                have hls_eq : ls = lt := by
                  have h1 : (ls.pred hls).val = (lt.pred hlt).val := by rw [heq_l, heq_r]
                  simp only [Fin.val_pred] at h1
                  exact Fin.ext (by omega)
                subst hls_eq
                -- Recover `List.SublistForall₂ (GEmb R) css cst` from `hsub`
                have hsub' : List.SublistForall₂ (GEmb R) css cst := by
                  have hmap : ∀ (xs ys : List (GTree (k + 1) Q))
                      (hxs : ∀ a ∈ xs, Liftable R T a)
                      (hys : ∀ b ∈ ys, Liftable R T b)
                      (hysz : ∀ b ∈ ys, b.size ≤ n),
                      List.SublistForall₂
                        (GEmb (fun a b : { v // IsSmall R T v } => GEmb R a.1 b.1))
                        (xs.attach.map fun ⟨c, hc⟩ => toUpper c (hxs c hc))
                        (ys.attach.map fun ⟨c, hc⟩ => toUpper c (hys c hc)) →
                      List.SublistForall₂ (GEmb R) xs ys := by
                    intro xs ys
                    induction ys generalizing xs with
                    | nil =>
                      intro hxs hys _ h
                      cases xs with
                      | nil => exact .nil
                      | cons a as => simp at h; cases h
                    | cons b bs ihy =>
                      intro hxs hys hysz h
                      cases xs with
                      | nil => exact .nil
                      | cons a as =>
                        simp only [List.attach_cons, List.map_cons, List.map_map] at h
                        cases h with
                        | cons hab htl =>
                          refine .cons (ih a b _ _ (hysz b List.mem_cons_self) hab) ?_
                          exact ihy as
                            (fun c hc => hxs c (List.mem_cons_of_mem _ hc))
                            (fun c hc => hys c (List.mem_cons_of_mem _ hc))
                            (fun c hc => hysz c (List.mem_cons_of_mem _ hc))
                            (by simpa [Function.comp] using htl)
                        | cons_right htl =>
                          refine .cons_right ?_
                          exact ihy (a :: as) hxs
                            (fun c hc => hys c (List.mem_cons_of_mem _ hc))
                            (fun c hc => hysz c (List.mem_cons_of_mem _ hc))
                            (by simpa [List.attach_cons, List.map_cons, List.map_map, Function.comp] using htl)
                  exact hmap css cst
                    (fun c hc => by
                      have h' : ∀ c ∈ css, Liftable R T c := by simpa [Liftable, hls] using hs
                      exact h' c hc)
                    (fun c hc => by
                      have h' : ∀ c ∈ cst, Liftable R T c := by simpa [Liftable, hls] using ht
                      exact h' c hc)
                    (fun c hc => by have := GTree.size_lt_node_of_mem (l := ls) hc; omega)
                    hsub
                exact .matchNode hsub'
  exact aux t.size s t hs ht le_rfl h

/-- Every proper subtree of `T n` is `Liftable` (since `.leaf` and `.node 0` dive under
every internal node). -/
private theorem liftable_of_proper_subtree {k : ℕ} (hrefl : ∀ q, R q q)
    (T : ℕ → GTree (k + 1) Q) {n : ℕ} {u : GTree (k + 1) Q}
    (hsz : u.size < (T n).size)
    (hsub : ∀ v : GTree (k + 1) Q, GEmb R v u →
      ((∃ q, v = .leaf q) ∨ (∃ cs, v = .node 0 cs)) → GEmb R v (T n)) :
    Liftable R T u := by
  have aux : ∀ m (u : GTree (k + 1) Q), u.size ≤ m → u.size < (T n).size →
      (∀ v, GEmb R v u → ((∃ q, v = .leaf q) ∨ (∃ cs, v = .node 0 cs)) → GEmb R v (T n)) →
      Liftable R T u := by
    intro m
    induction m with
    | zero => intro u hu _ _; exact absurd u.size_pos (by omega)
    | succ m ih =>
      intro u hum husz hsub
      cases u with
      | leaf q =>
        simp only [Liftable]
        exact ⟨n, husz, hsub (.leaf q) (GEmb.refl hrefl _) (Or.inl ⟨q, rfl⟩)⟩
      | node l cs =>
        simp only [Liftable]
        split_ifs with hl
        · subst hl
          exact ⟨n, husz, hsub (.node 0 cs) (GEmb.refl hrefl _) (Or.inr ⟨cs, rfl⟩)⟩
        · intro c hc
          have hcsz := GTree.size_lt_node_of_mem (l := l) hc
          refine ih c (by omega) (by omega) (fun v hvc hv0 => hsub v ?_ hv0)
          rcases hv0 with ⟨q, rfl⟩ | ⟨csv, rfl⟩
          · exact .diveLeaf hc hvc
          · exact .diveNode (Fin.zero_le l) hc hvc
  exact aux u.size u le_rfl hsz hsub

private theorem liftable_of_child {k : ℕ} (hrefl : ∀ q, R q q)
    (T : ℕ → GTree (k + 1) Q) {n : ℕ} {l : Fin (k + 1)} {cs : List (GTree (k + 1) Q)}
    (hT : T n = .node l cs) {c : GTree (k + 1) Q} (hc : c ∈ cs) :
    Liftable R T c := by
  have hcsz : c.size < (T n).size := by rw [hT]; exact GTree.size_lt_node_of_mem hc
  refine liftable_of_proper_subtree hrefl T hcsz (fun v hvc hv0 => ?_)
  rw [hT]
  rcases hv0 with ⟨q, rfl⟩ | ⟨csv, rfl⟩
  · exact .diveLeaf hc hvc
  · exact .diveNode (Fin.zero_le l) hc hvc

/-- **Finite-label gap-condition Kruskal's Theorem.**
For every `k : ℕ` and every WQO preorder `(Q, R)`, `GTree k Q` is well-quasi-ordered
under `GEmb R`. -/
theorem gTree_wqo : ∀ (k : ℕ) {Q : Type u} {R : Q → Q → Prop},
    WellQuasiOrdered R → (∀ q, R q q) → (∀ a b c, R a b → R b c → R a c) →
    WellQuasiOrdered (GEmb (k := k) R)
  | 0, Q, R, hR, _, _ => by
    intro f
    have hleaf : ∀ n, ∃ q, f n = .leaf q := fun n => by
      cases h : f n with
      | leaf q => exact ⟨q, rfl⟩
      | node l _ => exact Fin.elim0 l
    let q : ℕ → Q := fun n => Classical.choose (hleaf n)
    have hq : ∀ n, f n = .leaf (q n) := fun n => Classical.choose_spec (hleaf n)
    obtain ⟨i, j, hij, hRij⟩ := hR q
    refine ⟨i, j, hij, ?_⟩
    rw [hq i, hq j]
    exact .leaf hRij
  | k + 1, Q, R, hR, hrefl, htrans => by
    classical
    by_contra hnot
    unfold WellQuasiOrdered at hnot
    push Not at hnot
    have hbad : ∃ f : ℕ → GTree (k + 1) Q, IsBad R f := hnot
    set T := minBadSeq R hbad
    let RB : { v : GTree (k + 1) Q // IsSmall R T v } →
        { v : GTree (k + 1) Q // IsSmall R T v } → Prop := fun a b => GEmb R a.1 b.1
    have hRB_wqo : WellQuasiOrdered RB := isSmall_wqo htrans hbad
    have hRB_refl : ∀ a, RB a a := fun a => GEmb.refl hrefl a.1
    have hRB_trans : ∀ a b c, RB a b → RB b c → RB a c :=
      fun _ _ _ h1 h2 => GEmb.trans htrans h1 h2
    have hUpper_wqo : WellQuasiOrdered (GEmb (k := k) RB) :=
      gTree_wqo k hRB_wqo hRB_refl hRB_trans
    haveI : IsPreorder (GTree k { v : GTree (k + 1) Q // IsSmall R T v }) (GEmb (k := k) RB) :=
      { refl := GEmb.refl hRB_refl
        trans := fun _ _ _ => GEmb.trans hRB_trans }
    have hcov : ∀ n, (∃ q, T n = .leaf q) ∨ (∃ cs, T n = .node 0 cs) ∨
        (∃ l cs, l ≠ 0 ∧ T n = .node l cs) := fun n => by
      cases h : T n with
      | leaf q => exact Or.inl ⟨q, rfl⟩
      | node l cs =>
        by_cases hl : l = 0
        · exact Or.inr (Or.inl ⟨cs, by rw [hl]⟩)
        · exact Or.inr (Or.inr ⟨l, cs, hl, rfl⟩)
    rcases exists_strictMono_of_three_cases _ _ _ hcov with
      ⟨φ, hφ, h0⟩ | ⟨φ, hφ, h1⟩ | ⟨φ, hφ, h2⟩
    · -- Case 0: infinitely many leaves
      let q : ℕ → Q := fun m => Classical.choose (h0 m)
      have hq : ∀ m, T (φ m) = .leaf (q m) := fun m => Classical.choose_spec (h0 m)
      obtain ⟨i, j, hij, hRij⟩ := hR q
      have hemb : GEmb R (T (φ i)) (T (φ j)) := by rw [hq i, hq j]; exact .leaf hRij
      exact minBadSeq_isBad R hbad (φ i) (φ j) (hφ hij) hemb
    · -- Case 1: infinitely many `.node 0 cs`
      let cs : ℕ → List (GTree (k + 1) Q) := fun m => Classical.choose (h1 m)
      have hcs : ∀ m, T (φ m) = .node 0 (cs m) := fun m => Classical.choose_spec (h1 m)
      have hcs_lift : ∀ m (c : GTree (k + 1) Q), c ∈ cs m → Liftable R T c :=
        fun m c hc => liftable_of_child hrefl T (hcs m) hc
      let L : ℕ → List (GTree k { v : GTree (k + 1) Q // IsSmall R T v }) :=
        fun m => (cs m).attach.map fun ⟨c, hc⟩ => toUpper c (hcs_lift m c hc)
      have hUpper_pwo := Set.partiallyWellOrderedOn_univ_iff.mpr hUpper_wqo
      have hList_pwo := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
        (GEmb (k := k) RB) hUpper_pwo
      obtain ⟨i, j, hij, hsub⟩ := hList_pwo.exists_lt (f := L) (by simp)
      have hsub_orig : List.SublistForall₂ (GEmb R) (cs i) (cs j) := by
        have hmap : ∀ (xs ys : List (GTree (k + 1) Q))
            (hxs : ∀ a ∈ xs, Liftable R T a) (hys : ∀ b ∈ ys, Liftable R T b),
            List.SublistForall₂ (GEmb (k := k) RB)
              (xs.attach.map fun ⟨c, hc⟩ => toUpper c (hxs c hc))
              (ys.attach.map fun ⟨c, hc⟩ => toUpper c (hys c hc)) →
            List.SublistForall₂ (GEmb R) xs ys := by
          intro xs ys
          induction ys generalizing xs with
          | nil =>
            intro _ _ h; cases xs with | nil => exact .nil | cons _ _ => simp at h; cases h
          | cons b bs ihy =>
            intro hxs hys h
            cases xs with
            | nil => exact .nil
            | cons a as =>
              simp only [List.attach_cons, List.map_cons, List.map_map] at h
              cases h with
              | cons hab htl =>
                exact .cons (gEmb_of_toUpper hab) (ihy as
                  (fun c hc => hxs c (List.mem_cons_of_mem _ hc))
                  (fun c hc => hys c (List.mem_cons_of_mem _ hc))
                  (by simpa [Function.comp] using htl))
              | cons_right htl =>
                exact .cons_right (ihy (a :: as) hxs
                  (fun c hc => hys c (List.mem_cons_of_mem _ hc))
                  (by simpa [List.attach_cons, List.map_cons, List.map_map, Function.comp] using htl))
        exact hmap (cs i) (cs j) (hcs_lift i) (hcs_lift j) hsub
      have hemb : GEmb R (T (φ i)) (T (φ j)) := by rw [hcs i, hcs j]; exact .matchNode hsub_orig
      exact minBadSeq_isBad R hbad (φ i) (φ j) (hφ hij) hemb
    · -- Case 2: infinitely many `.node l cs` with `l ≠ 0`
      have hlift : ∀ m, Liftable R T (T (φ m)) := fun m => by
        obtain ⟨l, cs, hl, hT⟩ := h2 m
        rw [hT]; simp only [Liftable, if_neg hl]
        exact fun c hc => liftable_of_child hrefl T hT hc
      let U : ℕ → GTree k { v : GTree (k + 1) Q // IsSmall R T v } :=
        fun m => toUpper (T (φ m)) (hlift m)
      obtain ⟨i, j, hij, hU⟩ := hUpper_wqo U
      have hemb : GEmb R (T (φ i)) (T (φ j)) := gEmb_of_toUpper hU
      exact minBadSeq_isBad R hbad (φ i) (φ j) (hφ hij) hemb

end GTreeWQO

/-- Ordered forests of `GTree k Empty` are WQO under `List.SublistForall₂ (GEmb Empty.elim)`. -/
theorem gForest_wqo (k : ℕ) :
    WellQuasiOrdered (List.SublistForall₂ (GEmb (k := k) (Q := Empty) Empty.elim)) := by
  have hE : WellQuasiOrdered (Empty.elim : Empty → Empty → Prop) :=
    fun f => Empty.elim (f 0)
  have hT : WellQuasiOrdered (GEmb (k := k) (Q := Empty) Empty.elim) :=
    gTree_wqo k hE (fun e => e.elim) (fun e => e.elim)
  haveI : IsPreorder (GTree k Empty) (GEmb (k := k) (Q := Empty) Empty.elim) :=
    { refl := GEmb.refl (fun e => e.elim)
      trans := fun _ _ _ => GEmb.trans (fun e => e.elim) }
  have hP := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (GEmb (k := k) (Q := Empty) Empty.elim) (Set.partiallyWellOrderedOn_univ_iff.mpr hT)
  intro f
  exact hP.exists_lt (f := f) (by simp)

/-! ### 2. Exact `RF₁` / `RF₂` structure and `depth2` gap characterization -/

/-- Order-1 covering of original codes (preserves `<` and `rel · 1`). -/
def CodeCovers1 (c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ ∀ i j : Fin (size c), rel c 1 i j → rel d 1 (g i) (g j)

theorem codeCovers1_of {c d : ℕ} (g : ℕ → ℕ) (hg : ∀ i < size c, g i < size d)
    (hmono : ∀ i < size c, ∀ j < size c, i < j → g i < g j)
    (hrel1 : ∀ i < size c, ∀ j < size c, rel c 1 i j → rel d 1 (g i) (g j)) :
    CodeCovers1 c d :=
  ⟨fun i => ⟨g i.1, hg i.1 i.2⟩, fun a b hab => Fin.mk_lt_mk.mpr (hmono a.1 a.2 b.1 b.2 hab),
    fun a b h => hrel1 a.1 a.2 b.1 b.2 h⟩

section PatternLaws

theorem pat2_to_pat1 {c : ℕ} (hc : pattern 2 c) : pattern 1 c :=
  ⟨hc.1, fun k hk => hc.2 k (by omega)⟩

theorem pat1_refl {c : ℕ} (hc : pattern 1 c) {i : ℕ} (hi : i < size c) : rel c 1 i i :=
  (hc.2 0 (by decide) i hi i hi i hi).1

theorem pat1_le {c : ℕ} (hc : pattern 1 c) {i j : ℕ} (hi : i < size c) (hj : j < size c)
    (h : rel c 1 i j) : i ≤ j := by
  have := (hc.2 0 (by decide) i hi j hj j hj).2.1 h
  simpa [rel] using this

theorem pat1_trans {c : ℕ} (hc : pattern 1 c) {i j l : ℕ}
    (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (h1 : rel c 1 i j) (h2 : rel c 1 j l) : rel c 1 i l :=
  (hc.2 0 (by decide) i hi j hj l hl).2.2.1 h1 h2

theorem pat1_convex {c : ℕ} (hc : pattern 1 c) {i j l : ℕ}
    (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (hij : i ≤ j) (hjl : j ≤ l) (h : rel c 1 i l) : rel c 1 i j :=
  (hc.2 0 (by decide) i hi j hj l hl).2.2.2 (by simpa [rel] using hij) (by simpa [rel] using hjl) h

theorem pat1_comparable {c : ℕ} (hc : pattern 1 c) {a b z : ℕ}
    (ha : a < size c) (hb : b < size c) (hz : z < size c)
    (haz : rel c 1 a z) (hbz : rel c 1 b z) (hab : a ≤ b) : rel c 1 a b :=
  pat1_convex hc ha hb hz hab (pat1_le hc hb hz hbz) haz

theorem pat2_refl {c : ℕ} (hc : pattern 2 c) {i : ℕ} (hi : i < size c) : rel c 2 i i :=
  (hc.2 1 (by decide) i hi i hi i hi).1

theorem pat2_sub1 {c : ℕ} (hc : pattern 2 c) {i j : ℕ} (hi : i < size c) (hj : j < size c)
    (h : rel c 2 i j) : rel c 1 i j :=
  (hc.2 1 (by decide) i hi j hj j hj).2.1 h

theorem pat2_trans {c : ℕ} (hc : pattern 2 c) {i j l : ℕ}
    (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (h1 : rel c 2 i j) (h2 : rel c 2 j l) : rel c 2 i l :=
  (hc.2 1 (by decide) i hi j hj l hl).2.2.1 h1 h2

theorem pat2_respect {c : ℕ} (hc : pattern 2 c) {i j l : ℕ}
    (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (h1 : rel c 1 i j) (h2 : rel c 1 j l) (h3 : rel c 2 i l) : rel c 2 i j :=
  (hc.2 1 (by decide) i hi j hj l hl).2.2.2 h1 h2 h3

/-- The set of strict `rel c 2`-predecessors of `i`. -/
noncomputable def pred2 (c i : ℕ) : Finset ℕ := by
  classical exact (Finset.range i).filter (fun a => rel c 2 a i)

/-- The `<₂`-chain depth of node `i` in code `c`: number of strict `rel c 2`-predecessors. -/
noncomputable def depth2 (c i : ℕ) : ℕ := (pred2 c i).card

theorem mem_pred2 {c i a : ℕ} : a ∈ pred2 c i ↔ a < i ∧ rel c 2 a i := by
  classical simp [pred2]

theorem depth2_lt_of_rel2 {c : ℕ} (hc : pattern 2 c) {i j : ℕ}
    (hij : i < j) (hj : j < size c) (h2 : rel c 2 i j) :
    depth2 c i < depth2 c j := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun a ha => ?_, fun heq => ?_⟩
  · rw [mem_pred2] at ha ⊢
    exact ⟨ha.1.trans hij, pat2_trans hc (by omega) (by omega) hj ha.2 h2⟩
  · have hi : i ∈ pred2 c j := mem_pred2.mpr ⟨hij, h2⟩
    rw [← heq, mem_pred2] at hi
    omega

/-- **Exact `depth2` gap characterization of `rel c 2` in any valid order-2 pattern.** -/
theorem rel2_iff_depth2_gap {c : ℕ} (hc : pattern 2 c) {i j : ℕ}
    (hij : i < j) (hj : j < size c) :
    rel c 2 i j ↔
      rel c 1 i j ∧
      ∀ m, i < m → m < size c → rel c 1 i m → rel c 1 m j → depth2 c i < depth2 c m := by
  have hc1 := pat2_to_pat1 hc
  have hi : i < size c := hij.trans hj
  constructor
  · intro h2
    refine ⟨pat2_sub1 hc hi hj h2, fun m him hm h1im h1mj => ?_⟩
    exact depth2_lt_of_rel2 hc him hm (pat2_respect hc hi hm hj h1im h1mj h2)
  · rintro ⟨h1ij, hgap⟩
    by_contra hnot
    have hlt : depth2 c i < depth2 c j := hgap j hij hj h1ij (pat1_refl hc1 hj)
    have hnsub : ¬ pred2 c j ⊆ pred2 c i := fun hsub =>
      not_le_of_gt hlt (Finset.card_le_card hsub)
    rw [Finset.not_subset] at hnsub
    obtain ⟨a, ha_j, ha_ni⟩ := hnsub
    have ha_gt : i < a := by
      rw [mem_pred2] at ha_j
      by_contra hle
      have hal : a ≤ i := by omega
      rcases Nat.eq_or_lt_of_le hal with rfl | hlt'
      · exact hnot ha_j.2
      · have h1aj : rel c 1 a j := pat2_sub1 hc (by omega) hj ha_j.2
        have h1ai : rel c 1 a i := pat1_comparable hc1 (by omega) hi hj h1aj h1ij (by omega)
        have h2ai : rel c 2 a i := pat2_respect hc (by omega) hi hj h1ai h1ij ha_j.2
        exact ha_ni (mem_pred2.mpr ⟨hlt', h2ai⟩)
    -- Choose the least strict `<₂`-predecessor `a₀` of `j` strictly above `i`.
    have hex : ∃ x, i < x ∧ x ∈ pred2 c j := ⟨a, ha_gt, ha_j⟩
    classical
    let a₀ := Nat.find hex
    have ha₀_spec : i < a₀ ∧ a₀ ∈ pred2 c j := Nat.find_spec hex
    have ha₀_min : ∀ x < a₀, ¬ (i < x ∧ x ∈ pred2 c j) := fun x hx => Nat.find_min hex hx
    have ha₀_lt_j : a₀ < j := (mem_pred2.mp ha₀_spec.2).1
    have ha₀_sz : a₀ < size c := ha₀_lt_j.trans hj
    have h2_a₀j : rel c 2 a₀ j := (mem_pred2.mp ha₀_spec.2).2
    have h1_a₀j : rel c 1 a₀ j := pat2_sub1 hc ha₀_sz hj h2_a₀j
    have h1_ia₀ : rel c 1 i a₀ :=
      pat1_comparable hc1 hi ha₀_sz hj h1ij h1_a₀j (by omega)
    -- Every strict `<₂`-predecessor of `a₀` is also a strict `<₂`-predecessor of `i`.
    have hsub : pred2 c a₀ ⊆ pred2 c i := by
      intro b hb
      rw [mem_pred2] at hb ⊢
      have hb_sz : b < size c := by omega
      have h2bj : rel c 2 b j := pat2_trans hc hb_sz ha₀_sz hj hb.2 h2_a₀j
      have hb_j : b ∈ pred2 c j := mem_pred2.mpr ⟨hb.1.trans ha₀_lt_j, h2bj⟩
      have hbi : b ≤ i := by
        by_contra hgt
        exact ha₀_min b hb.1 ⟨by omega, hb_j⟩
      rcases Nat.eq_or_lt_of_le hbi with rfl | hlt'
      · exact absurd h2bj hnot
      · have h1bj : rel c 1 b j := pat2_sub1 hc hb_sz hj h2bj
        have h1bi : rel c 1 b i := pat1_comparable hc1 hb_sz hi hj h1bj h1ij (by omega)
        exact ⟨hlt', pat2_respect hc hb_sz hi hj h1bi h1ij h2bj⟩
    have hle_d : depth2 c a₀ ≤ depth2 c i := Finset.card_le_card hsub
    have hlt_d : depth2 c i < depth2 c a₀ := hgap a₀ ha₀_spec.1 ha₀_sz h1_ia₀ h1_a₀j
    omega

end PatternLaws

/-! ### 3. Ordered `≤₁`-forest decomposition and `GEmb → CodeCovers` -/

section ForestDecomposition

/-- `r` is a `≤₁`-root of `c`. -/
def IsRoot1 (c r : ℕ) : Prop :=
  r < size c ∧ ∀ m < r, ¬ rel c 1 m r

/-- `a` is an immediate `≤₁`-child of `i` in `c`. -/
def IsChild1 (c i a : ℕ) : Prop :=
  a < size c ∧ i < a ∧ rel c 1 i a ∧ ∀ m, i < m → m < a → ¬ (rel c 1 i m ∧ rel c 1 m a)

theorem exists_root1 {c : ℕ} (hc : pattern 1 c) {x : ℕ} (hx : x < size c) :
    ∃ r, IsRoot1 c r ∧ rel c 1 r x := by
  classical
  have hex : ∃ r, r ≤ x ∧ rel c 1 r x := ⟨x, le_rfl, pat1_refl hc hx⟩
  let r := Nat.find hex
  obtain ⟨hrx, h1rx⟩ := Nat.find_spec hex
  refine ⟨r, ⟨by omega, fun m hmr h1mr => ?_⟩, h1rx⟩
  have h1mx : rel c 1 m x := pat1_trans hc (by omega) (by omega) hx h1mr h1rx
  exact Nat.find_min hex hmr ⟨by omega, h1mx⟩

theorem exists_child1 {c : ℕ} (hc : pattern 1 c) {i y : ℕ}
    (_hi : i < size c) (hy : y < size c) (hiy : i < y) (h1 : rel c 1 i y) :
    ∃ a, IsChild1 c i a ∧ rel c 1 a y := by
  classical
  have hex : ∃ a, i < a ∧ a ≤ y ∧ rel c 1 i a ∧ rel c 1 a y :=
    ⟨y, hiy, le_rfl, h1, pat1_refl hc hy⟩
  let a := Nat.find hex
  obtain ⟨hia, hay, h1ia, h1ay⟩ := Nat.find_spec hex
  refine ⟨a, ⟨by omega, hia, h1ia, fun m him hma ⟨h1im, h1ma⟩ => ?_⟩, h1ay⟩
  have h1my : rel c 1 m y := pat1_trans hc (by omega) (by omega) hy h1ma h1ay
  exact Nat.find_min hex hma ⟨him, by omega, h1im, h1my⟩

theorem root1_disjoint_lt {c : ℕ} (hc : pattern 1 c) {r₁ r₂ x y : ℕ}
    (hr1 : IsRoot1 c r₁) (hr2 : IsRoot1 c r₂) (hlt : r₁ < r₂)
    (hx : x < size c) (hy : y < size c) (h1x : rel c 1 r₁ x) (h1y : rel c 1 r₂ y) :
    x < y := by
  by_contra hge
  have hle_y : r₂ ≤ y := pat1_le hc hr2.1 hy h1y
  have h1r : rel c 1 r₁ r₂ := pat1_convex hc hr1.1 hr2.1 hx (by omega) (by omega) h1x
  exact hr2.2 r₁ hlt h1r

theorem root1_unique {c : ℕ} (hc : pattern 1 c) {r₁ r₂ x : ℕ}
    (hr1 : IsRoot1 c r₁) (hr2 : IsRoot1 c r₂) (hx : x < size c)
    (h1 : rel c 1 r₁ x) (h2 : rel c 1 r₂ x) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact absurd (root1_disjoint_lt hc hr1 hr2 h hx hx h1 h2) (lt_irrefl _)
  · rfl
  · exact absurd (root1_disjoint_lt hc hr2 hr1 h hx hx h2 h1) (lt_irrefl _)

theorem child1_disjoint_lt {c : ℕ} (hc : pattern 1 c) {i a₁ a₂ x y : ℕ}
    (ha1 : IsChild1 c i a₁) (ha2 : IsChild1 c i a₂) (hlt : a₁ < a₂)
    (hx : x < size c) (hy : y < size c) (h1x : rel c 1 a₁ x) (h1y : rel c 1 a₂ y) :
    x < y := by
  by_contra hge
  have hle_y : a₂ ≤ y := pat1_le hc ha2.1 hy h1y
  have h1a : rel c 1 a₁ a₂ := pat1_convex hc ha1.1 ha2.1 hx (by omega) (by omega) h1x
  exact ha2.2.2.2 a₁ ha1.2.1 hlt ⟨ha1.2.2.1, h1a⟩

theorem child1_unique {c : ℕ} (hc : pattern 1 c) {i a₁ a₂ x : ℕ}
    (ha1 : IsChild1 c i a₁) (ha2 : IsChild1 c i a₂) (hx : x < size c)
    (h1 : rel c 1 a₁ x) (h2 : rel c 1 a₂ x) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with h | rfl | h
  · exact absurd (child1_disjoint_lt hc ha1 ha2 h hx hx h1 h2) (lt_irrefl _)
  · rfl
  · exact absurd (child1_disjoint_lt hc ha2 ha1 h hx hx h2 h1) (lt_irrefl _)

/-- `t` is the `GTree k Empty` encoding the `≤₁`-subtree of `c` rooted at `i` with labels `lab`. -/
inductive IsTreeOf (c k : ℕ) (lab : ℕ → Fin k) : ℕ → GTree k Empty → Prop
  | mk (i : ℕ) (hi : i < size c) (children : List ℕ) (ts : List (GTree k Empty))
      (hsorted : children.Pairwise (· < ·))
      (hmem : ∀ a, a ∈ children ↔ IsChild1 c i a)
      (htrees : List.Forall₂ (IsTreeOf c k lab) children ts) :
      IsTreeOf c k lab i (.node (lab i) ts)

/-- `ts` is the `List (GTree k Empty)` encoding the entire `≤₁`-forest of `c` with labels `lab`. -/
def IsForestOf (c k : ℕ) (lab : ℕ → Fin k) (ts : List (GTree k Empty)) : Prop :=
  ∃ roots : List ℕ,
    roots.Pairwise (· < ·) ∧
    (∀ r, r ∈ roots ↔ IsRoot1 c r) ∧
    List.Forall₂ (IsTreeOf c k lab) roots ts

private theorem exists_forall₂ {α β : Type*} {P : α → β → Prop} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, P x y) : ∃ ys, List.Forall₂ P xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, .cons hb hbs⟩

theorem exists_isTreeOf (c k : ℕ) (lab : ℕ → Fin k) {i : ℕ} (hi : i < size c) :
    ∃ t, IsTreeOf c k lab i t := by
  classical
  have aux : ∀ n i, size c - i ≤ n → i < size c → ∃ t, IsTreeOf c k lab i t := by
    intro n
    induction n with
    | zero => intro i hle hi; omega
    | succ n ih =>
      intro i hle hi
      let children := (List.range (size c)).filter (fun a => decide (IsChild1 c i a))
      have hsorted : children.Pairwise (· < ·) :=
        (List.pairwise_lt_range (n := size c)).filter _
      have hmem : ∀ a, a ∈ children ↔ IsChild1 c i a := by
        intro a
        simp only [children, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hch : ∀ a ∈ children, ∃ t, IsTreeOf c k lab a t := fun a ha => by
        have hca := (hmem a).mp ha
        have hia : i < a := hca.2.1
        exact ih a (by omega) hca.1
      obtain ⟨ts, hts⟩ := exists_forall₂ hch
      exact ⟨.node (lab i) ts, .mk i hi children ts hsorted hmem hts⟩
  exact aux (size c - i) i le_rfl hi

theorem exists_isForestOf (c k : ℕ) (lab : ℕ → Fin k) :
    ∃ ts, IsForestOf c k lab ts := by
  classical
  let roots := (List.range (size c)).filter (fun r => decide (IsRoot1 c r))
  have hsorted : roots.Pairwise (· < ·) :=
    (List.pairwise_lt_range (n := size c)).filter _
  have hmem : ∀ r, r ∈ roots ↔ IsRoot1 c r := by
    intro r
    simp only [roots, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  obtain ⟨ts, hts⟩ := exists_forall₂ (fun r hr => exists_isTreeOf c k lab ((hmem r).mp hr).1)
  exact ⟨ts, ⟨roots, hsorted, hmem, hts⟩⟩

/-- From `List.SublistForall₂ R ts us` and `Forall₂ P xs ts` and `Forall₂ Q ys us` on strictly
increasing lists of `ℕ`, extract a strictly increasing matching `φ : ℕ → ℕ` from `xs` into `ys`. -/
private theorem sublistForall₂_match {β : Type*} {R : β → β → Prop} {P Q : ℕ → β → Prop}
    {xs ys : List ℕ} {ts us : List β}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·))
    (hP : List.Forall₂ P xs ts) (hQ : List.Forall₂ Q ys us)
    (hsub : List.SublistForall₂ R ts us) :
    ∃ φ : ℕ → ℕ,
      (∀ x ∈ xs, φ x ∈ ys) ∧
      (∀ x ∈ xs, ∃ t u, u ∈ us ∧ P x t ∧ Q (φ x) u ∧ R t u) ∧
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ < x₂ → φ x₁ < φ x₂) := by
  induction hsub generalizing xs ys with
  | nil =>
    cases hP
    exact ⟨id, by simp, by simp, by simp⟩
  | @cons t u ts' us' htu hsub' ih =>
    cases hP with
    | cons hxP hP' =>
      cases hQ with
      | cons hyQ hQ' =>
        rename_i x xs' y ys'
        have ⟨hxs_hd, hxs_tl⟩ := List.pairwise_cons.mp hxs
        have ⟨hys_hd, hys_tl⟩ := List.pairwise_cons.mp hys
        obtain ⟨φ', hmem', hrel', hmono'⟩ := ih hxs_tl hys_tl hP' hQ'
        refine ⟨fun a => if a = x then y else φ' a, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp
          · have hne : a ≠ x := by have := hxs_hd a ha'; omega
            simp only [if_neg hne]; exact List.mem_cons_of_mem _ (hmem' a ha')
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨t, u, List.mem_cons_self, hxP, by simpa using hyQ, htu⟩
          · have hne : a ≠ x := by have := hxs_hd a ha'; omega
            simp only [if_neg hne]
            obtain ⟨t', u', hu', hp', hq', hr'⟩ := hrel' a ha'
            exact ⟨t', u', List.mem_cons_of_mem _ hu', hp', hq', hr'⟩
        · intro a₁ ha₁ a₂ ha₂ hlt
          rcases List.mem_cons.mp ha₁ with rfl | ha₁'
          · rcases List.mem_cons.mp ha₂ with rfl | ha₂'
            · omega
            · have hne : a₂ ≠ a₁ := by omega
              simp only [↓reduceIte, if_neg hne]; exact hys_hd _ (hmem' a₂ ha₂')
          · rcases List.mem_cons.mp ha₂ with rfl | ha₂'
            · have := hxs_hd a₁ ha₁'; omega
            · have hne1 : a₁ ≠ x := by have := hxs_hd a₁ ha₁'; omega
              have hne2 : a₂ ≠ x := by have := hxs_hd a₂ ha₂'; omega
              simp only [if_neg hne1, if_neg hne2]; exact hmono' a₁ ha₁' a₂ ha₂' hlt
  | @cons_right u ts' us' hsub' ih =>
    cases hQ with
    | cons hyQ hQ' =>
      have ⟨_, hys_tl⟩ := List.pairwise_cons.mp hys
      obtain ⟨φ', hmem', hrel', hmono'⟩ := ih hxs hys_tl hP hQ'
      exact ⟨φ', fun a ha => List.mem_cons_of_mem _ (hmem' a ha),
        fun a ha => by
          obtain ⟨t', u', hu', hp', hq', hr'⟩ := hrel' a ha
          exact ⟨t', u', List.mem_cons_of_mem _ hu', hp', hq', hr'⟩,
        hmono'⟩

private theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, P x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hpx⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- **Tree-level transfer from `GEmb` to a gap-preserving `≤₁`-subtree embedding.** -/
theorem tree_gEmb_transfer {c d k : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {labc labd : ℕ → Fin k} {i j : ℕ} {t u : GTree k Empty}
    (ht : IsTreeOf c k labc i t) (hu : IsTreeOf d k labd j u)
    (hemb : GEmb Empty.elim t u) :
    ∃ g : ℕ → ℕ,
      (g i < size d ∧ rel d 1 j (g i)) ∧
      (∀ x < size c, rel c 1 i x → g x < size d ∧ rel d 1 (g i) (g x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → rel c 1 x y → rel d 1 (g x) (g y)) ∧
      (∀ x < size c, rel c 1 i x → labd (g x) = labc x) ∧
      (∀ m < size d, rel d 1 j m → rel d 1 m (g i) → labc i ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
  classical
  have aux : ∀ n (i j : ℕ) (t u : GTree k Empty), u.size ≤ n →
      IsTreeOf c k labc i t → IsTreeOf d k labd j u → GEmb Empty.elim t u →
      ∃ g : ℕ → ℕ,
        (g i < size d ∧ rel d 1 j (g i)) ∧
        (∀ x < size c, rel c 1 i x → g x < size d ∧ rel d 1 (g i) (g x)) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → x < y → g x < g y) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → rel c 1 x y → rel d 1 (g x) (g y)) ∧
        (∀ x < size c, rel c 1 i x → labd (g x) = labc x) ∧
        (∀ m < size d, rel d 1 j m → rel d 1 m (g i) → labc i ≤ labd m) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 x y →
          ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
            ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
    intro n
    induction n with
    | zero => intro _ _ _ u hu _ _ _; exact absurd u.size_pos (by omega)
    | succ n ih =>
      intro i j t u husz ht hu hemb
      cases ht with
      | mk _ hi chi ts hchi_s hchi_m hts =>
        cases hu with
        | mk _ hj chj us hchj_s hchj_m hus =>
          generalize hl1 : labc i = l1 at hemb
          generalize hl2 : labd j = l2 at hemb
          cases hemb with
          | diveNode hle hu_mem hemb' =>
            rename_i uc
            obtain ⟨b, hb_mem, hub⟩ := forall₂_exists_of_mem_right hus hu_mem
            have hbc : IsChild1 d j b := (hchj_m b).mp hb_mem
            have huc_sz : uc.size < (GTree.node (labd j) us).size :=
              GTree.size_lt_node_of_mem hu_mem
            obtain ⟨g, hgi, hsub, hmono, hrel1, hlab, hrgap, hpgap⟩ :=
              ih i b _ uc (by omega) (.mk i hi chi ts hchi_s hchi_m hts) hub
                (by rw [hl1]; exact hemb')
            refine ⟨g, ⟨hgi.1, pat1_trans hd hj hbc.1 hgi.1 hbc.2.2.1 hgi.2⟩,
              hsub, hmono, hrel1, hlab, ?_, hpgap⟩
            intro m hm h1jm h1mgi
            have hjm : j ≤ m := pat1_le hd hj hm h1jm
            rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
            · rw [hl2]; exact hle
            · -- Since `b` is an immediate child of `j`, `j < m ≤₁ g i`, and `b ≤₁ g i`, we get `b ≤₁ m`.
              have hbm : b ≤ m := by
                by_contra hlt_mb
                have h1mb : rel d 1 m b :=
                  pat1_comparable hd hm hbc.1 hgi.1 h1mgi hgi.2 (by omega)
                exact hbc.2.2.2 m hlt (by omega) ⟨h1jm, h1mb⟩
              have h1bm : rel d 1 b m :=
                pat1_comparable hd hbc.1 hm hgi.1 hgi.2 h1mgi hbm
              rw [← hl1]; exact hrgap m hm h1bm h1mgi
          | matchNode hsub_tu =>
            have hlab_eq : labc i = labd j := by rw [hl1, hl2]
            obtain ⟨φ, hφ_mem, hφ_rel, hφ_mono⟩ :=
              sublistForall₂_match hchi_s hchj_s hts hus hsub_tu
            have hchild_g : ∀ a ∈ chi, ∃ g : ℕ → ℕ,
                (g a < size d ∧ rel d 1 (φ a) (g a)) ∧
                (∀ x < size c, rel c 1 a x → g x < size d ∧ rel d 1 (g a) (g x)) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → x < y → g x < g y) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → rel c 1 x y → rel d 1 (g x) (g y)) ∧
                (∀ x < size c, rel c 1 a x → labd (g x) = labc x) ∧
                (∀ m < size d, rel d 1 (φ a) m → rel d 1 m (g a) → labc a ≤ labd m) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 x y →
                  ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
                    ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
              intro a ha
              obtain ⟨ta, ub, hub_mem, hta, hub, hemb_a⟩ := hφ_rel a ha
              have hub_sz : ub.size < (GTree.node (labd j) us).size :=
                GTree.size_lt_node_of_mem hub_mem
              exact ih a (φ a) ta ub (by omega) hta hub hemb_a
            let ga : ∀ a, a ∈ chi → ℕ → ℕ := fun a ha => Classical.choose (hchild_g a ha)
            have hga : ∀ a (ha : a ∈ chi),
                (ga a ha a < size d ∧ rel d 1 (φ a) (ga a ha a)) ∧
                (∀ x < size c, rel c 1 a x → ga a ha x < size d ∧ rel d 1 (ga a ha a) (ga a ha x)) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → x < y → ga a ha x < ga a ha y) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → rel c 1 x y → rel d 1 (ga a ha x) (ga a ha y)) ∧
                (∀ x < size c, rel c 1 a x → labd (ga a ha x) = labc x) ∧
                (∀ m < size d, rel d 1 (φ a) m → rel d 1 m (ga a ha a) → labc a ≤ labd m) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 x y →
                  ∀ m < size d, ga a ha x < m → rel d 1 (ga a ha x) m → rel d 1 m (ga a ha y) →
                    ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) :=
              fun a ha => Classical.choose_spec (hchild_g a ha)
            let g : ℕ → ℕ := fun x =>
              if x = i then j
              else if hx : ∃ a, a ∈ chi ∧ rel c 1 a x then
                ga (Classical.choose hx) (Classical.choose_spec hx).1 x
              else 0
            have hg_i : g i = j := by simp [g]
            have hg_child : ∀ a (ha : a ∈ chi) x, x < size c → rel c 1 a x → g x = ga a ha x := by
              intro a ha x hx hax
              have hac : IsChild1 c i a := (hchi_m a).mp ha
              have hia : i < a := hac.2.1
              have hle : a ≤ x := pat1_le hc hac.1 hx hax
              have hne : x ≠ i := by omega
              have hex : ∃ a', a' ∈ chi ∧ rel c 1 a' x := ⟨a, ha, hax⟩
              simp only [g, if_neg hne, dif_pos hex]
              have ha_eq : Classical.choose hex = a :=
                child1_unique hc ((hchi_m _).mp (Classical.choose_spec hex).1) hac hx
                  (Classical.choose_spec hex).2 hax
              subst ha_eq; rfl
            have hg_sub_child : ∀ a (ha : a ∈ chi) x, x < size c → rel c 1 a x →
                g x < size d ∧ rel d 1 (φ a) (g x) ∧ rel d 1 j (g x) := by
              intro a ha x hx hax
              rw [hg_child a ha x hx hax]
              have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
              have ⟨h1, h2⟩ := (hga a ha).2.1 x hx hax
              have hφx : rel d 1 (φ a) (ga a ha x) :=
                pat1_trans hd hφc.1 (hga a ha).1.1 h1 (hga a ha).1.2 h2
              exact ⟨h1, hφx, pat1_trans hd hj hφc.1 h1 hφc.2.2.1 hφx⟩
            refine ⟨g, ⟨by rw [hg_i]; exact hj, by rw [hg_i]; exact pat1_refl hd hj⟩,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · -- (2) subtree image
              intro x hx h1ix
              rw [hg_i]
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hlt
              · rw [hg_i]; exact ⟨hj, pat1_refl hd hj⟩
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hlt h1ix
                have ⟨h1, _, h3⟩ := hg_sub_child a ((hchi_m a).mpr hac) x hx hax
                exact ⟨h1, h3⟩
            · -- (3) strict monotonicity on `sub(c, i)`
              intro x hx y hy h1ix h1iy hxy
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hxy h1iy
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
                have hjφ : j < φ a := hφc.2.1
                have ⟨hgy_sz, hφy, _⟩ := hg_sub_child a ha y hy hay
                have hle : φ a ≤ g y := pat1_le hd hφc.1 hgy_sz hφy
                rw [hg_i]; omega
              · obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                obtain ⟨a₂, ha2c, ha2y⟩ := exists_child1 hc hi hy (hltx.trans hxy) h1iy
                have ha1 : a₁ ∈ chi := (hchi_m a₁).mpr ha1c
                have ha2 : a₂ ∈ chi := (hchi_m a₂).mpr ha2c
                rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
                · have hφlt : φ a₁ < φ a₂ := hφ_mono a₁ ha1 a₂ ha2 hlt
                  have hφ1c : IsChild1 d j (φ a₁) := (hchj_m (φ a₁)).mp (hφ_mem a₁ ha1)
                  have hφ2c : IsChild1 d j (φ a₂) := (hchj_m (φ a₂)).mp (hφ_mem a₂ ha2)
                  have ⟨hgx_sz, hφ1x, _⟩ := hg_sub_child a₁ ha1 x hx ha1x
                  have ⟨hgy_sz, hφ2y, _⟩ := hg_sub_child a₂ ha2 y hy ha2y
                  exact child1_disjoint_lt hd hφ1c hφ2c hφlt hgx_sz hgy_sz hφ1x hφ2y
                · rw [hg_child a₁ ha1 x hx ha1x, hg_child a₁ ha1 y hy ha2y]
                  exact (hga a₁ ha1).2.2.1 x hx y hy ha1x ha2y hxy
                · exact absurd (child1_disjoint_lt hc ha2c ha1c hgt hy hx ha2y ha1x) (by omega)
            · -- (4) `rel c 1` preservation
              intro x hx y hy h1ix h1iy h1xy
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · rw [hg_i]
                rcases Nat.eq_or_lt_of_le (pat1_le hc hi hy h1iy) with rfl | hlty
                · rw [hg_i]; exact pat1_refl hd hj
                · obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hlty h1iy
                  exact (hg_sub_child a ((hchi_m a).mpr hac) y hy hay).2.2
              · obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                have ha1 : a₁ ∈ chi := (hchi_m a₁).mpr ha1c
                have ha1y : rel c 1 a₁ y := pat1_trans hc ha1c.1 hx hy ha1x h1xy
                rw [hg_child a₁ ha1 x hx ha1x, hg_child a₁ ha1 y hy ha1y]
                exact (hga a₁ ha1).2.2.2.1 x hx y hy ha1x ha1y h1xy
            · -- (5) label preservation
              intro x hx h1ix
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · rw [hg_i]; exact hlab_eq.symm
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hltx h1ix
                have ha : a ∈ chi := (hchi_m a).mpr hac
                rw [hg_child a ha x hx hax]
                exact (hga a ha).2.2.2.2.1 x hx hax
            · -- (6) root-gap
              intro m hm h1jm h1mgi
              rw [hg_i] at h1mgi
              have h1 := pat1_le hd hj hm h1jm
              have h2 := pat1_le hd hm hj h1mgi
              have hmj : m = j := by omega
              subst hmj; rw [← hl1]; exact le_of_eq hlab_eq
            · -- (7) path-min-depth
              intro x hx y hy h1ix h1xy m hm hgxm h1gxm h1mgy
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · rw [hg_i] at hgxm h1gxm
                have hiy : i < y := by
                  have hle := pat1_le hc hi hy h1xy
                  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
                  · rw [hg_i] at h1mgy; have := pat1_le hd hm hj h1mgy; omega
                  · exact hlt
                obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hiy h1xy
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
                have ⟨hgy_sz, hφy, _⟩ := hg_sub_child a ha y hy hay
                have hga_sz : g a < size d := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)]; exact (hga a ha).1.1
                have h1φga : rel d 1 (φ a) (g a) := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)]; exact (hga a ha).1.2
                have h1gagy : rel d 1 (g a) (g y) := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1), hg_child a ha y hy hay]
                  exact (hga a ha).2.1 y hy hay |>.2
                -- Since `φ a` is an immediate child of `j`, `j < m ≤₁ g y`, and `φ a ≤₁ g y`, we get `φ a ≤₁ m`.
                have hφm : φ a ≤ m := by
                  by_contra hlt_mφ
                  have h1mφ : rel d 1 m (φ a) :=
                    pat1_comparable hd hm hφc.1 hgy_sz h1mgy hφy (by omega)
                  exact hφc.2.2.2 m hgxm (by omega) ⟨h1gxm, h1mφ⟩
                have h1φm : rel d 1 (φ a) m := pat1_comparable hd hφc.1 hm hgy_sz hφy h1mgy hφm
                rcases le_or_gt m (g a) with hmga | hgam
                · have h1mga : rel d 1 m (g a) :=
                    pat1_comparable hd hm hga_sz hgy_sz h1mgy h1gagy hmga
                  have hgap_a : labc a ≤ labd m := by
                    rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)] at h1mga
                    exact (hga a ha).2.2.2.2.2.1 m hm h1φm h1mga
                  exact ⟨a, hac.1, hac.2.1, hac.2.2.1, hay, hgap_a⟩
                · have h1gam : rel d 1 (g a) m :=
                    pat1_comparable hd hga_sz hm hgy_sz h1gagy h1mgy (by omega)
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)] at hgam h1gam
                  rw [hg_child a ha y hy hay] at h1mgy
                  obtain ⟨z, hz, haz, h1az, h1zy, hlabz⟩ :=
                    (hga a ha).2.2.2.2.2.2 a hac.1 y hy (pat1_refl hc hac.1) hay m hm hgam h1gam h1mgy
                  exact ⟨z, hz, hac.2.1.trans haz, pat1_trans hc hi hac.1 hz hac.2.2.1 h1az, h1zy, hlabz⟩
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hltx h1ix
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hay : rel c 1 a y := pat1_trans hc hac.1 hx hy hax h1xy
                rw [hg_child a ha x hx hax] at hgxm h1gxm
                rw [hg_child a ha y hy hay] at h1mgy
                exact (hga a ha).2.2.2.2.2.2 x hx y hy hax h1xy m hm hgxm h1gxm h1mgy
  exact aux u.size i j t u le_rfl ht hu hemb

/-- **Forest-level transfer from `List.SublistForall₂ (GEmb Empty.elim)` to a gap-preserving
order-1 covering of `c` into `d`.** -/
theorem forest_gEmb_transfer {c d k : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {labc labd : ℕ → Fin k} {ts us : List (GTree k Empty)}
    (ht : IsForestOf c k labc ts) (hu : IsForestOf d k labd us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    ∃ g : ℕ → ℕ,
      (∀ x < size c, g x < size d) ∧
      (∀ x < size c, ∀ y < size c, x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 x y → rel d 1 (g x) (g y)) ∧
      (∀ x < size c, labd (g x) = labc x) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
  classical
  obtain ⟨rc, hrc_s, hrc_m, hrc_t⟩ := ht
  obtain ⟨rd, hrd_s, hrd_m, hrd_t⟩ := hu
  obtain ⟨φ, hφ_mem, hφ_rel, hφ_mono⟩ :=
    sublistForall₂_match hrc_s hrd_s hrc_t hrd_t hsub
  have hroot_g : ∀ r ∈ rc, ∃ g : ℕ → ℕ,
      (g r < size d ∧ rel d 1 (φ r) (g r)) ∧
      (∀ x < size c, rel c 1 r x → g x < size d ∧ rel d 1 (g r) (g x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → rel c 1 x y → rel d 1 (g x) (g y)) ∧
      (∀ x < size c, rel c 1 r x → labd (g x) = labc x) ∧
      (∀ m < size d, rel d 1 (φ r) m → rel d 1 m (g r) → labc r ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
    intro r hr
    obtain ⟨tr, ur, _, htr, hur, hembr⟩ := hφ_rel r hr
    exact tree_gEmb_transfer hc hd htr hur hembr
  let gr : ∀ r, r ∈ rc → ℕ → ℕ := fun r hr => Classical.choose (hroot_g r hr)
  have hgr : ∀ r (hr : r ∈ rc),
      (gr r hr r < size d ∧ rel d 1 (φ r) (gr r hr r)) ∧
      (∀ x < size c, rel c 1 r x → gr r hr x < size d ∧ rel d 1 (gr r hr r) (gr r hr x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → x < y → gr r hr x < gr r hr y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → rel c 1 x y → rel d 1 (gr r hr x) (gr r hr y)) ∧
      (∀ x < size c, rel c 1 r x → labd (gr r hr x) = labc x) ∧
      (∀ m < size d, rel d 1 (φ r) m → rel d 1 m (gr r hr r) → labc r ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 x y →
        ∀ m < size d, gr r hr x < m → rel d 1 (gr r hr x) m → rel d 1 m (gr r hr y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) :=
    fun r hr => Classical.choose_spec (hroot_g r hr)
  let g : ℕ → ℕ := fun x =>
    if hx : ∃ r, r ∈ rc ∧ rel c 1 r x then
      gr (Classical.choose hx) (Classical.choose_spec hx).1 x
    else 0
  have hg_root : ∀ r (hr : r ∈ rc) x, x < size c → rel c 1 r x → g x = gr r hr x := by
    intro r hr x hx hrx
    have hex : ∃ r', r' ∈ rc ∧ rel c 1 r' x := ⟨r, hr, hrx⟩
    simp only [g, dif_pos hex]
    have hr_eq : Classical.choose hex = r :=
      root1_unique hc ((hrc_m _).mp (Classical.choose_spec hex).1) ((hrc_m r).mp hr) hx
        (Classical.choose_spec hex).2 hrx
    subst hr_eq; rfl
  have hg_sub_root : ∀ r (hr : r ∈ rc) x, x < size c → rel c 1 r x →
      g x < size d ∧ rel d 1 (φ r) (g x) := by
    intro r hr x hx hrx
    rw [hg_root r hr x hx hrx]
    have hφr : IsRoot1 d (φ r) := (hrd_m (φ r)).mp (hφ_mem r hr)
    have ⟨h1, h2⟩ := (hgr r hr).2.1 x hx hrx
    exact ⟨h1, pat1_trans hd hφr.1 (hgr r hr).1.1 h1 (hgr r hr).1.2 h2⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    exact (hg_sub_root r ((hrc_m r).mpr hrc) x hx hrx).1
  · intro x hx y hy hxy
    obtain ⟨r₁, hr1c, hr1x⟩ := exists_root1 hc hx
    obtain ⟨r₂, hr2c, hr2y⟩ := exists_root1 hc hy
    have hr1 : r₁ ∈ rc := (hrc_m r₁).mpr hr1c
    have hr2 : r₂ ∈ rc := (hrc_m r₂).mpr hr2c
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hφlt : φ r₁ < φ r₂ := hφ_mono r₁ hr1 r₂ hr2 hlt
      have hφ1c : IsRoot1 d (φ r₁) := (hrd_m (φ r₁)).mp (hφ_mem r₁ hr1)
      have hφ2c : IsRoot1 d (φ r₂) := (hrd_m (φ r₂)).mp (hφ_mem r₂ hr2)
      have ⟨hgx_sz, hφ1x⟩ := hg_sub_root r₁ hr1 x hx hr1x
      have ⟨hgy_sz, hφ2y⟩ := hg_sub_root r₂ hr2 y hy hr2y
      exact root1_disjoint_lt hd hφ1c hφ2c hφlt hgx_sz hgy_sz hφ1x hφ2y
    · rw [hg_root r₁ hr1 x hx hr1x, hg_root r₁ hr1 y hy hr2y]
      exact (hgr r₁ hr1).2.2.1 x hx y hy hr1x hr2y hxy
    · exact absurd (root1_disjoint_lt hc hr2c hr1c hgt hy hx hr2y hr1x) (by omega)
  · intro x hx y hy h1xy
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    have hr : r ∈ rc := (hrc_m r).mpr hrc
    have hry : rel c 1 r y := pat1_trans hc hrc.1 hx hy hrx h1xy
    rw [hg_root r hr x hx hrx, hg_root r hr y hy hry]
    exact (hgr r hr).2.2.2.1 x hx y hy hrx hry h1xy
  · intro x hx
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    have hr : r ∈ rc := (hrc_m r).mpr hrc
    rw [hg_root r hr x hx hrx]
    exact (hgr r hr).2.2.2.2.1 x hx hrx
  · intro x hx y hy h1xy m hm hgxm h1gxm h1mgy
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    have hr : r ∈ rc := (hrc_m r).mpr hrc
    have hry : rel c 1 r y := pat1_trans hc hrc.1 hx hy hrx h1xy
    rw [hg_root r hr x hx hrx] at hgxm h1gxm
    rw [hg_root r hr y hy hry] at h1mgy
    exact (hgr r hr).2.2.2.2.2.2 x hx y hy hrx h1xy m hm hgxm h1gxm h1mgy

/-- For valid order-1 patterns, `List.SublistForall₂ (GEmb Empty.elim)` on `≤₁`-forests
implies `CodeCovers1 c d`. -/
theorem forest_gEmb_implies_codeCovers1 {c d : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {ts us : List (GTree 1 Empty)}
    (ht : IsForestOf c 1 (fun _ => 0) ts) (hu : IsForestOf d 1 (fun _ => 0) us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    CodeCovers1 c d := by
  obtain ⟨g, hsz, hmono, hrel1, _, _⟩ := forest_gEmb_transfer hc hd ht hu hsub
  exact codeCovers1_of g hsz hmono hrel1

/-- For valid order-2 patterns with `depth2 < k`, `List.SublistForall₂ (GEmb Empty.elim)` on
`depth2`-labeled `≤₁`-forests implies Carlson's order-2 covering `CodeCovers c d`. -/
theorem forest_gEmb_implies_codeCovers {c d k : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    (hbc : ∀ i < size c, depth2 c i < k) (hbd : ∀ j < size d, depth2 d j < k)
    {ts us : List (GTree k Empty)}
    (ht : IsForestOf c k (fun i => if hi : i < size c then ⟨depth2 c i, hbc i hi⟩ else ⟨0, by
      have := hbc 0 hc.1; omega⟩) ts)
    (hu : IsForestOf d k (fun j => if hj : j < size d then ⟨depth2 d j, hbd j hj⟩ else ⟨0, by
      have := hbd 0 hd.1; omega⟩) us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    CodeCovers c d := by
  have hc1 := pat2_to_pat1 hc
  have hd1 := pat2_to_pat1 hd
  obtain ⟨g, hsz, hmono, hrel1, hlab, hpgap⟩ := forest_gEmb_transfer hc1 hd1 ht hu hsub
  refine codeCovers_of g hsz (fun i j hij hj => hmono i (hij.trans hj) j hj hij) ?_
  intro r hr i hi j hj hrel
  rcases hr with rfl | rfl
  · exact hrel1 i hi j hj hrel
  · have h1ij : rel c 1 i j := pat2_sub1 hc hi hj hrel
    have hle : i ≤ j := pat1_le hc1 hi hj h1ij
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact pat2_refl hd (hsz i hi)
    · rw [rel2_iff_depth2_gap hd (hmono i hi j hj hlt) (hsz j hj)]
      refine ⟨hrel1 i hi j hj h1ij, fun m hgm hm h1gm h1mgj => ?_⟩
      obtain ⟨z, hz, hiz, h1iz, h1zj, hlabz⟩ := hpgap i hi j hj h1ij m hm hgm h1gm h1mgj
      have h2iz : rel c 2 i z := pat2_respect hc hi hz hj h1iz h1zj hrel
      have hd_iz : depth2 c i < depth2 c z := depth2_lt_of_rel2 hc hiz hz h2iz
      have hli : depth2 d (g i) = depth2 c i := by
        have h := congrArg Fin.val (hlab i hi)
        simpa [hi, hsz i hi] using h
      have hzm : depth2 c z ≤ depth2 d m := by
        have h : (if h : z < size c then (⟨depth2 c z, hbc z h⟩ : Fin k) else _).val ≤
            (if h : m < size d then (⟨depth2 d m, hbd m h⟩ : Fin k) else _).val := hlabz
        simpa [hz, hm] using h
      omega

end ForestDecomposition

/-! ### 4. Main WQO Theorems for `RF₁` and `RF₂(k)` -/

section MainWQO

/-- Order-1 least values are monotone under `CodeCovers1`. -/
theorem value_le_of_codeCovers1 {rows : Rows} {c d : ℕ} {α β : Ord} (hc : 0 < size c)
    (hcov : CodeCovers1 c d) (hα : valueIs rows 1 c α) (hβ : valueIs rows 1 d β) : α ≤ β := by
  obtain ⟨g, hg, hgr⟩ := hcov
  obtain ⟨f, hf, hfg⟩ := hβ.1
  have hcf : covers rows 1 c (f ∘ g) := by
    refine ⟨hf.1.comp hg, fun r hr i j hij => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · refine hf.2 0 hr _ _ ?_
      have hij' : i ≤ j := by simpa [rel] using hij
      have hle : ((g i : ℕ)) ≤ (g j : ℕ) := hg.monotone hij'
      rw [rel, if_pos rfl]; exact hle
    · have hr1 : r = 1 := by omega
      subst hr1
      exact hf.2 1 hr _ _ (hgr i j hij)
  let top : Fin (size c) := ⟨size c - 1, by omega⟩
  have hgreat : IsGreatest (Set.range (f ∘ g)) (f (g top)) :=
    ⟨⟨top, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      exact (hf.1.comp hg).monotone (Fin.mk_le_mk.mpr (by have := i.2; omega))⟩
  exact (hα.2 ⟨f ∘ g, hcf, hgreat⟩).trans (hfg.2 ⟨g top, rfl⟩)

/-- **Covering-WQO for all valid order-1 patterns (`RF₁`).**
Every infinite sequence of valid order-1 patterns `c : ℕ → ℕ` has `i < j` with
`CodeCovers1 (c i) (c j)`. -/
theorem pattern1_wqo (c : ℕ → ℕ) (hc : ∀ n, pattern 1 (c n)) :
    ∃ i j, i < j ∧ CodeCovers1 (c i) (c j) := by
  classical
  let ts : ℕ → List (GTree 1 Empty) :=
    fun n => Classical.choose (exists_isForestOf (c n) 1 (fun _ => 0))
  have hts : ∀ n, IsForestOf (c n) 1 (fun _ => 0) (ts n) :=
    fun n => Classical.choose_spec (exists_isForestOf (c n) 1 (fun _ => 0))
  obtain ⟨i, j, hij, hsub⟩ := gForest_wqo 1 ts
  exact ⟨i, j, hij, forest_gEmb_implies_codeCovers1 (hc i) (hc j) (hts i) (hts j) hsub⟩

/-- **Covering-WQO and value monotonicity for all valid order-1 patterns (`RF₁`).** -/
theorem pattern1_wqo_value {rows : Rows} (c : ℕ → ℕ) (hc : ∀ n, pattern 1 (c n))
    (v : ℕ → Ord) (hv : ∀ n, valueIs rows 1 (c n) (v n)) :
    ∃ i j, i < j ∧ CodeCovers1 (c i) (c j) ∧ v i ≤ v j := by
  obtain ⟨i, j, hij, hcov⟩ := pattern1_wqo c hc
  exact ⟨i, j, hij, hcov, value_le_of_codeCovers1 (hc i).1 hcov (hv i) (hv j)⟩

/-- **Covering-WQO for all bounded-`≤₂`-depth valid order-2 patterns (`RF₂(k)`).**
For every `k : ℕ`, every infinite sequence of valid order-2 patterns `c : ℕ → ℕ`
with `∀ n, ∀ x < size (c n), depth2 (c n) x < k` has `i < j` with `CodeCovers (c i) (c j)`. -/
theorem pattern2_boundedDepth_wqo (k : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n))
    (hbound : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) := by
  classical
  let lab : ℕ → ℕ → Fin k := fun n x =>
    if hx : x < size (c n) then ⟨depth2 (c n) x, hbound n x hx⟩
    else ⟨0, by have := hbound n 0 (hc n).1; omega⟩
  let ts : ℕ → List (GTree k Empty) :=
    fun n => Classical.choose (exists_isForestOf (c n) k (lab n))
  have hts : ∀ n, IsForestOf (c n) k (lab n) (ts n) :=
    fun n => Classical.choose_spec (exists_isForestOf (c n) k (lab n))
  obtain ⟨i, j, hij, hsub⟩ := gForest_wqo k ts
  exact ⟨i, j, hij,
    forest_gEmb_implies_codeCovers (hc i) (hc j) (hbound i) (hbound j) (hts i) (hts j) hsub⟩

/-- **Covering-WQO and `canonicalValue 2` monotonicity on `RF₂(k)`.** -/
theorem pattern2_boundedDepth_wqo_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n))
    (hbound : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) := by
  obtain ⟨i, j, hij, hcov⟩ := pattern2_boundedDepth_wqo k c hc hbound
  have hvi : valueIs rows 2 (c i) (canonicalValue 2 (c i)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc i)]
    exact RnCodedMinima.codeValue_valueIs hR (hc i)
  have hvj : valueIs rows 2 (c j) (canonicalValue 2 (c j)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc j)]
    exact RnCodedMinima.codeValue_valueIs hR (hc j)
  exact ⟨i, j, hij, hcov, value_le_of_codeCovers (hc i).1 hcov hvi hvj⟩

/-- **Covering-WQO, `canonicalValue 2`, and Carlson κ-index (`valueIndex`) monotonicity on `RF₂(k)`.** -/
theorem pattern2_boundedDepth_wqo_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n))
    (hbound : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) ∧
      RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ ≤
        RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := by
  obtain ⟨i, j, hij, hcov, hval⟩ := pattern2_boundedDepth_wqo_value hR k c hc hbound
  refine ⟨i, j, hij, hcov, hval, ?_⟩
  rcases eq_or_lt_of_le hval with heq | hlt
  · have hsub : (⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ : canonicalRange 2) =
        ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := Subtype.ext heq
    rw [hsub]
  · exact le_of_lt ((RnEncoderCore.idx_lt ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩
      ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩).2 hlt)

end MainWQO

/-! ### 5. Concrete `< ε₀` corroboration via `R1Calculator` (`by decide`) -/

section R1CalculatorChecks

/-- Order-1 pure-`R₁` endpoint check for the 2-point chain `0 <₁ 1` (`ω` → `ω + 1`):
`R1Calculator.endpoint ω = ω + 1` and `intervalCheck ω (ω + 1) = true`. -/
theorem r1calc_chain2_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nwp1 : ONote := ONote.oadd n1 1 n1
    R1Calculator.endpoint nw = nwp1 ∧
      R1Calculator.intervalCheck ⟨nw, by decide⟩ ⟨nwp1, by decide⟩ = true := by
  decide

/-- Order-1 pure-`R₁` endpoint check for the 3-point chain `0 <₁ 1 <₁ 2` (`ω^ω` → `ω^ω + ω + 1`):
witnessing the `< ε₀` monotone jump under `CodeCovers1` from 2-chain (`ω + 1`) to 3-chain
(`ω^ω + ω + 1`). -/
theorem r1calc_chain3_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nww : ONote := ONote.oadd nw 1 .zero
    let end3 : ONote := ONote.oadd nw 1 (ONote.oadd n1 1 n1)
    R1Calculator.endpoint nww = end3 ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨end3, by decide⟩ = true := by
  decide

/-- Order-1 pure-`R₁` endpoint check for the 2-branch fork (`ω^2` → `ω^2 + 2`):
matching `0 <₁ 1`, `0 <₁ 2` at `ω^2 < ω^2 + 1 < ω^2 + 2` (and `endpoint (ω^2) = ω^2 + 2`). -/
theorem r1calc_fork_omega_sq_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let n2 : ONote := ONote.oadd .zero 2 .zero
    let nw2 : ONote := ONote.oadd n2 1 .zero
    let end2 : ONote := ONote.oadd n2 1 n2
    R1Calculator.endpoint nw2 = end2 ∧
      R1Calculator.intervalCheck ⟨nw2, by decide⟩ ⟨ONote.oadd n2 1 n1, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nw2, by decide⟩ ⟨end2, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnRespectingForestWQO

#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.gTree_wqo
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.gForest_wqo
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.rel2_iff_depth2_gap
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.forest_gEmb_implies_codeCovers1
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.forest_gEmb_implies_codeCovers
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.pattern1_wqo
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.pattern1_wqo_value
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.pattern2_boundedDepth_wqo
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.pattern2_boundedDepth_wqo_value
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.pattern2_boundedDepth_wqo_valueIndex
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.r1calc_chain2_check
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.r1calc_chain3_check
#print axioms LogicUnity.CrossRepo.RnRespectingForestWQO.r1calc_fork_omega_sq_check



