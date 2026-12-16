import LogicUnity.CrossRepo.ReflectionAdjoinTripleCap
import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# Exact Induced-Cover WQO and Finite-Age Characterization of Candidate A's Native Core Through `C = ω^(ω²)` and `3C = ω^(ω²) · 3`

Components 3 & 5 of the I-1 programme (closing the open native-WQO gap beyond two scales in
`I1-FRONTIER.md`, generalizing `ReflectionNativeTwoScaleWQO.native_wqo` from the two-scale
cutoff `ω^(ω·3)` to the entire known exact native core through `C = ω^(ω²)` and `3C = ω^(ω²) · 3`).

## Main results

1. **All-finite-scale laminarity and boundary avoidance** (`pairAtSomeScale_laminar`,
   `pairAtSomeScale_avoid_limit`, `pairAtSomeScale_avoid_target`, `pairAtSomeScale_avoid_triple`):
   across ALL finite scales `h : ℕ`, `PairAtSomeScale` is strictly laminar with pairwise disjoint
   endpoints, and no finite-scale pair ever hits or crosses `C = ω^(ω²)`, `2C`, or `3C`.
2. **Unified exact classification through `3C`** (`exact_through_triple`, `cover_of_pair_iff`,
   `strictCover_of_pair_iff`): `Fact xs l` for `xs.getLast? = some c` (`c ≤ 3C`) is completely
   determined by `PairThroughTriple`, and any strictly monotone map preserving & reflecting
   `PairThroughTriple` is an exact induced cover `Cover`.
3. **Unbounded-depth ordered pair-point forests (`NTree`/`NForest`) and Kruskal WQO**
   (`nForest_wqo`, `nForestEmb_gives_map`, `parseLaminar_spec`): every finite strictly-laminar
   endpoint-disjoint pair system decomposes into an `NForest` whose Kruskal embedding induces
   a pair-preserving-and-reflecting order embedding.
4. **All-finite-scales WQO and exact finite-age completeness below `C = ω^(ω²)`**:
   * `native_allFiniteScales_wqo`: ALL finite native diagrams strictly below `C = ω^(ω²)` (of
     arbitrary unbounded nesting depth across all finite scales `h : ℕ`) are well-quasi-ordered
     under exact induced covering `StrictCover`.
   * `forest_realizable_below_limit`: CONVERSELY, every finite `NForest` (of arbitrary depth)
     is realized by an actual native chart strictly below `C = ω^(ω²)`, identifying the native
     finite age below `C` as precisely the class of all finite strictly-laminar endpoint-disjoint
     interval systems.
5. **Full native core WQO through `3C = ω^(ω²) · 3`** (`native_through_triple_wqo`):
   ALL finite native diagrams in `[0, 3C]` — including both the first infinite-scale wave
   `C → 2C` and the first shared-head phenomenon `C → 2C, C → 3C` — are well-quasi-ordered
   under exact induced covering `TripleCover`.
6. **`R1Calculator` checks below `ε₀`** (`by decide`) for `C = ω^(ω²)`, `2C`, `3C`, and
   representative finite-scale coordinates.
-/

namespace LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO

open Ordinal Order
open LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion
open AllFiniteScales FiniteScaleGeometry FiniteScaleGrid
open ExceptionalScaleCore PostInfiniteUniform TripleLimitSource AdjoinTripleCap
open FirstDoubleLimit (target source_lt)
open TransfiniteWaveInduction (rho)
open LogicUnity.CrossRepo.RnRespectingForestWQO (GTree GEmb gTree_wqo)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. All-finite-scale laminarity and avoidance of `C`, `2C`, `3C` -/

theorem pairAtSomeScale_lt {a c : O} (h : PairAtSomeScale a c) : a < c := by
  obtain ⟨k, i, rfl, rfl⟩ := h
  exact low_lt_high k i

theorem pairAtSomeScale_laminar {a₁ c₁ a₂ c₂ : O}
    (h₁ : PairAtSomeScale a₁ c₁) (h₂ : PairAtSomeScale a₂ c₂) :
    (a₁ = a₂ ∧ c₁ = c₂) ∨ c₁ < a₂ ∨ c₂ < a₁ ∨ (a₁ < a₂ ∧ c₂ < c₁) ∨ (a₂ < a₁ ∧ c₁ < c₂) := by
  obtain ⟨k₁, i₁, rfl, rfl⟩ := h₁
  obtain ⟨k₂, i₂, rfl, rfl⟩ := h₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · rcases cross_scale hlt i₁ i₂ with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  · rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact Or.inr (Or.inl (separated hi))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl (separated hi)))
  · rcases cross_scale hgt i₂ i₁ with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))

private theorem succ_before_lim {q b : O} (hl : IsSuccLimit b) (hlt : q < b) : q + 1 < b := by
  rw [← succ_eq_add_one]
  exact hl.isSuccPrelimit.succ_lt hlt

private theorem succ_ne_lim {q b : O} (hl : IsSuccLimit b) : q + 1 ≠ b := by
  intro heq
  have h := succ_before_lim hl (heq ▸ lt_add_one q)
  rw [heq] at h
  exact (lt_irrefl _) h

theorem avoid_width_mul_limit {k : ℕ} {m q : O} (hl : IsSuccLimit q) (hm : m = width k * q)
    (i : O) : high k i < m ∨ m < low k i := by
  let p : O := 2 * i + 1
  have hlo : low k i = width k * p := rfl
  have hhi : high k i = width k * (p + 1) := by
    change width k * (2 * i + 2) = width k * ((2 * i + 1) + 1)
    rw [add_assoc, show (1 : O) + 1 = 2 by norm_num]
  have hord := (isNormal_mul_right (width_pos k)).strictMono
  have hpq : p ≠ q := succ_ne_lim hl
  rw [hm, hlo, hhi]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact Or.inl (hord (succ_before_lim hl hlt))
  · exact Or.inr (hord hgt)

theorem pairAtSomeScale_avoid_limit {a c : O} (h : PairAtSomeScale a c) :
    c < limit ∨ limit < a := by
  obtain ⟨k, i, rfl, rfl⟩ := h
  exact avoid_width_mul_limit PostLimitUniform.limit_isLimit
    (PostLimitUniform.width_mul_limit k).symm i

theorem pairAtSomeScale_avoid_target {a c : O} (h : PairAtSomeScale a c) :
    c < target ∨ target < a := by
  obtain ⟨k, i, rfl, rfl⟩ := h
  have hm : target = width k * target := by
    unfold target
    rw [mul_add, PostLimitUniform.width_mul_limit]
  exact avoid_width_mul_limit target_limit hm i

theorem triple_limit : IsSuccLimit triple :=
  isSuccLimit_add _ PostLimitUniform.limit_isLimit

theorem pairAtSomeScale_avoid_triple {a c : O} (h : PairAtSomeScale a c) :
    c < triple ∨ triple < a := by
  obtain ⟨k, i, rfl, rfl⟩ := h
  have hm : triple = width k * triple := by
    unfold triple target
    rw [mul_add, mul_add, PostLimitUniform.width_mul_limit]
  exact avoid_width_mul_limit triple_limit hm i

theorem low_isSuccLimit (k : ℕ) (i : O) : IsSuccLimit (low k i) :=
  isSuccLimit_mul_left (width_limit k) (zero_le.trans_lt (lt_add_of_pos_right _ one_pos))

theorem high_isSuccLimit (k : ℕ) (i : O) : IsSuccLimit (high k i) := by
  have h2 : (0 : O) < 2 := by exact_mod_cast (show (0 : ℕ) < 2 by decide)
  exact isSuccLimit_mul_left (width_limit k) (zero_le.trans_lt (lt_add_of_pos_right _ h2))

theorem not_pairAtSomeScale_succ_left (x c : O) : ¬ PairAtSomeScale (x + 1) c := by
  rintro ⟨k, i, hx, _⟩
  have hl := low_isSuccLimit k i
  rw [← hx] at hl
  exact succ_ne_lim hl rfl

theorem not_pairAtSomeScale_succ_right (a x : O) : ¬ PairAtSomeScale a (x + 1) := by
  rintro ⟨k, i, _, hx⟩
  have hl := high_isSuccLimit k i
  rw [← hx] at hl
  exact succ_ne_lim hl rfl

/-! ### 2. Unified exact native classification through `3C` and exact induced covers -/

/-- Exact native endpoint pair relation on `[0, 3C]`: all finite-scale pairs plus the two
infinite-scale shared-head pairs `(C, 2C)` and `(C, 3C)`. -/
def PairThroughTriple (a c : O) : Prop :=
  PairAtSomeScale a c ∨ (a = limit ∧ c = target) ∨ (a = limit ∧ c = triple)

theorem exact_through_triple {c : O} (hc : c ≤ triple) {xs : List O} {l : ℕ}
    (last : xs.getLast? = some c) :
    Fact xs l ↔
      xs.Pairwise (· < ·) ∧ xs.length = l + 1 ∧ 2 ≤ l ∧
        ∃ a, xs.head? = some a ∧ PairThroughTriple a c := by
  rcases lt_or_eq_of_le hc with hlt | rfl
  · rw [exact_below_triple hlt xs l last]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun a => and_congr_right fun _ => ?_
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨_, hEq⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hEq hlt.ne
  · rw [exact_first_triple_limit last]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro ha
      exact ⟨limit, ha, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨a, ha, hpair | ⟨_, hEq⟩ | ⟨rfl, _⟩⟩
      · rcases pairAtSomeScale_avoid_triple hpair with h1 | h2
        · exact absurd h1 (lt_irrefl _)
        · exact absurd ((pairAtSomeScale_lt hpair).trans' h2) (lt_irrefl _)
      · exact absurd hEq target_lt_triple.ne'
      · exact ha

/-- A finite strictly increasing chart of ordinals `≤ B`. -/
structure Chart (B : O) (n : ℕ) where
  points : Fin n → O
  inc : StrictMono points
  cap : ∀ i, points i ≤ B

/-- A finite strictly increasing chart of ordinals strictly `< B`. -/
structure StrictChart (B : O) (n : ℕ) where
  points : Fin n → O
  inc : StrictMono points
  cap : ∀ i, points i < B

/-- Exact induced covering between finite native charts (preserving AND reflecting all native
`Fact` rows of every length `l`). -/
def Cover {B : O} {n m : ℕ} (A : Chart B n) (C : Chart B m) : Prop :=
  ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ (xs : List (Fin n)) (l : ℕ),
    Fact (xs.map A.points) l ↔ Fact ((xs.map f).map C.points) l

/-- Exact induced covering between strict finite native charts below `B`. -/
def StrictCover {B : O} {n m : ℕ} (A : StrictChart B n) (C : StrictChart B m) : Prop :=
  ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ (xs : List (Fin n)) (l : ℕ),
    Fact (xs.map A.points) l ↔ Fact ((xs.map f).map C.points) l

theorem cover_of_pair_iff {n m : ℕ} (A : Chart triple n) (C : Chart triple m)
    (f : Fin n → Fin m) (hf : StrictMono f)
    (hpair : ∀ a c : Fin n,
      PairThroughTriple (A.points a) (A.points c) ↔
        PairThroughTriple (C.points (f a)) (C.points (f c))) :
    Cover A C := by
  refine ⟨f, hf, fun xs l => ?_⟩
  cases xs with
  | nil => rfl
  | cons a as =>
    let ys := a :: as
    obtain ⟨c, hc⟩ : ∃ c, ys.getLast? = some c := Option.isSome_iff_exists.mp (by simp [ys])
    have hlastA : (ys.map A.points).getLast? = some (A.points c) := by
      rw [List.getLast?_map, hc]; rfl
    have hlastC : ((ys.map f).map C.points).getLast? = some (C.points (f c)) := by
      rw [List.getLast?_map, List.getLast?_map, hc]; rfl
    rw [exact_through_triple (A.cap c) hlastA, exact_through_triple (C.cap (f c)) hlastC]
    have hpw : ((ys.map f).map C.points).Pairwise (· < ·) ↔ (ys.map A.points).Pairwise (· < ·) := by
      rw [List.map_map, List.pairwise_map, List.pairwise_map]
      constructor
      · exact fun h => h.imp fun {x y} hxy => A.inc (hf.lt_iff_lt.mp (C.inc.lt_iff_lt.mp hxy))
      · exact fun h => h.imp fun {x y} hxy => C.inc (hf (A.inc.lt_iff_lt.mp hxy))
    simp only [ys, List.map_cons, List.length_cons, List.length_map, List.head?_cons,
      Option.some.injEq, exists_eq_left']
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons]
    rw [hpw, hpair a c]

theorem strictCover_of_pair_iff {n m : ℕ} (A : StrictChart limit n) (C : StrictChart limit m)
    (f : Fin n → Fin m) (hf : StrictMono f)
    (hpair : ∀ a c : Fin n,
      PairAtSomeScale (A.points a) (A.points c) ↔
        PairAtSomeScale (C.points (f a)) (C.points (f c))) :
    StrictCover A C := by
  refine ⟨f, hf, fun xs l => ?_⟩
  cases xs with
  | nil => rfl
  | cons a as =>
    let ys := a :: as
    obtain ⟨c, hc⟩ : ∃ c, ys.getLast? = some c := Option.isSome_iff_exists.mp (by simp [ys])
    have hlastA : (ys.map A.points).getLast? = some (A.points c) := by
      rw [List.getLast?_map, hc]; rfl
    have hlastC : ((ys.map f).map C.points).getLast? = some (C.points (f c)) := by
      rw [List.getLast?_map, List.getLast?_map, hc]; rfl
    rw [exact_below_limit (A.cap c) hlastA, exact_below_limit (C.cap (f c)) hlastC]
    have hpw : ((ys.map f).map C.points).Pairwise (· < ·) ↔ (ys.map A.points).Pairwise (· < ·) := by
      rw [List.map_map, List.pairwise_map, List.pairwise_map]
      constructor
      · exact fun h => h.imp fun {x y} hxy => A.inc (hf.lt_iff_lt.mp (C.inc.lt_iff_lt.mp hxy))
      · exact fun h => h.imp fun {x y} hxy => C.inc (hf (A.inc.lt_iff_lt.mp hxy))
    simp only [ShapeAtSomeScale, ys, List.map_cons, List.length_cons, List.length_map,
      List.head?_cons, Option.some.injEq, exists_eq_left']
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons]
    rw [hpw, hpair a c]

/-! ### 3. Unbounded-depth ordered pair-point forests (`NTree`/`NForest`) and Kruskal WQO -/

/-- Ordered pair-point trees: `.leaf ()` represents an unpaired point, and `.node 0 cs`
represents a matched pair `(a, c)` enclosing the ordered forest `cs` of interior trees. -/
abbrev NTree := GTree 1 Unit
abbrev NForest := List NTree
abbrev NTreeEmb : NTree → NTree → Prop := GEmb (k := 1) (Q := Unit) (fun _ _ => True)
abbrev NForestEmb : NForest → NForest → Prop := List.SublistForall₂ NTreeEmb

/-- Kruskal's Theorem for unbounded-depth pair-point trees. -/
theorem nTree_wqo : WellQuasiOrdered NTreeEmb :=
  gTree_wqo 1 (fun _ => ⟨0, 1, Nat.zero_lt_one, trivial⟩) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial)

/-- Kruskal–Higman WQO for unbounded-depth pair-point forests. -/
theorem nForest_wqo : WellQuasiOrdered NForestEmb := by
  haveI : IsPreorder NTree NTreeEmb :=
    { refl := GEmb.refl (fun _ => trivial)
      trans := fun _ _ _ => GEmb.trans (fun _ _ _ _ _ => trivial) }
  have hP := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    NTreeEmb (Set.partiallyWellOrderedOn_univ_iff.mpr nTree_wqo)
  intro f
  exact hP.exists_lt (f := f) (by simp)

mutual
/-- Number of vertices represented by a pair-point tree. -/
def nTreeVerts : NTree → ℕ
  | .leaf _ => 1
  | .node _ cs => 1 + nForestVerts cs + 1

/-- Number of vertices represented by a pair-point forest. -/
def nForestVerts : NForest → ℕ
  | [] => 0
  | t :: ts => nTreeVerts t + nForestVerts ts
end

theorem nTreeVerts_pos (t : NTree) : 0 < nTreeVerts t := by
  cases t <;> simp [nTreeVerts]

mutual
/-- Induced pair relation on vertex indices `0 .. nTreeVerts t - 1`. -/
def nTreePairs : NTree → ℕ → ℕ → Prop
  | .leaf _, _, _ => False
  | .node _ cs, i, j =>
      (i = 0 ∧ j = 1 + nForestVerts cs) ∨
        (0 < i ∧ i < 1 + nForestVerts cs ∧ 0 < j ∧ j < 1 + nForestVerts cs ∧
          nForestPairs cs (i - 1) (j - 1))

/-- Induced pair relation on vertex indices `0 .. nForestVerts F - 1`. -/
def nForestPairs : NForest → ℕ → ℕ → Prop
  | [], _, _ => False
  | t :: ts, i, j =>
      (i < nTreeVerts t ∧ j < nTreeVerts t ∧ nTreePairs t i j) ∨
        (nTreeVerts t ≤ i ∧ nTreeVerts t ≤ j ∧
          nForestPairs ts (i - nTreeVerts t) (j - nTreeVerts t))
end

mutual
theorem nTreePairs_lt : ∀ (t : NTree) {i j : ℕ}, nTreePairs t i j → i < j ∧ j < nTreeVerts t
  | .leaf _, _, _, h => False.elim h
  | .node _ cs, i, j, h => by
    simp only [nTreePairs, nTreeVerts] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨hi0, hi1, hj0, hj1, hcs⟩
    · omega
    · have ⟨h1, _⟩ := nForestPairs_lt cs hcs
      omega

theorem nForestPairs_lt : ∀ (F : NForest) {i j : ℕ}, nForestPairs F i j → i < j ∧ j < nForestVerts F
  | [], _, _, h => False.elim h
  | t :: ts, i, j, h => by
    simp only [nForestPairs, nForestVerts] at h ⊢
    rcases h with ⟨_, _, ht⟩ | ⟨hi, hj, hts⟩
    · have ⟨h1, h2⟩ := nTreePairs_lt t ht
      omega
    · have ⟨h1, h2⟩ := nForestPairs_lt ts hts
      omega
end

/-- A member `c ∈ cs` embeds into `cs` as a contiguous block preserving and reflecting pairs. -/
theorem mem_forest_block {c : NTree} {cs : NForest} (hc : c ∈ cs) :
    ∃ off : ℕ, off + nTreeVerts c ≤ nForestVerts cs ∧
      ∀ i j, i < nTreeVerts c → j < nTreeVerts c →
        (nTreePairs c i j ↔ nForestPairs cs (off + i) (off + j)) := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · refine ⟨0, by simp [nForestVerts], fun i j hi hj => ?_⟩
      simp only [Nat.zero_add, nForestPairs]
      constructor
      · intro h; exact Or.inl ⟨hi, hj, h⟩
      · rintro (⟨_, _, h⟩ | ⟨hbad, _, _⟩)
        · exact h
        · omega
    · obtain ⟨off, hoff, hiff⟩ := ih hmem
      refine ⟨nTreeVerts a + off, by simp only [nForestVerts]; omega, fun i j hi hj => ?_⟩
      simp only [nForestPairs]
      have ha_le1 : nTreeVerts a ≤ nTreeVerts a + off + i := by omega
      have ha_le2 : nTreeVerts a ≤ nTreeVerts a + off + j := by omega
      have hsub1 : nTreeVerts a + off + i - nTreeVerts a = off + i := by omega
      have hsub2 : nTreeVerts a + off + j - nTreeVerts a = off + j := by omega
      constructor
      · intro h
        exact Or.inr ⟨ha_le1, ha_le2, by rw [hsub1, hsub2]; exact (hiff i j hi hj).mp h⟩
      · rintro (⟨hbad, _, _⟩ | ⟨_, _, h⟩)
        · omega
        · rw [hsub1, hsub2] at h
          exact (hiff i j hi hj).mpr h

private theorem sublist_gives_map {F₁ F₂ : NForest} (hsf : List.SublistForall₂ NTreeEmb F₁ F₂)
    (hrec : ∀ t₁ ∈ F₁, ∀ t₂ ∈ F₂, NTreeEmb t₁ t₂ →
      ∃ f : ℕ → ℕ,
        (∀ i < nTreeVerts t₁, f i < nTreeVerts t₂) ∧
        (∀ i j, i < j → j < nTreeVerts t₁ → f i < f j) ∧
        (∀ i j, i < nTreeVerts t₁ → j < nTreeVerts t₁ →
          (nTreePairs t₁ i j ↔ nTreePairs t₂ (f i) (f j)))) :
    ∃ f : ℕ → ℕ,
      (∀ i < nForestVerts F₁, f i < nForestVerts F₂) ∧
      (∀ i j, i < j → j < nForestVerts F₁ → f i < f j) ∧
      (∀ i j, i < nForestVerts F₁ → j < nForestVerts F₁ →
        (nForestPairs F₁ i j ↔ nForestPairs F₂ (f i) (f j))) := by
  induction hsf with
  | nil =>
    exact ⟨id, fun _ hi => by simp [nForestVerts] at hi,
      fun _ _ _ hj => by simp [nForestVerts] at hj,
      fun _ _ hi _ => by simp [nForestVerts] at hi⟩
  | @cons a b l₁ l₂ hab _ ihf =>
    obtain ⟨fa, hba, hma, hia⟩ := hrec a (List.mem_cons_self ..) b (List.mem_cons_self ..) hab
    obtain ⟨fl, hbl, hml, hil⟩ := ihf (fun x hx y hy hxy =>
      hrec x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
    refine ⟨fun i => if i < nTreeVerts a then fa i else nTreeVerts b + fl (i - nTreeVerts a),
      ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      simp only [nForestVerts] at hi ⊢
      split_ifs with hlt
      · have := hba i hlt; omega
      · have := hbl (i - nTreeVerts a) (by omega); omega
    · intro i j hij hj
      dsimp only
      simp only [nForestVerts] at hj
      by_cases hi' : i < nTreeVerts a <;> by_cases hj' : j < nTreeVerts a <;>
        simp only [hi', hj', ↓reduceIte]
      · exact hma i j hij hj'
      · have := hba i hi'; omega
      · omega
      · have := hml (i - nTreeVerts a) (j - nTreeVerts a) (by omega) (by omega); omega
    · intro i j hi hj
      dsimp only
      simp only [nForestVerts] at hi hj
      by_cases hi' : i < nTreeVerts a <;> by_cases hj' : j < nTreeVerts a
      · rw [if_pos hi', if_pos hj']
        simp only [nForestPairs]
        have hfi := hba i hi'
        have hfj := hba j hj'
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hbad, _, _⟩)
          · exact Or.inl ⟨hfi, hfj, (hia i j hi' hj').mp h⟩
          · omega
        · rintro (⟨_, _, h⟩ | ⟨hbad, _, _⟩)
          · exact Or.inl ⟨hi', hj', (hia i j hi' hj').mpr h⟩
          · omega
      · rw [if_pos hi', if_neg hj']
        simp only [nForestPairs]
        have hfi := hba i hi'
        constructor
        · rintro (⟨_, hbad, _⟩ | ⟨hbad, _, _⟩) <;> omega
        · rintro (⟨_, hbad, _⟩ | ⟨hbad, _, _⟩) <;> omega
      · rw [if_neg hi', if_pos hj']
        simp only [nForestPairs]
        have hfj := hba j hj'
        constructor
        · rintro (⟨hbad, _, _⟩ | ⟨_, hbad, _⟩) <;> omega
        · rintro (⟨hbad, _, _⟩ | ⟨_, hbad, _⟩) <;> omega
      · rw [if_neg hi', if_neg hj']
        simp only [nForestPairs]
        have hsub1 : nTreeVerts b + fl (i - nTreeVerts a) - nTreeVerts b = fl (i - nTreeVerts a) := by omega
        have hsub2 : nTreeVerts b + fl (j - nTreeVerts a) - nTreeVerts b = fl (j - nTreeVerts a) := by omega
        constructor
        · rintro (⟨hbad, _, _⟩ | ⟨_, _, h⟩)
          · omega
          · right
            refine ⟨by omega, by omega, ?_⟩
            rw [hsub1, hsub2]
            exact (hil (i - nTreeVerts a) (j - nTreeVerts a) (by omega) (by omega)).mp h
        · rintro (⟨hbad, _, _⟩ | ⟨_, _, h⟩)
          · omega
          · right
            refine ⟨by omega, by omega, ?_⟩
            rw [hsub1, hsub2] at h
            exact (hil (i - nTreeVerts a) (j - nTreeVerts a) (by omega) (by omega)).mpr h
  | @cons_right b l₁ l₂ _ ihf =>
    obtain ⟨fl, hbl, hml, hil⟩ := ihf (fun x hx y hy hxy =>
      hrec x hx y (List.mem_cons_of_mem _ hy) hxy)
    refine ⟨fun i => nTreeVerts b + fl i, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      simp only [nForestVerts]
      have := hbl i hi; omega
    · intro i j hij hj
      dsimp only
      have := hml i j hij hj; omega
    · intro i j hi hj
      dsimp only
      simp only [nForestPairs]
      have hsub1 : nTreeVerts b + fl i - nTreeVerts b = fl i := by omega
      have hsub2 : nTreeVerts b + fl j - nTreeVerts b = fl j := by omega
      constructor
      · intro h
        right
        refine ⟨by omega, by omega, ?_⟩
        rw [hsub1, hsub2]
        exact (hil i j hi hj).mp h
      · rintro (⟨hbad, _, _⟩ | ⟨_, _, h⟩)
        · omega
        · rw [hsub1, hsub2] at h
          exact (hil i j hi hj).mpr h

/-- Every Kruskal tree embedding `NTreeEmb t₁ t₂` induces a strictly monotone vertex map
preserving AND reflecting `nTreePairs`. -/
theorem nTreeEmb_gives_map {t₁ t₂ : NTree} (h : NTreeEmb t₁ t₂) :
    ∃ f : ℕ → ℕ,
      (∀ i < nTreeVerts t₁, f i < nTreeVerts t₂) ∧
      (∀ i j, i < j → j < nTreeVerts t₁ → f i < f j) ∧
      (∀ i j, i < nTreeVerts t₁ → j < nTreeVerts t₁ →
        (nTreePairs t₁ i j ↔ nTreePairs t₂ (f i) (f j))) := by
  cases h with
  | leaf _ =>
    refine ⟨id, fun i hi => hi, fun i j hij _ => hij, fun i j hi hj => by simp [nTreePairs]⟩
  | @diveLeaf q l cs c hc hsub =>
    have hsz : sizeOf c < sizeOf (GTree.node l cs) := by
      have := List.sizeOf_lt_of_mem hc
      simp only [GTree.node.sizeOf_spec]
      omega
    obtain ⟨f, hbd, _, _⟩ := nTreeEmb_gives_map hsub
    obtain ⟨off, hoff, _⟩ := mem_forest_block hc
    refine ⟨fun _ => 1 + off + f 0, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      simp only [nTreeVerts] at hi ⊢
      have hf0 := hbd 0 (by simp [nTreeVerts])
      omega
    · intro i j hij hj
      simp only [nTreeVerts] at hj
      omega
    · intro i j hi hj
      dsimp only
      simp only [nTreeVerts] at hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      constructor
      · intro hfalse; exact False.elim hfalse
      · intro hpair
        have ⟨hlt, _⟩ := nTreePairs_lt _ hpair
        omega
  | @diveNode l₁ l₂ cs₁ cs₂ c hle hc hsub =>
    have hsz : sizeOf c < sizeOf (GTree.node l₂ cs₂) := by
      have := List.sizeOf_lt_of_mem hc
      simp only [GTree.node.sizeOf_spec]
      omega
    obtain ⟨f, hbd, hmono, hiff⟩ := nTreeEmb_gives_map hsub
    obtain ⟨off, hoff, hblk⟩ := mem_forest_block hc
    refine ⟨fun i => 1 + off + f i, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      simp only [nTreeVerts] at hi ⊢
      have := hbd i hi
      omega
    · intro i j hij hj
      dsimp only
      have := hmono i j hij hj
      omega
    · intro i j hi hj
      dsimp only
      have hfi := hbd i hi
      have hfj := hbd j hj
      simp only [nTreePairs]
      constructor
      · intro hp
        right
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        have hs1 : 1 + off + f i - 1 = off + f i := by omega
        have hs2 : 1 + off + f j - 1 = off + f j := by omega
        rw [hs1, hs2]
        exact (hblk (f i) (f j) hfi hfj).mp ((hiff i j hi hj).mp hp)
      · rintro (⟨h0, _⟩ | ⟨_, _, _, _, hp⟩)
        · omega
        · have hs1 : 1 + off + f i - 1 = off + f i := by omega
          have hs2 : 1 + off + f j - 1 = off + f j := by omega
          rw [hs1, hs2] at hp
          exact (hiff i j hi hj).mpr ((hblk (f i) (f j) hfi hfj).mpr hp)
  | @matchNode l cs₁ cs₂ hsub =>
    obtain ⟨fcs, hbcs, hmcs, hics⟩ := sublist_gives_map hsub (fun x _ y hy hxy => by
      have hsz : sizeOf y < sizeOf (GTree.node l cs₂) := by
        have := List.sizeOf_lt_of_mem hy
        simp only [GTree.node.sizeOf_spec]
        omega
      exact nTreeEmb_gives_map hxy)
    refine ⟨fun i =>
      if i = 0 then 0
      else if i = 1 + nForestVerts cs₁ then 1 + nForestVerts cs₂
      else 1 + fcs (i - 1), ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      simp only [nTreeVerts] at hi ⊢
      split_ifs with h0 h1
      · omega
      · omega
      · have := hbcs (i - 1) (by omega); omega
    · intro i j hij hj
      dsimp only
      simp only [nTreeVerts] at hj
      split_ifs with hi0 hj0 hj1 hi1 hj1'
      · omega
      · omega
      · have := hbcs (j - 1) (by omega); omega
      · omega
      · omega
      · omega
      · omega
      · have := hbcs (i - 1) (by omega); omega
      · have := hmcs (i - 1) (j - 1) (by omega) (by omega); omega
    · intro i j hi hj
      dsimp only
      simp only [nTreeVerts] at hi hj
      simp only [nTreePairs]
      split_ifs with hi0 hj0 hj1 hi1 hj1'
      · omega
      · constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · have hfj := hbcs (j - 1) (by omega)
        constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · have hfj := hbcs (j - 1) (by omega)
        constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · have hfi := hbcs (i - 1) (by omega)
        constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · have hfi := hbcs (i - 1) (by omega)
        constructor <;> intro h <;> rcases h with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
      · have hfi := hbcs (i - 1) (by omega)
        have hfj := hbcs (j - 1) (by omega)
        have hs1 : 1 + fcs (i - 1) - 1 = fcs (i - 1) := by omega
        have hs2 : 1 + fcs (j - 1) - 1 = fcs (j - 1) := by omega
        constructor
        · rintro (⟨hbad, _⟩ | ⟨_, _, _, _, hp⟩)
          · omega
          · right
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            rw [hs1, hs2]
            exact (hics (i - 1) (j - 1) (by omega) (by omega)).mp hp
        · rintro (⟨hbad, _⟩ | ⟨_, _, _, _, hp⟩)
          · omega
          · right
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            rw [hs1, hs2] at hp
            exact (hics (i - 1) (j - 1) (by omega) (by omega)).mpr hp
termination_by sizeOf t₂

/-- Every forest embedding `NForestEmb F₁ F₂` induces a strictly monotone vertex map preserving
AND reflecting `nForestPairs`. -/
theorem nForestEmb_gives_map {F₁ F₂ : NForest} (h : NForestEmb F₁ F₂) :
    ∃ f : ℕ → ℕ,
      (∀ i < nForestVerts F₁, f i < nForestVerts F₂) ∧
      (∀ i j, i < j → j < nForestVerts F₁ → f i < f j) ∧
      (∀ i j, i < nForestVerts F₁ → j < nForestVerts F₁ →
        (nForestPairs F₁ i j ↔ nForestPairs F₂ (f i) (f j))) :=
  sublist_gives_map h (fun _ _ _ _ hxy => nTreeEmb_gives_map hxy)

/-- A strictly laminar, endpoint-disjoint pair relation on `ℕ` (e.g. `PairAtSomeScale` pulled
back along any strictly monotone sequence of ordinals). -/
structure LaminarRel (P : ℕ → ℕ → Prop) : Prop where
  lt : ∀ {a c}, P a c → a < c
  laminar : ∀ {a₁ c₁ a₂ c₂}, P a₁ c₁ → P a₂ c₂ →
    (a₁ = a₂ ∧ c₁ = c₂) ∨ c₁ < a₂ ∨ c₂ < a₁ ∨ (a₁ < a₂ ∧ c₂ < c₁) ∨ (a₂ < a₁ ∧ c₁ < c₂)

/-- Every finite interval `[lo, lo + len)` equipped with a `LaminarRel P` parses into an
`NForest` with `nForestVerts F = len` and identical pair relation! -/
theorem parseLaminar_exists {P : ℕ → ℕ → Prop} (hP : LaminarRel P) :
    ∀ (len lo : ℕ), ∃ F : NForest,
      nForestVerts F = len ∧
      ∀ i j, i < len → j < len → (nForestPairs F i j ↔ P (lo + i) (lo + j)) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo
    rcases eq_or_ne len 0 with rfl | hpos
    · exact ⟨[], rfl, fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
    by_cases hmatch : ∃ c, 0 < c ∧ c < len ∧ P lo (lo + c)
    · obtain ⟨c, hc0, hclen, hPloc⟩ := hmatch
      obtain ⟨F_in, hvin, hpin⟩ := ih (c - 1) (by omega) (lo + 1)
      obtain ⟨F_rest, hvrest, hprest⟩ := ih (len - (c + 1)) (by omega) (lo + c + 1)
      refine ⟨.node 0 F_in :: F_rest, ?_, ?_⟩
      · simp only [nForestVerts, nTreeVerts, hvin, hvrest]; omega
      · intro i j hi hj
        simp only [nForestPairs, nTreePairs, nTreeVerts, hvin]
        have hnode_v : 1 + (c - 1) + 1 = c + 1 := by omega
        have h1_v : 1 + (c - 1) = c := by omega
        rw [hnode_v, h1_v]
        constructor
        · rintro (⟨_, _, (⟨rfl, rfl⟩ | ⟨hi0, hic, hj0, hjc, hin⟩)⟩ | ⟨hic, hjc, hrest⟩)
          · simpa using hPloc
          · have h1 := (hpin (i - 1) (j - 1) (by omega) (by omega)).mp hin
            have heq1 : lo + 1 + (i - 1) = lo + i := by omega
            have heq2 : lo + 1 + (j - 1) = lo + j := by omega
            rwa [heq1, heq2] at h1
          · have h1 := (hprest (i - (c + 1)) (j - (c + 1)) (by omega) (by omega)).mp hrest
            have heq1 : lo + c + 1 + (i - (c + 1)) = lo + i := by omega
            have heq2 : lo + c + 1 + (j - (c + 1)) = lo + j := by omega
            rwa [heq1, heq2] at h1
        · intro hPij
          have hij : i < j := by have := hP.lt hPij; omega
          rcases hP.laminar hPloc hPij with ⟨h1, h2⟩ | h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
          · right
            refine ⟨by omega, by omega, ?_⟩
            apply (hprest (i - (c + 1)) (j - (c + 1)) (by omega) (by omega)).mpr
            have heq1 : lo + c + 1 + (i - (c + 1)) = lo + i := by omega
            have heq2 : lo + c + 1 + (j - (c + 1)) = lo + j := by omega
            rwa [heq1, heq2]
          · omega
          · left
            refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega, by omega, ?_⟩⟩
            apply (hpin (i - 1) (j - 1) (by omega) (by omega)).mpr
            have heq1 : lo + 1 + (i - 1) = lo + i := by omega
            have heq2 : lo + 1 + (j - 1) = lo + j := by omega
            rwa [heq1, heq2]
          · omega
    · push Not at hmatch
      obtain ⟨F_rest, hvrest, hprest⟩ := ih (len - 1) (by omega) (lo + 1)
      refine ⟨.leaf () :: F_rest, ?_, ?_⟩
      · simp only [nForestVerts, nTreeVerts, hvrest]; omega
      · intro i j hi hj
        simp only [nForestPairs, nTreePairs, nTreeVerts]
        constructor
        · rintro (⟨_, _, hfalse⟩ | ⟨hi1, hj1, hrest⟩)
          · exact False.elim hfalse
          · have h1 := (hprest (i - 1) (j - 1) (by omega) (by omega)).mp hrest
            have heq1 : lo + 1 + (i - 1) = lo + i := by omega
            have heq2 : lo + 1 + (j - 1) = lo + j := by omega
            rwa [heq1, heq2] at h1
        · intro hPij
          have hij : i < j := by have := hP.lt hPij; omega
          have hi0 : i ≠ 0 := by
            rintro rfl
            exact hmatch j (by omega) hj (by simpa using hPij)
          right
          refine ⟨by omega, by omega, ?_⟩
          apply (hprest (i - 1) (j - 1) (by omega) (by omega)).mpr
          have heq1 : lo + 1 + (i - 1) = lo + i := by omega
          have heq2 : lo + 1 + (j - 1) = lo + j := by omega
          rwa [heq1, heq2]


/-! ### 4. All-finite-scales WQO and exact finite-age completeness below `C = ω^(ω²)` -/

/-- Any finite native chart strictly below `C = ω^(ω²)`. -/
abbrev FiniteStrictChart := Σ n : ℕ, StrictChart limit n

/-- Exact induced covering between finite native charts strictly below `C = ω^(ω²)`. -/
def StrictNativeCover (X Y : FiniteStrictChart) : Prop := StrictCover X.2 Y.2

/-- Pulling `PairAtSomeScale` back along any strictly monotone ordinal map gives a `LaminarRel`. -/
theorem laminar_of_strictMono {n : ℕ} (pts : Fin n → O) (hinc : StrictMono pts) :
    LaminarRel (fun i j => ∃ hi : i < n, ∃ hj : j < n,
      PairAtSomeScale (pts ⟨i, hi⟩) (pts ⟨j, hj⟩)) where
  lt := by
    rintro a c ⟨ha, hc, hp⟩
    exact hinc.lt_iff_lt.mp (pairAtSomeScale_lt hp)
  laminar := by
    rintro a₁ c₁ a₂ c₂ ⟨ha₁, hc₁, hp₁⟩ ⟨ha₂, hc₂, hp₂⟩
    rcases pairAtSomeScale_laminar hp₁ hp₂ with
      ⟨h1, h2⟩ | h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨congrArg Fin.val (hinc.injective h1), congrArg Fin.val (hinc.injective h2)⟩
    · right; left; exact hinc.lt_iff_lt.mp h1
    · right; right; left; exact hinc.lt_iff_lt.mp h1
    · right; right; right; left
      exact ⟨hinc.lt_iff_lt.mp h1, hinc.lt_iff_lt.mp h2⟩
    · right; right; right; right
      exact ⟨hinc.lt_iff_lt.mp h1, hinc.lt_iff_lt.mp h2⟩

/-- **All-finite-scales native WQO**: ALL finite native diagrams strictly below `C = ω^(ω²)`
(of arbitrary unbounded nesting depth across all finite scales `h : ℕ`) are well-quasi-ordered
under exact induced covering `StrictNativeCover`. -/
theorem native_allFiniteScales_wqo : WellQuasiOrdered StrictNativeCover := by
  intro seq
  have hparse : ∀ k : ℕ, ∃ F : NForest,
      nForestVerts F = (seq k).1 ∧
      ∀ i j, (hi : i < (seq k).1) → (hj : j < (seq k).1) →
        (nForestPairs F i j ↔ PairAtSomeScale ((seq k).2.points ⟨i, hi⟩) ((seq k).2.points ⟨j, hj⟩)) := by
    intro k
    obtain ⟨F, hv, hp⟩ := parseLaminar_exists
      (laminar_of_strictMono (seq k).2.points (seq k).2.inc) (seq k).1 0
    refine ⟨F, hv, fun i j hi hj => ?_⟩
    have h0 := hp i j hi hj
    simp only [Nat.zero_add] at h0
    rw [h0]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hi, hj, h⟩⟩
  choose F hFv hFp using hparse
  obtain ⟨i, j, hij, hemb⟩ := nForest_wqo F
  obtain ⟨f, hbd, hmono, hiff⟩ := nForestEmb_gives_map hemb
  refine ⟨i, j, hij, ?_⟩
  let g : Fin (seq i).1 → Fin (seq j).1 := fun x =>
    ⟨f x.1, by rw [← hFv j]; exact hbd x.1 (by rw [hFv i]; exact x.2)⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    exact hmono a.1 b.1 hab (by rw [hFv i]; exact b.2)
  apply strictCover_of_pair_iff (seq i).2 (seq j).2 g hg_mono
  intro a c
  have ha : a.1 < (seq i).1 := a.2
  have hc : c.1 < (seq i).1 := c.2
  have hfa : f a.1 < (seq j).1 := (g a).2
  have hfc : f c.1 < (seq j).1 := (g c).2
  rw [← hFp i a.1 c.1 ha hc, ← hFp j (f a.1) (f c.1) hfa hfc]
  exact hiff a.1 c.1 (by rw [hFv i]; exact ha) (by rw [hFv i]; exact hc)

/-! #### Exact finite-age completeness below `C = ω^(ω²)` -/

mutual
/-- Nesting height of an `NTree` (number of nested `.node` levels). -/
def nTreeHeight : NTree → ℕ
  | .leaf _ => 0
  | .node _ cs => nForestHeight cs + 1

/-- Maximum nesting height of an `NForest`. -/
def nForestHeight : NForest → ℕ
  | [] => 0
  | t :: ts => max (nTreeHeight t) (nForestHeight ts)
end

private theorem pairAtSomeScale_unique_right {a c₁ c₂ : O}
    (h₁ : PairAtSomeScale a c₁) (h₂ : PairAtSomeScale a c₂) : c₁ = c₂ := by
  rcases pairAtSomeScale_laminar h₁ h₂ with ⟨_, heq⟩ | h | h | ⟨h, _⟩ | ⟨h, _⟩
  · exact heq
  · exact absurd (pairAtSomeScale_lt h₁) (not_lt.mpr h.le)
  · exact absurd (pairAtSomeScale_lt h₂) (not_lt.mpr h.le)
  · exact absurd rfl h.ne
  · exact absurd rfl h.ne

private theorem pairAtSomeScale_disjoint_ends {a b c : O}
    (h₁ : PairAtSomeScale a b) (h₂ : PairAtSomeScale b c) : False := by
  rcases pairAtSomeScale_laminar h₁ h₂ with ⟨h1, _⟩ | h | h | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h1 (pairAtSomeScale_lt h₁).ne
  · exact absurd rfl h.ne
  · exact (pairAtSomeScale_lt h₁).not_ge ((pairAtSomeScale_lt h₂).le.trans h.le)
  · exact (pairAtSomeScale_lt h₂).not_ge h2.le
  · exact (pairAtSomeScale_lt h₁).not_ge h1.le

private theorem low_isLimit (h : ℕ) (α : O) : IsSuccLimit (low h α) := by
  unfold low
  exact isSuccLimit_mul_left (width_limit h)
    ((zero_lt_one : (0 : O) < 1).trans_le (le_add_of_nonneg_left zero_le))

private theorem high_isLimit (h : ℕ) (α : O) : IsSuccLimit (high h α) := by
  unfold high
  exact isSuccLimit_mul_left (width_limit h)
    ((by norm_num : (0 : O) < 2).trans_le (le_add_of_nonneg_left zero_le))

private theorem width_succ_eq (h : ℕ) : width (h + 1) = width h * rho := by
  have := width_product h 0
  simp [width] at this ⊢

private theorem nat_lt_rho (n : ℕ) : (n : O) < rho :=
  (natCast_lt_omega0 n).trans (lt_of_lt_of_le (by
    have h1 : (1 : O) < ω := by simp
    have : (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
    rw [this]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr h1) le_rfl)

private theorem two_mul_rho_eq : (2 : O) * rho = rho := WaveGeometry.two_mul_rho

private theorem two_mul_width (m : ℕ) : 2 * width m = width m := by
  induction m with
  | zero => simpa [width] using two_mul_rho_eq
  | succ m ih => rw [width_succ_eq, ← mul_assoc, ih]

private theorem two_lt_width (m : ℕ) : (2 : O) < width m :=
  (nat_lt_rho 2).trans_le (by
    have h1 : rho = rho ^ (1 : O) := (opow_one rho).symm
    rw [h1, width]
    exact opow_le_opow_right WaveGeometry.rho_pos (by exact_mod_cast Nat.succ_pos m))

private theorem low_succ_lt_high_eq (h : ℕ) (α : O) :
    low h α < low h α + 1 ∧ low h α + 1 < high h α := by
  constructor
  · exact lt_add_of_pos_right _ zero_lt_one
  · unfold low high
    have h1 : (1 : O) < width h := (by norm_num : (1 : O) < 2).trans (two_lt_width h)
    have hadd : width h * (2 * α + 2) = width h * (2 * α + 1) + width h := by
      rw [show (2 * α + 2 : O) = (2 * α + 1) + 1 by rw [add_assoc]; norm_num,
        mul_add, mul_one]
    rw [hadd]
    exact (add_lt_add_iff_left _).mpr h1

private theorem two_mul_rho_mul (x : O) : 2 * (rho * x) = rho * x := by
  rw [← mul_assoc, two_mul_rho_eq]

private theorem high_lt_limit_of_lt_width {h m : ℕ} {α : O} (hα : α < width m) :
    high h α < limit := by
  have h2α : 2 * α < width m := by
    calc 2 * α < 2 * width m := mul_lt_mul_of_pos_left hα (by norm_num)
      _ = width m := two_mul_width m
  have h2α2 : 2 * α + 2 < width (m + 1) := by
    have hlt1 : 2 * α + 2 < width m + width m :=
      ((add_lt_add_iff_left _).mpr (two_lt_width m)).trans_le (add_le_add h2α.le le_rfl)
    have hadd2 : width m + width m = width m * 2 := by
      rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    rw [hadd2] at hlt1
    rw [width_succ_eq]
    exact hlt1.trans (mul_lt_mul_of_pos_left (nat_lt_rho 2) (width_pos m))
  calc high h α = width h * (2 * α + 2) := rfl
    _ < width h * width (m + 1) := mul_lt_mul_of_pos_left h2α2 (width_pos h)
    _ = width (h + (m + 1) + 1) := (width_product h (m + 1)).symm
    _ < limit := width_lt_limit _

/-- Place a tree `t : NTree` of height `≤ h` into `[low h α, high h α]` so that:
* `.leaf ()` is placed at the successor ordinal `low h α + 1` (never a `PairAtSomeScale` endpoint);
* `.node _ cs` is placed at `low h α` and `high h α` with children `cs` placed recursively
  at scale `h - 1` inside `(low h α, high h α)`. -/
private theorem placeTree_exists : ∀ (h : ℕ) (t : NTree) (α : O),
    nTreeHeight t ≤ h →
    ∃ pts : ℕ → O,
      (∀ i < nTreeVerts t, low h α ≤ pts i ∧ pts i ≤ high h α) ∧
      (∀ i j, i < j → j < nTreeVerts t → pts i < pts j) ∧
      (∀ i j, nTreePairs t i j → PairAtSomeScale (pts i) (pts j)) ∧
      (∀ i < nTreeVerts t,
        (∃ j < nTreeVerts t, nTreePairs t i j ∧ PairAtSomeScale (pts i) (pts j)) ∨
        (∃ j < nTreeVerts t, nTreePairs t j i ∧ PairAtSomeScale (pts j) (pts i)) ∨
        (∃ x : O, pts i = x + 1)) := by
  intro h
  induction h with
  | zero =>
    intro t α ht
    cases t with
    | leaf _ =>
      refine ⟨fun _ => low 0 α + 1, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have ⟨h1, h2⟩ := low_succ_lt_high_eq 0 α
        exact ⟨h1.le, h2.le⟩
      · intro i j hij hj; simp [nTreeVerts] at hj; omega
      · intro _ _ hp; exact False.elim hp
      · intro i _; exact Or.inr (Or.inr ⟨low 0 α, rfl⟩)
    | node _ cs =>
      simp [nTreeHeight] at ht
  | succ h ih =>
    intro t α ht
    cases t with
    | leaf _ =>
      refine ⟨fun _ => low (h + 1) α + 1, ?_, ?_, ?_, ?_⟩
      · intro i _
        have ⟨h1, h2⟩ := low_succ_lt_high_eq (h + 1) α
        exact ⟨h1.le, h2.le⟩
      · intro i j hij hj; simp [nTreeVerts] at hj; omega
      · intro _ _ hp; exact False.elim hp
      · intro i _; exact Or.inr (Or.inr ⟨low (h + 1) α, rfl⟩)
    | node _ cs =>
      simp only [nTreeHeight, Nat.add_le_add_iff_right] at ht
      -- Place any forest `F` of height ≤ h at `(h, β + j)` for consecutive `j : ℕ`.
      have hplaceF : ∀ (F : NForest) (β : O), nForestHeight F ≤ h →
          ∃ pts : ℕ → O,
            (∀ i < nForestVerts F, low h β ≤ pts i ∧ pts i < width h * (2 * β + 2 * (F.length : O) + 1)) ∧
            (∀ i j, i < j → j < nForestVerts F → pts i < pts j) ∧
            (∀ i j, nForestPairs F i j → PairAtSomeScale (pts i) (pts j)) ∧
            (∀ i < nForestVerts F,
              (∃ j < nForestVerts F, nForestPairs F i j ∧ PairAtSomeScale (pts i) (pts j)) ∨
              (∃ j < nForestVerts F, nForestPairs F j i ∧ PairAtSomeScale (pts j) (pts i)) ∨
              (∃ x : O, pts i = x + 1)) := by
        intro F
        induction F with
        | nil =>
          intro β _
          refine ⟨fun _ => 0, fun _ hi => by simp [nForestVerts] at hi,
            fun _ _ _ hj => by simp [nForestVerts] at hj,
            fun _ _ hp => False.elim hp,
            fun _ hi => by simp [nForestVerts] at hi⟩
        | cons a as iha =>
          intro β hF
          simp only [nForestHeight, Nat.max_le] at hF
          obtain ⟨pa, hba, hma, hfa, hpa⟩ := ih a β hF.1
          obtain ⟨pas, hbas, hmas, hfas, hpas⟩ := iha (β + 1) hF.2
          have hgap : high h β < low h (β + 1) := by
            unfold high low
            apply mul_lt_mul_of_pos_left _ (width_pos h)
            rw [mul_add, mul_one, add_assoc]
            exact (add_lt_add_iff_left _).mpr (by norm_num : (2 : O) < 2 + 1)
          have hbound_a : high h β < width h * (2 * β + 2 * ((a :: as).length : O) + 1) := by
            unfold high
            apply mul_lt_mul_of_pos_left _ (width_pos h)
            simp only [List.length_cons, Nat.cast_succ, mul_add, mul_one]
            have hge : (2 : O) < 2 * (as.length : O) + 2 + 1 := by
              calc (2 : O) < 2 + 1 := by norm_num
                _ ≤ 2 * (as.length : O) + 2 + 1 :=
                  add_le_add (le_add_of_nonneg_left zero_le) le_rfl
            rw [add_assoc]
            exact (add_lt_add_iff_left _).mpr hge
          have hbound_as :
              width h * (2 * (β + 1) + 2 * (as.length : O) + 1) =
                width h * (2 * β + 2 * ((a :: as).length : O) + 1) := by
            congr 1
            simp only [List.length_cons, Nat.cast_succ, mul_add, mul_one]
            have hcomm : (2 : O) + 2 * (as.length : O) = 2 * (as.length : O) + 2 := by
              have : (2 : O) + 2 * (as.length : O) = ((2 + 2 * as.length : ℕ) : O) := by
                push_cast; rfl
              have h2 : 2 * (as.length : O) + 2 = ((2 * as.length + 2 : ℕ) : O) := by
                push_cast; rfl
              rw [this, h2, Nat.add_comm]
            rw [add_assoc (2 * β) 2 _, hcomm, ← add_assoc]
          refine ⟨fun i => if i < nTreeVerts a then pa i else pas (i - nTreeVerts a),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            dsimp only
            simp only [nForestVerts] at hi
            by_cases hi' : i < nTreeVerts a
            · simp only [hi', ↓reduceIte]
              exact ⟨(hba i hi').1, (hba i hi').2.trans_lt hbound_a⟩
            · simp only [hi', ↓reduceIte]
              have ⟨h1, h2⟩ := hbas (i - nTreeVerts a) (by omega)
              exact ⟨(low_lt_high h β).le.trans (hgap.le.trans h1), hbound_as ▸ h2⟩
          · intro i j hij hj
            dsimp only
            simp only [nForestVerts] at hj
            by_cases hi' : i < nTreeVerts a <;> by_cases hj' : j < nTreeVerts a <;>
              simp only [hi', hj', ↓reduceIte]
            · exact hma i j hij hj'
            · exact (hba i hi').2.trans_lt (hgap.trans_le (hbas (j - nTreeVerts a) (by omega)).1)
            · omega
            · exact hmas (i - nTreeVerts a) (j - nTreeVerts a) (by omega) (by omega)
          · intro i j hp
            dsimp only
            rcases hp with ⟨hi', hj', hnp⟩ | ⟨hi', hj', hnp⟩
            · simp only [hi', hj', ↓reduceIte]
              exact hfa i j hnp
            · have hni : ¬ (i < nTreeVerts a) := by omega
              have hnj : ¬ (j < nTreeVerts a) := by omega
              simp only [hni, hnj, ↓reduceIte]
              exact hfas _ _ hnp
          · intro i hi
            dsimp only
            simp only [nForestVerts] at hi
            by_cases hi' : i < nTreeVerts a
            · simp only [hi', ↓reduceIte]
              rcases hpa i hi' with ⟨j, hj, hnp, hp⟩ | ⟨j, hj, hnp, hp⟩ | hx
              · left
                refine ⟨j, by simp [nForestVerts]; omega, ?_, ?_⟩
                · exact Or.inl ⟨hi', hj, hnp⟩
                · simp only [hj, ↓reduceIte]; exact hp
              · right; left
                refine ⟨j, by simp [nForestVerts]; omega, ?_, ?_⟩
                · exact Or.inl ⟨hj, hi', hnp⟩
                · simp only [hj, ↓reduceIte]; exact hp
              · exact Or.inr (Or.inr hx)
            · simp only [hi', ↓reduceIte]
              rcases hpas (i - nTreeVerts a) (by omega) with ⟨j, hj, hnp, hp⟩ | ⟨j, hj, hnp, hp⟩ | hx
              · left
                have hjn : ¬ (nTreeVerts a + j < nTreeVerts a) := by omega
                have hsub : nTreeVerts a + j - nTreeVerts a = j := by omega
                refine ⟨nTreeVerts a + j, by simp [nForestVerts]; omega, ?_, ?_⟩
                · exact Or.inr ⟨by omega, by omega, by rwa [hsub]⟩
                · simp only [hjn, ↓reduceIte, hsub]; exact hp
              · right; left
                have hjn : ¬ (nTreeVerts a + j < nTreeVerts a) := by omega
                have hsub : nTreeVerts a + j - nTreeVerts a = j := by omega
                refine ⟨nTreeVerts a + j, by simp [nForestVerts]; omega, ?_, ?_⟩
                · exact Or.inr ⟨by omega, by omega, by rwa [hsub]⟩
                · simp only [hjn, ↓reduceIte, hsub]; exact hp
              · exact Or.inr (Or.inr hx)
      let β : O := rho * (2 * α + 1)
      obtain ⟨pcs, hbcs, hmcs, hfcs, hpcs⟩ := hplaceF cs β ht
      have hlow_lt : low (h + 1) α < low h β := by
        unfold low
        rw [width_succ_eq, mul_assoc]
        apply mul_lt_mul_of_pos_left _ (width_pos h)
        change β < 2 * β + 1
        rw [two_mul_rho_mul]
        exact lt_add_of_pos_right β zero_lt_one
      have hupper_lt : width h * (2 * β + 2 * (cs.length : O) + 1) < high (h + 1) α := by
        unfold high
        rw [width_succ_eq, mul_assoc]
        apply mul_lt_mul_of_pos_left _ (width_pos h)
        have h2β : 2 * β = rho * (2 * α + 1) := two_mul_rho_mul (2 * α + 1)
        rw [h2β]
        have hfin : (2 * (cs.length : O) + 1) < rho := by
          have : 2 * (cs.length : O) + 1 = ((2 * cs.length + 1 : ℕ) : O) := by push_cast; rfl
          rw [this]
          exact nat_lt_rho (2 * cs.length + 1)
        have hrhs : rho * (2 * α + 2) = rho * (2 * α + 1) + rho := by
          rw [show (2 * α + 2 : O) = (2 * α + 1) + 1 by rw [add_assoc]; norm_num,
            mul_add, mul_one]
        rw [hrhs, add_assoc]
        exact (add_lt_add_iff_left _).mpr hfin
      refine ⟨fun i =>
        if i = 0 then low (h + 1) α
        else if i = 1 + nForestVerts cs then high (h + 1) α
        else pcs (i - 1), ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only
        simp only [nTreeVerts] at hi
        by_cases h0 : i = 0
        · rw [if_pos h0]; exact ⟨le_rfl, (low_lt_high (h + 1) α).le⟩
        · by_cases h1 : i = 1 + nForestVerts cs
          · rw [if_neg h0, if_pos h1]; exact ⟨(low_lt_high (h + 1) α).le, le_rfl⟩
          · rw [if_neg h0, if_neg h1]
            have ⟨h1', h2'⟩ := hbcs (i - 1) (by omega)
            exact ⟨(hlow_lt.trans_le h1').le, (h2'.trans hupper_lt).le⟩
      · intro i j hij hj
        dsimp only
        simp only [nTreeVerts] at hj
        by_cases hi0 : i = 0
        · rw [if_pos hi0]
          have hj0 : j ≠ 0 := by omega
          by_cases hj1 : j = 1 + nForestVerts cs
          · rw [if_neg hj0, if_pos hj1]; exact low_lt_high (h + 1) α
          · rw [if_neg hj0, if_neg hj1]
            exact hlow_lt.trans_le (hbcs (j - 1) (by omega)).1
        · by_cases hi1 : i = 1 + nForestVerts cs
          · omega
          · rw [if_neg hi0, if_neg hi1]
            have hj0 : j ≠ 0 := by omega
            by_cases hj1 : j = 1 + nForestVerts cs
            · rw [if_neg hj0, if_pos hj1]
              exact (hbcs (i - 1) (by omega)).2.trans hupper_lt
            · rw [if_neg hj0, if_neg hj1]
              exact hmcs (i - 1) (j - 1) (by omega) (by omega)
      · intro i j hp
        dsimp only
        rcases hp with ⟨rfl, rfl⟩ | ⟨hi0, hi1, hj0, hj1, hfp⟩
        · have hne : 1 + nForestVerts cs ≠ 0 := by omega
          simp only [↓reduceIte, hne]
          exact ⟨h + 1, α, rfl, rfl⟩
        · have hni0 : i ≠ 0 := by omega
          have hni1 : i ≠ 1 + nForestVerts cs := by omega
          have hnj0 : j ≠ 0 := by omega
          have hnj1 : j ≠ 1 + nForestVerts cs := by omega
          simp only [hni0, hni1, hnj0, hnj1, ↓reduceIte]
          exact hfcs (i - 1) (j - 1) hfp
      · intro i hi
        dsimp only
        simp only [nTreeVerts] at hi
        by_cases h0 : i = 0
        · subst h0
          simp only [↓reduceIte]
          left
          refine ⟨1 + nForestVerts cs, by simp [nTreeVerts], ?_, ?_⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · have hne : 1 + nForestVerts cs ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            exact ⟨h + 1, α, rfl, rfl⟩
        · by_cases h1 : i = 1 + nForestVerts cs
          · subst h1
            simp only [h0, ↓reduceIte]
            right; left
            refine ⟨0, by simp [nTreeVerts], ?_, ?_⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · simp only [↓reduceIte]
              exact ⟨h + 1, α, rfl, rfl⟩
          · simp only [h0, h1, ↓reduceIte]
            rcases hpcs (i - 1) (by omega) with ⟨j, hj, hnp, hp⟩ | ⟨j, hj, hnp, hp⟩ | hx
            · left
              have hj0 : j + 1 ≠ 0 := by omega
              have hj1 : j + 1 ≠ 1 + nForestVerts cs := by omega
              have hsub : j + 1 - 1 = j := by omega
              refine ⟨j + 1, by simp [nTreeVerts]; omega, ?_, ?_⟩
              · exact Or.inr ⟨by omega, by omega, by omega, by omega, by rwa [hsub]⟩
              · simp only [hj0, hj1, ↓reduceIte, hsub]; exact hp
            · right; left
              have hj0 : j + 1 ≠ 0 := by omega
              have hj1 : j + 1 ≠ 1 + nForestVerts cs := by omega
              have hsub : j + 1 - 1 = j := by omega
              refine ⟨j + 1, by simp [nTreeVerts]; omega, ?_, ?_⟩
              · exact Or.inr ⟨by omega, by omega, by omega, by omega, by rwa [hsub]⟩
              · simp only [hj0, hj1, ↓reduceIte, hsub]; exact hp
            · exact Or.inr (Or.inr hx)

/-- **Exact finite-age completeness below `C = ω^(ω²)`**: EVERY finite ordered pair-point forest
`F : NForest` (of arbitrary nesting depth) is realized by an actual finite native chart
`A : StrictChart limit (nForestVerts F)` whose `PairAtSomeScale` relation coincides identically
with `nForestPairs F`. -/
theorem forest_realizable_below_limit (F : NForest) :
    ∃ A : StrictChart limit (nForestVerts F),
      ∀ i j : Fin (nForestVerts F),
        PairAtSomeScale (A.points i) (A.points j) ↔ nForestPairs F i.1 j.1 := by
  let h := nForestHeight F
  obtain ⟨pts, hbd, hmono, hfwd, hclass⟩ :=
    placeTree_exists (h + 1) (.node 0 F) 0 (by simp [nTreeHeight, h])
  have hlim : high (h + 1) 0 < limit := high_lt_limit_of_lt_width (m := 0) (width_pos 0)
  let A : StrictChart limit (nForestVerts F) :=
    { points := fun i => pts (i.1 + 1)
      inc := fun a b hab => hmono (a.1 + 1) (b.1 + 1) (by omega) (by simp [nTreeVerts]; omega)
      cap := fun a => (hbd (a.1 + 1) (by simp [nTreeVerts]; omega)).2.trans_lt hlim }
  refine ⟨A, fun i j => ?_⟩
  constructor
  · intro hp
    have hi_lt : i.1 + 1 < nTreeVerts (.node 0 F) := by simp [nTreeVerts]; omega
    rcases hclass (i.1 + 1) hi_lt with ⟨k, hk, hnp, hpk⟩ | ⟨k, hk, hnp, hpk⟩ | ⟨x, hx⟩
    · have heq : pts (j.1 + 1) = pts k := pairAtSomeScale_unique_right hp hpk
      have hjk : j.1 + 1 = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hmono (j.1 + 1) k hlt hk).ne heq
        · exact (hmono k (j.1 + 1) hgt (by simp [nTreeVerts]; omega)).ne heq.symm
      subst hjk
      simp only [nTreePairs] at hnp
      rcases hnp with ⟨h0, _⟩ | ⟨_, _, _, _, hfp⟩
      · omega
      · simpa using hfp
    · exact False.elim (pairAtSomeScale_disjoint_ends hpk hp)
    · exact False.elim (not_pairAtSomeScale_succ_left x (pts (j.1 + 1)) (hx ▸ hp))
  · intro hfp
    apply hfwd (i.1 + 1) (j.1 + 1)
    simp only [nTreePairs]
    right
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simpa using hfp


/-! ### 5. Full native core WQO through `3C = ω^(ω²) · 3` -/

/-- Any finite native chart in `[0, 3C]` (`3C = ω^(ω²) · 3`). -/
abbrev FiniteTripleChart := Σ n : ℕ, Chart triple n

/-- Exact induced covering between finite native charts in `[0, 3C]`. -/
def TripleCover (X Y : FiniteTripleChart) : Prop := Cover X.2 Y.2

/-- Product WQO (Dickson's Lemma) for any two preorder WQOs. -/
theorem wqo_prod {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    [IsPreorder α R] [IsPreorder β S]
    (hR : WellQuasiOrdered R) (hS : WellQuasiOrdered S) :
    WellQuasiOrdered (fun p q : α × β => R p.1 q.1 ∧ S p.2 q.2) := by
  have hpR : Set.PartiallyWellOrderedOn (Set.univ : Set α) R :=
    Set.partiallyWellOrderedOn_univ_iff.mpr hR
  have hpS : Set.PartiallyWellOrderedOn (Set.univ : Set β) S :=
    Set.partiallyWellOrderedOn_univ_iff.mpr hS
  have hprod := hpR.prod hpS
  intro f
  obtain ⟨i, j, hij, h⟩ := hprod (fun n => ⟨f n, Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_univ _⟩⟩)
  exact ⟨i, j, hij, h⟩

private theorem isPreorder_prod {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    [hR : IsPreorder α R] [hS : IsPreorder β S] :
    IsPreorder (α × β) (fun p q => R p.1 q.1 ∧ S p.2 q.2) :=
  { refl := fun p => ⟨hR.refl p.1, hS.refl p.2⟩
    trans := fun _ _ _ h1 h2 => ⟨hR.trans _ _ _ h1.1 h2.1, hS.trans _ _ _ h1.2 h2.2⟩ }

private theorem nForestEmb_trans {F₁ F₂ F₃ : NForest}
    (h1 : NForestEmb F₁ F₂) (h2 : NForestEmb F₂ F₃) : NForestEmb F₁ F₃ := by
  induction h2 generalizing F₁ with
  | nil => cases h1; exact .nil
  | cons hbc _ ih =>
    cases h1 with
    | nil => exact .nil
    | cons hab h1' => exact .cons (GEmb.trans (fun _ _ _ _ _ => trivial) hab hbc) (ih h1')
    | cons_right h1' => exact .cons_right (ih h1')
  | cons_right _ ih => exact .cons_right (ih h1)

private theorem isPreorder_nForestEmb : IsPreorder NForest NForestEmb :=
  { refl := fun l => by
      induction l with
      | nil => exact .nil
      | cons a as ih => exact .cons (GEmb.refl (fun _ => trivial) a) ih
    trans := fun _ _ _ => nForestEmb_trans }

private theorem isPreorder_bool_eq : IsPreorder Bool (fun a b : Bool => a = b) :=
  { refl := fun _ => rfl
    trans := fun _ _ _ h1 h2 => h1.trans h2 }

/-- Equality on `Bool` is a WQO (by pigeonhole on 3 elements). -/
theorem wqo_bool : WellQuasiOrdered (fun a b : Bool => a = b) := by
  intro f
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
  · exact ⟨0, 1, by omega, h0.trans h1.symm⟩
  · exact ⟨0, 1, by omega, h0.trans h1.symm⟩
  · exact ⟨0, 2, by omega, h0.trans h2.symm⟩
  · exact ⟨1, 2, by omega, h1.trans h2.symm⟩
  · exact ⟨1, 2, by omega, h1.trans h2.symm⟩
  · exact ⟨0, 2, by omega, h0.trans h2.symm⟩
  · exact ⟨0, 1, by omega, h0.trans h1.symm⟩
  · exact ⟨0, 1, by omega, h0.trans h1.symm⟩

/-- Zone decomposition of any strictly monotone chart `A : Chart triple n` into its 6 contiguous
zones relative to the three infinite-scale landmarks `C < 2C < 3C`:
* Zone 0: `[0, k₀)` — ordinals `< limit`
* Zone 1: `[k₀, k₀ + b₁.toNat)` — `limit` (present iff `b₁ = true`)
* Zone 2: `[k₀ + b₁.toNat, k₀ + b₁.toNat + k₁)` — ordinals in `(limit, target)`
* Zone 3: `[k₀ + b₁.toNat + k₁, k₀ + b₁.toNat + k₁ + b₂.toNat)` — `target` (present iff `b₂ = true`)
* Zone 4: `[k₀ + b₁.toNat + k₁ + b₂.toNat, k₀ + b₁.toNat + k₁ + b₂.toNat + k₂)` — ordinals in `(target, triple)`
* Zone 5: `[..., n)` — `triple` (present iff `b₃ = true`). -/
private structure TripleDecomp {n : ℕ} (A : Chart triple n) where
  k₀ : ℕ
  b₁ : Bool
  k₁ : ℕ
  b₂ : Bool
  k₂ : ℕ
  b₃ : Bool
  hsum : k₀ + b₁.toNat + k₁ + b₂.toNat + k₂ + b₃.toNat = n
  hz0 : ∀ i : Fin n, i.1 < k₀ → A.points i < limit
  hb1 : b₁ = true → ∀ (hi : k₀ < n), A.points ⟨k₀, hi⟩ = limit
  hz1 : ∀ i : Fin n, k₀ + b₁.toNat ≤ i.1 → i.1 < k₀ + b₁.toNat + k₁ →
    limit < A.points i ∧ A.points i < target
  hb2 : b₂ = true → ∀ (hi : k₀ + b₁.toNat + k₁ < n),
    A.points ⟨k₀ + b₁.toNat + k₁, hi⟩ = target
  hz2 : ∀ i : Fin n, k₀ + b₁.toNat + k₁ + b₂.toNat ≤ i.1 →
    i.1 < k₀ + b₁.toNat + k₁ + b₂.toNat + k₂ →
    target < A.points i ∧ A.points i < triple
  hb3 : b₃ = true → ∀ (hi : k₀ + b₁.toNat + k₁ + b₂.toNat + k₂ < n),
    A.points ⟨k₀ + b₁.toNat + k₁ + b₂.toNat + k₂, hi⟩ = triple

/-- Helper: splitting a strictly monotone `pts : Fin n → O` at a threshold `B : O`. -/
private theorem split_at_threshold {n : ℕ} (pts : Fin n → O) (hinc : StrictMono pts) (B : O) :
    ∃ k : ℕ, k ≤ n ∧
      (∀ i : Fin n, i.1 < k → pts i < B) ∧
      (∀ i : Fin n, k ≤ i.1 → B ≤ pts i) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    let pts' : Fin m → O := fun i => pts i.castSucc
    have hinc' : StrictMono pts' := fun a b hab => hinc (Fin.castSucc_lt_castSucc_iff.mpr hab)
    obtain ⟨k, hkm, hlt, hge⟩ := ih pts' hinc'
    by_cases hlast : pts (Fin.last m) < B
    · refine ⟨m + 1, le_rfl, fun i _ => ?_, fun i hi => by omega⟩
      by_cases him : i.1 < m
      · exact (hinc (show i < Fin.last m from him)).trans hlast
      · have heq : i = Fin.last m := Fin.ext (by simp; omega)
        rw [heq]; exact hlast
    · push Not at hlast
      refine ⟨k, Nat.le_succ_of_le hkm, fun i hi => ?_, fun i hi => ?_⟩
      · have him : i.1 < m := by omega
        exact hlt ⟨i.1, him⟩ hi
      · by_cases him : i.1 < m
        · exact hge ⟨i.1, him⟩ hi
        · have heq : i = Fin.last m := Fin.ext (by simp; omega)
          rw [heq]; exact hlast

private theorem tripleDecomp_exists {n : ℕ} (A : Chart triple n) :
    Nonempty (TripleDecomp A) := by
  obtain ⟨k₀, hk0n, hz0, hgeL⟩ := split_at_threshold A.points A.inc limit
  obtain ⟨m₁, hm1n, hltT, hgeT⟩ := split_at_threshold A.points A.inc target
  obtain ⟨m₂, hm2n, hlt3, hge3⟩ := split_at_threshold A.points A.inc triple
  have hk0_m1 : k₀ ≤ m₁ := by
    by_contra h
    have hlt : m₁ < k₀ := by omega
    have h1 := hz0 ⟨m₁, by omega⟩ hlt
    have h2 := hgeT ⟨m₁, by omega⟩ le_rfl
    exact not_lt.mpr (source_lt.le.trans h2) h1
  have hm1_m2 : m₁ ≤ m₂ := by
    by_contra h
    have hlt : m₂ < m₁ := by omega
    have h1 := hltT ⟨m₂, by omega⟩ hlt
    have h2 := hge3 ⟨m₂, by omega⟩ le_rfl
    exact not_lt.mpr (target_lt_triple.le.trans h2) h1
  let b₁ : Bool := by
    classical exact decide (∃ hi : k₀ < n, A.points ⟨k₀, hi⟩ = limit)
  let b₂ : Bool := by
    classical exact decide (∃ hi : m₁ < n, A.points ⟨m₁, hi⟩ = target)
  let b₃ : Bool := by
    classical exact decide (∃ hi : m₂ < n, A.points ⟨m₂, hi⟩ = triple)
  have hb1_spec : b₁ = true ↔ ∃ hi : k₀ < n, A.points ⟨k₀, hi⟩ = limit := by
    classical simp [b₁]
  have hb2_spec : b₂ = true ↔ ∃ hi : m₁ < n, A.points ⟨m₁, hi⟩ = target := by
    classical simp [b₂]
  have hb3_spec : b₃ = true ↔ ∃ hi : m₂ < n, A.points ⟨m₂, hi⟩ = triple := by
    classical simp [b₃]
  have hb1_le : k₀ + b₁.toNat ≤ m₁ := by
    cases hb : b₁
    · simp; omega
    · simp only [Bool.toNat_true]
      obtain ⟨hi, heq⟩ := hb1_spec.mp hb
      by_contra h
      have hge : m₁ ≤ k₀ := by omega
      have hT := hgeT ⟨k₀, hi⟩ hge
      rw [heq] at hT
      exact not_lt.mpr hT source_lt
  have hb2_le : m₁ + b₂.toNat ≤ m₂ := by
    cases hb : b₂
    · simp; omega
    · simp only [Bool.toNat_true]
      obtain ⟨hi, heq⟩ := hb2_spec.mp hb
      by_contra h
      have hge : m₂ ≤ m₁ := by omega
      have h3 := hge3 ⟨m₁, hi⟩ hge
      rw [heq] at h3
      exact not_lt.mpr h3 target_lt_triple
  have hb3_eq : m₂ + b₃.toNat = n := by
    cases hb : b₃
    · simp only [Bool.toNat_false, Nat.add_zero]
      by_contra hne
      have hlt : m₂ < n := by omega
      have hge := hge3 ⟨m₂, hlt⟩ le_rfl
      have hle := A.cap ⟨m₂, hlt⟩
      have heq : A.points ⟨m₂, hlt⟩ = triple := le_antisymm hle hge
      have := hb3_spec.mpr ⟨hlt, heq⟩
      rw [hb] at this; cases this
    · simp only [Bool.toNat_true]
      obtain ⟨hi, heq⟩ := hb3_spec.mp hb
      by_contra hne
      have hlt : m₂ + 1 < n := by omega
      have hgt : A.points ⟨m₂, hi⟩ < A.points ⟨m₂ + 1, hlt⟩ := A.inc (by simp)
      rw [heq] at hgt
      exact not_lt.mpr (A.cap ⟨m₂ + 1, hlt⟩) hgt
  let k₁ := m₁ - (k₀ + b₁.toNat)
  let k₂ := m₂ - (m₁ + b₂.toNat)
  have hm1_eq : k₀ + b₁.toNat + k₁ = m₁ := by omega
  have hm2_eq : k₀ + b₁.toNat + k₁ + b₂.toNat + k₂ = m₂ := by omega
  refine ⟨⟨k₀, b₁, k₁, b₂, k₂, b₃, by omega, hz0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hb hi
    obtain ⟨_, heq⟩ := hb1_spec.mp hb
    exact heq
  · intro i hlo hhi
    refine ⟨?_, hltT i (by omega)⟩
    have hge := hgeL i (by omega)
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      cases hb : b₁
      · have hne : i.1 ≠ k₀ := by
          intro heqi
          have hfin : (⟨k₀, by omega⟩ : Fin n) = i := Fin.ext heqi.symm
          have hfalse := hb1_spec.mpr ⟨by omega, by rw [hfin]; exact heq.symm⟩
          rw [hb] at hfalse; cases hfalse
        have hgt : k₀ < i.1 := by omega
        have hlt1 : A.points ⟨k₀, by omega⟩ < A.points i := A.inc hgt
        have hge1 := hgeL ⟨k₀, by omega⟩ le_rfl
        rw [← heq] at hlt1
        exact not_lt.mpr hge1 hlt1
      · obtain ⟨hi0, heq0⟩ := hb1_spec.mp hb
        have hgt : k₀ < i.1 := by simp [hb] at hlo; omega
        have hlt1 : A.points ⟨k₀, hi0⟩ < A.points i := A.inc hgt
        rw [heq0, ← heq] at hlt1
        exact lt_irrefl _ hlt1
  · intro hb hi
    obtain ⟨_, heq⟩ := hb2_spec.mp hb
    convert heq using 2
    ext; exact hm1_eq
  · intro i hlo hhi
    refine ⟨?_, hlt3 i (by omega)⟩
    have hge := hgeT i (by omega)
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      cases hb : b₂
      · have hne : i.1 ≠ m₁ := by
          intro heqi
          have hfin : (⟨m₁, by omega⟩ : Fin n) = i := Fin.ext heqi.symm
          have hfalse := hb2_spec.mpr ⟨by omega, by rw [hfin]; exact heq.symm⟩
          rw [hb] at hfalse; cases hfalse
        have hgt : m₁ < i.1 := by omega
        have hlt1 : A.points ⟨m₁, by omega⟩ < A.points i := A.inc hgt
        have hge1 := hgeT ⟨m₁, by omega⟩ le_rfl
        rw [← heq] at hlt1
        exact not_lt.mpr hge1 hlt1
      · obtain ⟨hi0, heq0⟩ := hb2_spec.mp hb
        have hgt : m₁ < i.1 := by simp [hb] at hlo; omega
        have hlt1 : A.points ⟨m₁, hi0⟩ < A.points i := A.inc hgt
        rw [heq0, ← heq] at hlt1
        exact lt_irrefl _ hlt1
  · intro hb hi
    obtain ⟨_, heq⟩ := hb3_spec.mp hb
    convert heq using 2
    ext; exact hm2_eq

/-- Every `PairAtSomeScale` in `Chart triple n` stays strictly inside one of the three open zones
(0, 2, or 4), because finite-scale pairs never hit or cross `C`, `2C`, or `3C`. -/
private theorem pairAtSomeScale_same_zone {n : ℕ} {A : Chart triple n} (D : TripleDecomp A)
    {a c : Fin n} (hp : PairAtSomeScale (A.points a) (A.points c)) :
    (a.1 < D.k₀ ∧ c.1 < D.k₀) ∨
    (D.k₀ + D.b₁.toNat ≤ a.1 ∧ a.1 < D.k₀ + D.b₁.toNat + D.k₁ ∧
      D.k₀ + D.b₁.toNat ≤ c.1 ∧ c.1 < D.k₀ + D.b₁.toNat + D.k₁) ∨
    (D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat ≤ a.1 ∧
      a.1 < D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + D.k₂ ∧
      D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat ≤ c.1 ∧
      c.1 < D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + D.k₂) := by
  have havL := pairAtSomeScale_avoid_limit hp
  have havT := pairAtSomeScale_avoid_target hp
  have hav3 := pairAtSomeScale_avoid_triple hp
  have hlt_ac : a.1 < c.1 := A.inc.lt_iff_lt.mp (pairAtSomeScale_lt hp)
  have hsum := D.hsum
  -- Helper: check which zone an index `x` is in
  have hnot_b1 : ∀ x : Fin n, A.points x = limit → x ≠ a ∧ x ≠ c := by
    intro x hx
    constructor
    · rintro rfl; rcases havL with h | h
      · exact ((pairAtSomeScale_lt hp).trans h).ne hx
      · exact h.ne' hx
    · rintro rfl; rcases havL with h | h
      · exact h.ne hx
      · exact (h.trans (pairAtSomeScale_lt hp)).ne' hx
  have hnot_b2 : ∀ x : Fin n, A.points x = target → x ≠ a ∧ x ≠ c := by
    intro x hx
    constructor
    · rintro rfl; rcases havT with h | h
      · exact ((pairAtSomeScale_lt hp).trans h).ne hx
      · exact h.ne' hx
    · rintro rfl; rcases havT with h | h
      · exact h.ne hx
      · exact (h.trans (pairAtSomeScale_lt hp)).ne' hx
  have hnot_b3 : ∀ x : Fin n, A.points x = triple → x ≠ a ∧ x ≠ c := by
    intro x hx
    constructor
    · rintro rfl; rcases hav3 with h | h
      · exact ((pairAtSomeScale_lt hp).trans h).ne hx
      · exact h.ne' hx
    · rintro rfl; rcases hav3 with h | h
      · exact h.ne hx
      · exact (h.trans (pairAtSomeScale_lt hp)).ne' hx
  have ha_ne_b1 : D.b₁ = true → a.1 ≠ D.k₀ := by
    intro hb heq
    have := (hnot_b1 ⟨D.k₀, by omega⟩ (D.hb1 hb (by omega))).1
    exact this (Fin.ext heq.symm)
  have hc_ne_b1 : D.b₁ = true → c.1 ≠ D.k₀ := by
    intro hb heq
    have := (hnot_b1 ⟨D.k₀, by omega⟩ (D.hb1 hb (by omega))).2
    exact this (Fin.ext heq.symm)
  have ha_ne_b2 : D.b₂ = true → a.1 ≠ D.k₀ + D.b₁.toNat + D.k₁ := by
    intro hb heq
    have := (hnot_b2 ⟨D.k₀ + D.b₁.toNat + D.k₁, by omega⟩ (D.hb2 hb (by omega))).1
    exact this (Fin.ext heq.symm)
  have hc_ne_b2 : D.b₂ = true → c.1 ≠ D.k₀ + D.b₁.toNat + D.k₁ := by
    intro hb heq
    have := (hnot_b2 ⟨D.k₀ + D.b₁.toNat + D.k₁, by omega⟩ (D.hb2 hb (by omega))).2
    exact this (Fin.ext heq.symm)
  have hc_ne_b3 : D.b₃ = true → c.1 ≠ D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + D.k₂ := by
    intro hb heq
    have := (hnot_b3 ⟨D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + D.k₂, by omega⟩
      (D.hb3 hb (by omega))).2
    exact this (Fin.ext heq.symm)
  have hc_lt_end : c.1 < D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + D.k₂ := by
    cases hb3 : D.b₃
    · simp only [hb3, Bool.toNat_false] at hsum; omega
    · simp only [hb3, Bool.toNat_true] at hsum
      have := hc_ne_b3 hb3; omega
  rcases havL with hcL | haL
  · left
    have hc_lt : c.1 < D.k₀ := by
      by_contra h
      push Not at h
      cases hb1 : D.b₁
      · by_cases hc1 : c.1 < D.k₀ + D.b₁.toNat + D.k₁
        · exact not_lt.mpr (D.hz1 c (by simp [hb1]; omega) hc1).1.le hcL
        · by_cases hc2 : c.1 < D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat
          · cases hb2 : D.b₂
            · simp [hb2] at hc2; omega
            · have heqc : c = ⟨D.k₀ + D.b₁.toNat + D.k₁, by omega⟩ := by
                ext; simp only [hb2, Bool.toNat_true] at hc2; dsimp only; omega
              rw [heqc, D.hb2 hb2 (by omega)] at hcL
              exact not_lt.mpr source_lt.le hcL
          · exact not_lt.mpr (source_lt.trans (D.hz2 c (by omega) hc_lt_end).1).le hcL
      · have hgt : D.k₀ < c.1 := by have := hc_ne_b1 hb1; omega
        have hlt := A.inc (show (⟨D.k₀, by omega⟩ : Fin n) < c from hgt)
        rw [D.hb1 hb1 (by omega)] at hlt
        exact not_lt.mpr hlt.le hcL
    exact ⟨by omega, hc_lt⟩
  · have ha_ge1 : D.k₀ + D.b₁.toNat ≤ a.1 := by
      have ha_ge : D.k₀ ≤ a.1 := by
        by_contra h
        exact not_lt.mpr (D.hz0 a (by omega)).le haL
      cases hb1 : D.b₁
      · simp; exact ha_ge
      · simp only [Bool.toNat_true]; have := ha_ne_b1 hb1; omega
    rcases havT with hcT | haT
    · right; left
      have hc_lt1 : c.1 < D.k₀ + D.b₁.toNat + D.k₁ := by
        by_contra h
        push Not at h
        cases hb2 : D.b₂
        · have hge2 : D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat ≤ c.1 := by simp [hb2]; omega
          exact not_lt.mpr (D.hz2 c hge2 hc_lt_end).1.le hcT
        · have hgt : D.k₀ + D.b₁.toNat + D.k₁ < c.1 := by have := hc_ne_b2 hb2; omega
          have hlt := A.inc (show (⟨D.k₀ + D.b₁.toNat + D.k₁, by omega⟩ : Fin n) < c from hgt)
          rw [D.hb2 hb2 (by omega)] at hlt
          exact not_lt.mpr hlt.le hcT
      exact ⟨ha_ge1, by omega, by omega, hc_lt1⟩
    · right; right
      have ha_ge2 : D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat ≤ a.1 := by
        have ha_ge : D.k₀ + D.b₁.toNat + D.k₁ ≤ a.1 := by
          by_contra h
          exact not_lt.mpr (D.hz1 a ha_ge1 (by omega)).2.le haT
        cases hb2 : D.b₂
        · simp; exact ha_ge
        · simp only [Bool.toNat_true]; have := ha_ne_b2 hb2; omega
      exact ⟨ha_ge2, by omega, by omega, hc_lt_end⟩

/-- **Full native core WQO through `3C = ω^(ω²) · 3`**: ALL finite native diagrams in
`[0, 3C]` — including arbitrary unbounded finite-scale nesting in all three open zones
`[0, C)`, `(C, 2C)`, `(2C, 3C)`, the first infinite-scale wave `C → 2C`, and the first
shared-head phenomenon `C → 2C, C → 3C` — are well-quasi-ordered under exact induced
covering `TripleCover`. -/
theorem native_through_triple_wqo : WellQuasiOrdered TripleCover := by
  intro seq
  -- For each chart `seq k`, extract its 6-zone decomposition and parse its 3 open zones into NForests.
  have hsig : ∀ k : ℕ, ∃ (D : TripleDecomp (seq k).2) (F₀ F₁ F₂ : NForest),
      nForestVerts F₀ = D.k₀ ∧
      nForestVerts F₁ = D.k₁ ∧
      nForestVerts F₂ = D.k₂ ∧
      (∀ i j, (hi : i < D.k₀) → (hj : j < D.k₀) →
        (nForestPairs F₀ i j ↔
          PairAtSomeScale ((seq k).2.points ⟨i, by have := D.hsum; omega⟩)
            ((seq k).2.points ⟨j, by have := D.hsum; omega⟩))) ∧
      (∀ i j, (hi : i < D.k₁) → (hj : j < D.k₁) →
        (nForestPairs F₁ i j ↔
          PairAtSomeScale ((seq k).2.points ⟨D.k₀ + D.b₁.toNat + i, by have := D.hsum; omega⟩)
            ((seq k).2.points ⟨D.k₀ + D.b₁.toNat + j, by have := D.hsum; omega⟩))) ∧
      (∀ i j, (hi : i < D.k₂) → (hj : j < D.k₂) →
        (nForestPairs F₂ i j ↔
          PairAtSomeScale
            ((seq k).2.points ⟨D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + i, by have := D.hsum; omega⟩)
            ((seq k).2.points ⟨D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat + j, by have := D.hsum; omega⟩))) := by
    intro k
    obtain ⟨D⟩ := tripleDecomp_exists (seq k).2
    have hL := laminar_of_strictMono (seq k).2.points (seq k).2.inc
    obtain ⟨F₀, hv0, hp0⟩ := parseLaminar_exists hL D.k₀ 0
    obtain ⟨F₁, hv1, hp1⟩ := parseLaminar_exists hL D.k₁ (D.k₀ + D.b₁.toNat)
    obtain ⟨F₂, hv2, hp2⟩ := parseLaminar_exists hL D.k₂ (D.k₀ + D.b₁.toNat + D.k₁ + D.b₂.toNat)
    refine ⟨D, F₀, F₁, F₂, hv0, hv1, hv2, ?_, ?_, ?_⟩
    · intro i j hi hj
      have h0 := hp0 i j hi hj
      simp only [Nat.zero_add] at h0
      rw [h0]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by have := D.hsum; omega, by have := D.hsum; omega, h⟩⟩
    · intro i j hi hj
      rw [hp1 i j hi hj]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by have := D.hsum; omega, by have := D.hsum; omega, h⟩⟩
    · intro i j hi hj
      rw [hp2 i j hi hj]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by have := D.hsum; omega, by have := D.hsum; omega, h⟩⟩
  choose D F₀ F₁ F₂ hv0 hv1 hv2 hp0 hp1 hp2 using hsig
  -- Product WQO on `(NForest × NForest × NForest) × (Bool × Bool × Bool)`.
  haveI : IsPreorder NForest NForestEmb := isPreorder_nForestEmb
  haveI : IsPreorder Bool (fun a b : Bool => a = b) := isPreorder_bool_eq
  haveI : IsPreorder (NForest × NForest) (fun p q => NForestEmb p.1 q.1 ∧ NForestEmb p.2 q.2) :=
    isPreorder_prod
  haveI : IsPreorder (NForest × NForest × NForest)
      (fun p q => NForestEmb p.1 q.1 ∧ (NForestEmb p.2.1 q.2.1 ∧ NForestEmb p.2.2 q.2.2)) :=
    isPreorder_prod (R := NForestEmb) (S := fun p q : NForest × NForest => NForestEmb p.1 q.1 ∧ NForestEmb p.2 q.2)
  haveI : IsPreorder (Bool × Bool) (fun p q => p.1 = q.1 ∧ p.2 = q.2) := isPreorder_prod
  haveI : IsPreorder (Bool × Bool × Bool)
      (fun p q => p.1 = q.1 ∧ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2)) :=
    isPreorder_prod (R := fun a b : Bool => a = b) (S := fun p q : Bool × Bool => p.1 = q.1 ∧ p.2 = q.2)
  have hW_forests := wqo_prod nForest_wqo (wqo_prod nForest_wqo nForest_wqo)
  have hW_bools := wqo_prod wqo_bool (wqo_prod wqo_bool wqo_bool)
  have hW := wqo_prod hW_forests hW_bools
  obtain ⟨u, v, huv, ⟨hemb0, hemb1, hemb2⟩, ⟨hb1, hb2, hb3⟩⟩ :=
    hW (fun k => ((F₀ k, F₁ k, F₂ k), ((D k).b₁, (D k).b₂, (D k).b₃)))
  dsimp only at hemb0 hemb1 hemb2 hb1 hb2 hb3
  obtain ⟨f₀, hbd0, hmo0, hif0⟩ := nForestEmb_gives_map hemb0
  obtain ⟨f₁, hbd1, hmo1, hif1⟩ := nForestEmb_gives_map hemb1
  obtain ⟨f₂, hbd2, hmo2, hif2⟩ := nForestEmb_gives_map hemb2
  refine ⟨u, v, huv, ?_⟩
  let Du := D u
  let Dv := D v
  have hDu_k0 : (D u).k₀ = Du.k₀ := rfl
  have hDu_k1 : (D u).k₁ = Du.k₁ := rfl
  have hDu_k2 : (D u).k₂ = Du.k₂ := rfl
  have hDv_k0 : (D v).k₀ = Dv.k₀ := rfl
  have hDv_k1 : (D v).k₁ = Dv.k₁ := rfl
  have hDv_k2 : (D v).k₂ = Dv.k₂ := rfl
  have hDu_b1 : (D u).b₁ = Du.b₁ := rfl
  have hDu_b2 : (D u).b₂ = Du.b₂ := rfl
  have hDu_b3 : (D u).b₃ = Du.b₃ := rfl
  have hDv_b1 : (D v).b₁ = Dv.b₁ := rfl
  have hDv_b2 : (D v).b₂ = Dv.b₂ := rfl
  have hDv_b3 : (D v).b₃ = Dv.b₃ := rfl
  have hDu_b1n : (D u).b₁.toNat = Du.b₁.toNat := rfl
  have hDu_b2n : (D u).b₂.toNat = Du.b₂.toNat := rfl
  have hvu0 : nForestVerts (F₀ u) = Du.k₀ := hv0 u
  have hvv0 : nForestVerts (F₀ v) = Dv.k₀ := hv0 v
  have hvu1 : nForestVerts (F₁ u) = Du.k₁ := hv1 u
  have hvv1 : nForestVerts (F₁ v) = Dv.k₁ := hv1 v
  have hvu2 : nForestVerts (F₂ u) = Du.k₂ := hv2 u
  have hvv2 : nForestVerts (F₂ v) = Dv.k₂ := hv2 v
  have hsu : Du.k₀ + Du.b₁.toNat + Du.k₁ + Du.b₂.toNat + Du.k₂ + Du.b₃.toNat = (seq u).1 := Du.hsum
  have hsv : Dv.k₀ + Dv.b₁.toNat + Dv.k₁ + Dv.b₂.toNat + Dv.k₂ + Dv.b₃.toNat = (seq v).1 := Dv.hsum
  have hb1' : Du.b₁ = Dv.b₁ := hb1
  have hb2' : Du.b₂ = Dv.b₂ := hb2
  have hb3' : Du.b₃ = Dv.b₃ := hb3
  have hb1_eq : Du.b₁.toNat = Dv.b₁.toNat := congrArg Bool.toNat hb1'
  have hb2_eq : Du.b₂.toNat = Dv.b₂.toNat := congrArg Bool.toNat hb2'
  have hb3_eq : Du.b₃.toNat = Dv.b₃.toNat := congrArg Bool.toNat hb3'
  -- Zone offsets in u and v
  let u1 := Du.k₀ + Du.b₁.toNat
  let u2 := u1 + Du.k₁
  let u3 := u2 + Du.b₂.toNat
  let u4 := u3 + Du.k₂
  let v1 := Dv.k₀ + Dv.b₁.toNat
  let v2 := v1 + Dv.k₁
  let v3 := v2 + Dv.b₂.toNat
  let v4 := v3 + Dv.k₂
  have hu1_eq : u1 = Du.k₀ + Du.b₁.toNat := rfl
  have hu2_eq : u2 = u1 + Du.k₁ := rfl
  have hu3_eq : u3 = u2 + Du.b₂.toNat := rfl
  have hu4_eq : u4 = u3 + Du.k₂ := rfl
  have hv1_eq : v1 = Dv.k₀ + Dv.b₁.toNat := rfl
  have hv2_eq : v2 = v1 + Dv.k₁ := rfl
  have hv3_eq : v3 = v2 + Dv.b₂.toNat := rfl
  have hv4_eq : v4 = v3 + Dv.k₂ := rfl
  -- Raw index map `gRaw : ℕ → ℕ` gluing the 3 forest maps + identity on `{limit, target, triple}`.
  let gRaw : ℕ → ℕ := fun i =>
    if i < Du.k₀ then f₀ i
    else if i < u1 then Dv.k₀
    else if i < u2 then v1 + f₁ (i - u1)
    else if i < u3 then v2
    else if i < u4 then v3 + f₂ (i - u3)
    else v4
  have hg_bd : ∀ i < (seq u).1, gRaw i < (seq v).1 := by
    intro i hi
    dsimp only [gRaw]
    by_cases h0 : i < Du.k₀
    · simp only [h0, ↓reduceIte]
      have := hbd0 i (by rw [hvu0]; exact h0); omega
    · by_cases h1 : i < u1
      · simp only [h0, h1, ↓reduceIte]
        have hb1v : Dv.b₁.toNat = 1 := by
          cases h : Du.b₁
          · have h0' : Du.b₁.toNat = 0 := by simp [h]
            omega
          · have h1' : Du.b₁.toNat = 1 := by simp [h]
            omega
        omega
      · by_cases h2 : i < u2
        · simp only [h0, h1, h2, ↓reduceIte]
          have := hbd1 (i - u1) (by rw [hvu1]; omega); omega
        · by_cases h3 : i < u3
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have hb2v : Dv.b₂.toNat = 1 := by
              cases h : Du.b₂
              · have h0' : Du.b₂.toNat = 0 := by simp [h]
                omega
              · have h1' : Du.b₂.toNat = 1 := by simp [h]
                omega
            omega
          · by_cases h4 : i < u4
            · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              have := hbd2 (i - u3) (by rw [hvu2]; omega); omega
            · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              have hb3v : Dv.b₃.toNat = 1 := by
                cases h : Du.b₃
                · have h0' : Du.b₃.toNat = 0 := by simp [h]
                  omega
                · have h1' : Du.b₃.toNat = 1 := by simp [h]
                  omega
              omega
  let g : Fin (seq u).1 → Fin (seq v).1 := fun x => ⟨gRaw x.1, hg_bd x.1 x.2⟩
  -- Zone-preserving properties of `gRaw`:
  have hg_z0 : ∀ i, i < Du.k₀ → gRaw i < Dv.k₀ := by
    intro i hi; simp only [gRaw, hi, ↓reduceIte]
    have := hbd0 i (by rw [hvu0]; exact hi); rw [hvv0] at this; exact this
  have hg_z1 : ∀ i, u1 ≤ i → i < u2 → v1 ≤ gRaw i ∧ gRaw i < v2 := by
    intro i hlo hhi
    have h0 : ¬ i < Du.k₀ := by omega
    have h1 : ¬ i < u1 := by omega
    simp only [gRaw, h0, h1, hhi, ↓reduceIte]
    have := hbd1 (i - u1) (by rw [hvu1]; omega); rw [hvv1] at this; omega
  have hg_z2 : ∀ i, u3 ≤ i → i < u4 → v3 ≤ gRaw i ∧ gRaw i < v4 := by
    intro i hlo hhi
    have h0 : ¬ i < Du.k₀ := by omega
    have h1 : ¬ i < u1 := by omega
    have h2 : ¬ i < u2 := by omega
    have h3 : ¬ i < u3 := by omega
    simp only [gRaw, h0, h1, h2, h3, hhi, ↓reduceIte]
    have := hbd2 (i - u3) (by rw [hvu2]; omega); rw [hvv2] at this; omega
  have hg_mono : StrictMono g := by
    intro a b hab
    change gRaw a.1 < gRaw b.1
    by_cases ha0 : a.1 < Du.k₀
    · by_cases hb0 : b.1 < Du.k₀
      · simp only [gRaw, ha0, hb0, ↓reduceIte]
        exact hmo0 a.1 b.1 hab (by rw [hvu0]; exact hb0)
      · have hga := hg_z0 a.1 ha0
        have hgb : Dv.k₀ ≤ gRaw b.1 := by
          dsimp only [gRaw]
          by_cases h1 : b.1 < u1
          · simp [hb0, h1]
          · by_cases h2 : b.1 < u2
            · simp [hb0, h1, h2]; omega
            · by_cases h3 : b.1 < u3
              · simp [hb0, h1, h2, h3]; omega
              · by_cases h4 : b.1 < u4
                · simp [hb0, h1, h2, h3, h4]; omega
                · simp [hb0, h1, h2, h3, h4]; omega
        omega
    · by_cases ha1 : a.1 < u1
      · have hga : gRaw a.1 = Dv.k₀ := by simp [gRaw, ha0, ha1]
        have hb1_1 : Du.b₁.toNat = 1 := by
          cases h : Du.b₁
          · have h0' : Du.b₁.toNat = 0 := by simp [h]
            omega
          · rfl
        have hb_ge1 : u1 ≤ b.1 := by omega
        have hgb : v1 ≤ gRaw b.1 := by
          dsimp only [gRaw]
          have h0 : ¬ b.1 < Du.k₀ := by omega
          have h1 : ¬ b.1 < u1 := by omega
          by_cases h2 : b.1 < u2
          · simp [h0, h1, h2]
          · by_cases h3 : b.1 < u3
            · simp [h0, h1, h2, h3]; omega
            · by_cases h4 : b.1 < u4
              · simp [h0, h1, h2, h3, h4]; omega
              · simp [h0, h1, h2, h3, h4]; omega
        omega
      · by_cases ha2 : a.1 < u2
        · by_cases hb2_lt : b.1 < u2
          · have hb0 : ¬ b.1 < Du.k₀ := by omega
            have hb1_n : ¬ b.1 < u1 := by omega
            simp only [gRaw, ha0, ha1, ha2, hb0, hb1_n, hb2_lt, ↓reduceIte]
            have := hmo1 (a.1 - u1) (b.1 - u1) (by omega) (by rw [hvu1]; omega)
            omega
          · have hga := (hg_z1 a.1 (by omega) ha2).2
            have hgb : v2 ≤ gRaw b.1 := by
              dsimp only [gRaw]
              have h0 : ¬ b.1 < Du.k₀ := by omega
              have h1 : ¬ b.1 < u1 := by omega
              by_cases h3 : b.1 < u3
              · simp [h0, h1, hb2_lt, h3]
              · by_cases h4 : b.1 < u4
                · simp [h0, h1, hb2_lt, h3, h4]; omega
                · simp [h0, h1, hb2_lt, h3, h4]; omega
            omega
        · by_cases ha3 : a.1 < u3
          · have hga : gRaw a.1 = v2 := by simp [gRaw, ha0, ha1, ha2, ha3]
            have hb2_1 : Du.b₂.toNat = 1 := by
              cases h : Du.b₂
              · have h0' : Du.b₂.toNat = 0 := by simp [h]
                omega
              · rfl
            have hgb : v3 ≤ gRaw b.1 := by
              dsimp only [gRaw]
              have h0 : ¬ b.1 < Du.k₀ := by omega
              have h1 : ¬ b.1 < u1 := by omega
              have h2 : ¬ b.1 < u2 := by omega
              have h3 : ¬ b.1 < u3 := by omega
              by_cases h4 : b.1 < u4
              · simp [h0, h1, h2, h3, h4]
              · simp [h0, h1, h2, h3, h4]; omega
            omega
          · by_cases ha4 : a.1 < u4
            · by_cases hb4_lt : b.1 < u4
              · have hb0 : ¬ b.1 < Du.k₀ := by omega
                have hb1_n : ¬ b.1 < u1 := by omega
                have hb2_n : ¬ b.1 < u2 := by omega
                have hb3_n : ¬ b.1 < u3 := by omega
                simp only [gRaw, ha0, ha1, ha2, ha3, ha4, hb0, hb1_n, hb2_n, hb3_n, hb4_lt, ↓reduceIte]
                have := hmo2 (a.1 - u3) (b.1 - u3) (by omega) (by rw [hvu2]; omega)
                omega
              · have hga := (hg_z2 a.1 (by omega) ha4).2
                have hb0 : ¬ b.1 < Du.k₀ := by omega
                have hb1_n : ¬ b.1 < u1 := by omega
                have hb2_n : ¬ b.1 < u2 := by omega
                have hb3_n : ¬ b.1 < u3 := by omega
                have hgb : gRaw b.1 = v4 := by simp [gRaw, hb0, hb1_n, hb2_n, hb3_n, hb4_lt]
                omega
            · -- Impossible: b > a ≥ u4 and b < n = u4 + b₃.toNat ≤ u4 + 1
              have hb3_le : Du.b₃.toNat ≤ 1 := by cases Du.b₃ <;> decide
              omega
  -- Helper: boundary-value preservation/reflection for `g`
  have hg_limit : ∀ x : Fin (seq u).1,
      (seq u).2.points x = limit ↔ (seq v).2.points (g x) = limit := by
    intro x
    have hgx : (g x).1 = gRaw x.1 := rfl
    have hiff_u : (seq u).2.points x = limit ↔ Du.k₀ ≤ x.1 ∧ x.1 < u1 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : x.1 < Du.k₀
        · exact (Du.hz0 x h0).ne hx
        · have hge1 : u1 ≤ x.1 := by omega
          by_cases h2 : x.1 < u2
          · exact (Du.hz1 x hge1 h2).1.ne' hx
          · by_cases h3 : x.1 < u3
            · cases hb : Du.b₂
              · have hbt : Du.b₂.toNat = 0 := by simp [hb]
                omega
              · have hbt : Du.b₂.toNat = 1 := by simp [hb]
                have hx_eq : x = ⟨u2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hx_eq, Du.hb2 hb (by omega)] at hx
                exact source_lt.ne' hx
            · by_cases h4 : x.1 < u4
              · exact (source_lt.trans (Du.hz2 x (by omega) h4).1).ne' hx
              · cases hb : Du.b₃
                · have hbt : Du.b₃.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Du.b₃.toNat = 1 := by simp [hb]
                  have hx_eq : x = ⟨u4, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Du.hb3 hb (by omega)] at hx
                  exact limit_lt_triple.ne' hx
      · rintro ⟨hlo, hhi⟩
        cases hb : Du.b₁
        · have hbt : Du.b₁.toNat = 0 := by simp [hb]
          omega
        · have hbt : Du.b₁.toNat = 1 := by simp [hb]
          have hx_eq : x = ⟨Du.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Du.hb1 hb (by omega)
    have hiff_v : (seq v).2.points (g x) = limit ↔ Dv.k₀ ≤ gRaw x.1 ∧ gRaw x.1 < v1 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : (g x).1 < Dv.k₀
        · exact (Dv.hz0 (g x) h0).ne hx
        · have hge1 : v1 ≤ (g x).1 := by omega
          by_cases h2 : (g x).1 < v2
          · exact (Dv.hz1 (g x) hge1 h2).1.ne' hx
          · by_cases h3 : (g x).1 < v3
            · cases hb : Dv.b₂
              · have hbt : Dv.b₂.toNat = 0 := by simp [hb]
                omega
              · have hbt : Dv.b₂.toNat = 1 := by simp [hb]
                have hx_eq : g x = ⟨v2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hx_eq, Dv.hb2 hb (by omega)] at hx
                exact source_lt.ne' hx
            · by_cases h4 : (g x).1 < v4
              · exact (source_lt.trans (Dv.hz2 (g x) (by omega) h4).1).ne' hx
              · cases hb : Dv.b₃
                · have hbt : Dv.b₃.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Dv.b₃.toNat = 1 := by simp [hb]
                  have hx_eq : g x = ⟨v4, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Dv.hb3 hb (by omega)] at hx
                  exact limit_lt_triple.ne' hx
      · rintro ⟨hlo, hhi⟩
        cases hb : Dv.b₁
        · have hbt : Dv.b₁.toNat = 0 := by simp [hb]
          omega
        · have hbt : Dv.b₁.toNat = 1 := by simp [hb]
          have hx_eq : g x = ⟨Dv.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Dv.hb1 hb (by omega)
    rw [hiff_u, hiff_v]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h0 : ¬ x.1 < Du.k₀ := by omega
      simp only [gRaw, h0, hhi, ↓reduceIte]
      omega
    · rintro ⟨hlo, hhi⟩
      by_cases h0 : x.1 < Du.k₀
      · have := hg_z0 x.1 h0; omega
      · by_cases h1 : x.1 < u1
        · exact ⟨by omega, h1⟩
        · have hge : v1 ≤ gRaw x.1 := by
            dsimp only [gRaw]
            by_cases h2 : x.1 < u2
            · simp [h0, h1, h2]
            · by_cases h3 : x.1 < u3
              · simp [h0, h1, h2, h3]; omega
              · by_cases h4 : x.1 < u4
                · simp [h0, h1, h2, h3, h4]; omega
                · simp [h0, h1, h2, h3, h4]; omega
          omega
  have hg_target : ∀ x : Fin (seq u).1,
      (seq u).2.points x = target ↔ (seq v).2.points (g x) = target := by
    intro x
    have hgx : (g x).1 = gRaw x.1 := rfl
    have hiff_u : (seq u).2.points x = target ↔ u2 ≤ x.1 ∧ x.1 < u3 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : x.1 < Du.k₀
        · exact ((Du.hz0 x h0).trans source_lt).ne hx
        · by_cases h1 : x.1 < u1
          · cases hb : Du.b₁
            · have hbt : Du.b₁.toNat = 0 := by simp [hb]
              omega
            · have hbt : Du.b₁.toNat = 1 := by simp [hb]
              have hx_eq : x = ⟨Du.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx_eq, Du.hb1 hb (by omega)] at hx
              exact source_lt.ne hx
          · by_cases h2 : x.1 < u2
            · exact (Du.hz1 x (by omega) h2).2.ne hx
            · have hge3 : u3 ≤ x.1 := by omega
              by_cases h4 : x.1 < u4
              · exact (Du.hz2 x hge3 h4).1.ne' hx
              · cases hb : Du.b₃
                · have hbt : Du.b₃.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Du.b₃.toNat = 1 := by simp [hb]
                  have hx_eq : x = ⟨u4, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Du.hb3 hb (by omega)] at hx
                  exact target_lt_triple.ne' hx
      · rintro ⟨hlo, hhi⟩
        cases hb : Du.b₂
        · have hbt : Du.b₂.toNat = 0 := by simp [hb]
          omega
        · have hbt : Du.b₂.toNat = 1 := by simp [hb]
          have hx_eq : x = ⟨u2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Du.hb2 hb (by omega)
    have hiff_v : (seq v).2.points (g x) = target ↔ v2 ≤ gRaw x.1 ∧ gRaw x.1 < v3 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : (g x).1 < Dv.k₀
        · exact ((Dv.hz0 (g x) h0).trans source_lt).ne hx
        · by_cases h1 : (g x).1 < v1
          · cases hb : Dv.b₁
            · have hbt : Dv.b₁.toNat = 0 := by simp [hb]
              omega
            · have hbt : Dv.b₁.toNat = 1 := by simp [hb]
              have hx_eq : g x = ⟨Dv.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx_eq, Dv.hb1 hb (by omega)] at hx
              exact source_lt.ne hx
          · by_cases h2 : (g x).1 < v2
            · exact (Dv.hz1 (g x) (by omega) h2).2.ne hx
            · have hge3 : v3 ≤ (g x).1 := by omega
              by_cases h4 : (g x).1 < v4
              · exact (Dv.hz2 (g x) hge3 h4).1.ne' hx
              · cases hb : Dv.b₃
                · have hbt : Dv.b₃.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Dv.b₃.toNat = 1 := by simp [hb]
                  have hx_eq : g x = ⟨v4, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Dv.hb3 hb (by omega)] at hx
                  exact target_lt_triple.ne' hx
      · rintro ⟨hlo, hhi⟩
        cases hb : Dv.b₂
        · have hbt : Dv.b₂.toNat = 0 := by simp [hb]
          omega
        · have hbt : Dv.b₂.toNat = 1 := by simp [hb]
          have hx_eq : g x = ⟨v2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Dv.hb2 hb (by omega)
    rw [hiff_u, hiff_v]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h0 : ¬ x.1 < Du.k₀ := by omega
      have h1 : ¬ x.1 < u1 := by omega
      have h2 : ¬ x.1 < u2 := by omega
      simp only [gRaw, h0, h1, h2, hhi, ↓reduceIte]
      omega
    · rintro ⟨hlo, hhi⟩
      by_cases h0 : x.1 < Du.k₀
      · have := hg_z0 x.1 h0; omega
      · by_cases h1 : x.1 < u1
        · have : gRaw x.1 = Dv.k₀ := by simp [gRaw, h0, h1]
          have hb1_1 : Du.b₁.toNat = 1 := by
            cases h : Du.b₁
            · have hbt : Du.b₁.toNat = 0 := by simp [h]
              omega
            · rfl
          omega
        · by_cases h2 : x.1 < u2
          · have := (hg_z1 x.1 (by omega) h2).2; omega
          · by_cases h3 : x.1 < u3
            · exact ⟨by omega, h3⟩
            · have hge : v3 ≤ gRaw x.1 := by
                dsimp only [gRaw]
                by_cases h4 : x.1 < u4
                · simp [h0, h1, h2, h3, h4]
                · simp [h0, h1, h2, h3, h4]; omega
              omega
  have hg_triple : ∀ x : Fin (seq u).1,
      (seq u).2.points x = triple ↔ (seq v).2.points (g x) = triple := by
    intro x
    have hgx : (g x).1 = gRaw x.1 := rfl
    have hiff_u : (seq u).2.points x = triple ↔ u4 ≤ x.1 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : x.1 < Du.k₀
        · exact ((Du.hz0 x h0).trans limit_lt_triple).ne hx
        · by_cases h1 : x.1 < u1
          · cases hb : Du.b₁
            · have hbt : Du.b₁.toNat = 0 := by simp [hb]
              omega
            · have hbt : Du.b₁.toNat = 1 := by simp [hb]
              have hx_eq : x = ⟨Du.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx_eq, Du.hb1 hb (by omega)] at hx
              exact limit_lt_triple.ne hx
          · by_cases h2 : x.1 < u2
            · exact ((Du.hz1 x (by omega) h2).2.trans target_lt_triple).ne hx
            · by_cases h3 : x.1 < u3
              · cases hb : Du.b₂
                · have hbt : Du.b₂.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Du.b₂.toNat = 1 := by simp [hb]
                  have hx_eq : x = ⟨u2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Du.hb2 hb (by omega)] at hx
                  exact target_lt_triple.ne hx
              · exact (Du.hz2 x (by omega) (by omega)).2.ne hx
      · intro hlo
        cases hb : Du.b₃
        · have hbt : Du.b₃.toNat = 0 := by simp [hb]
          omega
        · have hbt : Du.b₃.toNat = 1 := by simp [hb]
          have hx_eq : x = ⟨u4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Du.hb3 hb (by omega)
    have hiff_v : (seq v).2.points (g x) = triple ↔ v4 ≤ gRaw x.1 := by
      constructor
      · intro hx
        by_contra h
        by_cases h0 : (g x).1 < Dv.k₀
        · exact ((Dv.hz0 (g x) h0).trans limit_lt_triple).ne hx
        · by_cases h1 : (g x).1 < v1
          · cases hb : Dv.b₁
            · have hbt : Dv.b₁.toNat = 0 := by simp [hb]
              omega
            · have hbt : Dv.b₁.toNat = 1 := by simp [hb]
              have hx_eq : g x = ⟨Dv.k₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx_eq, Dv.hb1 hb (by omega)] at hx
              exact limit_lt_triple.ne hx
          · by_cases h2 : (g x).1 < v2
            · exact ((Dv.hz1 (g x) (by omega) h2).2.trans target_lt_triple).ne hx
            · by_cases h3 : (g x).1 < v3
              · cases hb : Dv.b₂
                · have hbt : Dv.b₂.toNat = 0 := by simp [hb]
                  omega
                · have hbt : Dv.b₂.toNat = 1 := by simp [hb]
                  have hx_eq : g x = ⟨v2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx_eq, Dv.hb2 hb (by omega)] at hx
                  exact target_lt_triple.ne hx
              · exact (Dv.hz2 (g x) (by omega) (by omega)).2.ne hx
      · intro hlo
        cases hb : Dv.b₃
        · have hbt : Dv.b₃.toNat = 0 := by simp [hb]
          omega
        · have hbt : Dv.b₃.toNat = 1 := by simp [hb]
          have hx_eq : g x = ⟨v4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact Dv.hb3 hb (by omega)
    rw [hiff_u, hiff_v]
    constructor
    · intro hlo
      have h0 : ¬ x.1 < Du.k₀ := by omega
      have h1 : ¬ x.1 < u1 := by omega
      have h2 : ¬ x.1 < u2 := by omega
      have h3 : ¬ x.1 < u3 := by omega
      have h4 : ¬ x.1 < u4 := by omega
      simp only [gRaw, h0, h1, h2, h3, h4, ↓reduceIte]; exact le_rfl
    · intro hlo
      by_contra hlt
      push Not at hlt
      by_cases h0 : x.1 < Du.k₀
      · have := hg_z0 x.1 h0; omega
      · by_cases h1 : x.1 < u1
        · have : gRaw x.1 = Dv.k₀ := by simp [gRaw, h0, h1]
          have hb1_1 : Du.b₁.toNat = 1 := by
            cases h : Du.b₁
            · have hbt : Du.b₁.toNat = 0 := by simp [h]
              omega
            · rfl
          omega
        · by_cases h2 : x.1 < u2
          · have := (hg_z1 x.1 (by omega) h2).2; omega
          · by_cases h3 : x.1 < u3
            · have : gRaw x.1 = v2 := by simp [gRaw, h0, h1, h2, h3]
              have hb2_1 : Du.b₂.toNat = 1 := by
                cases h : Du.b₂
                · have hbt : Du.b₂.toNat = 0 := by simp [h]
                  omega
                · rfl
              omega
            · have := (hg_z2 x.1 (by omega) hlt).2; omega
  -- Now apply `cover_of_pair_iff`!
  apply cover_of_pair_iff (seq u).2 (seq v).2 g hg_mono
  intro a c
  simp only [PairThroughTriple]
  -- Match the two special infinite-scale pairs using `hg_limit`, `hg_target`, `hg_triple`.
  have hspec1 : ((seq u).2.points a = limit ∧ (seq u).2.points c = target) ↔
      ((seq v).2.points (g a) = limit ∧ (seq v).2.points (g c) = target) := by
    rw [hg_limit a, hg_target c]
  have hspec2 : ((seq u).2.points a = limit ∧ (seq u).2.points c = triple) ↔
      ((seq v).2.points (g a) = limit ∧ (seq v).2.points (g c) = triple) := by
    rw [hg_limit a, hg_triple c]
  rw [hspec1, hspec2]
  apply or_congr_left
  -- Prove `PairAtSomeScale (u a) (u c) ↔ PairAtSomeScale (v (g a)) (v (g c))`
  constructor
  · intro hp
    rcases pairAtSomeScale_same_zone Du hp with
      ⟨ha0, hc0⟩ | ⟨ha1, ha2, hc1, hc2⟩ | ⟨ha3, ha4, hc3, hc4⟩
    · have hnp : nForestPairs (F₀ u) a.1 c.1 := (hp0 u a.1 c.1 ha0 hc0).mpr hp
      have hnp' : nForestPairs (F₀ v) (f₀ a.1) (f₀ c.1) :=
        (hif0 a.1 c.1 (by rw [hvu0]; exact ha0) (by rw [hvu0]; exact hc0)).mp hnp
      have hf0a : f₀ a.1 < Dv.k₀ := by
        have := hbd0 a.1 (by rw [hvu0]; exact ha0); rwa [hvv0] at this
      have hf0c : f₀ c.1 < Dv.k₀ := by
        have := hbd0 c.1 (by rw [hvu0]; exact hc0); rwa [hvv0] at this
      have hga : g a = ⟨f₀ a.1, by omega⟩ := by
        ext; simp [g, gRaw, ha0]
      have hgc : g c = ⟨f₀ c.1, by omega⟩ := by
        ext; simp [g, gRaw, hc0]
      rw [hga, hgc]
      exact (hp0 v (f₀ a.1) (f₀ c.1) hf0a hf0c).mp hnp'
    · have hnp : nForestPairs (F₁ u) (a.1 - u1) (c.1 - u1) := by
        apply (hp1 u (a.1 - u1) (c.1 - u1) (by omega) (by omega)).mpr
        convert hp using 2 <;> apply Fin.ext <;> dsimp <;> omega
      have hnp' : nForestPairs (F₁ v) (f₁ (a.1 - u1)) (f₁ (c.1 - u1)) :=
        (hif1 (a.1 - u1) (c.1 - u1) (by rw [hvu1]; omega) (by rw [hvu1]; omega)).mp hnp
      have hf1a : f₁ (a.1 - u1) < Dv.k₁ := by
        have := hbd1 (a.1 - u1) (by rw [hvu1]; omega); rwa [hvv1] at this
      have hf1c : f₁ (c.1 - u1) < Dv.k₁ := by
        have := hbd1 (c.1 - u1) (by rw [hvu1]; omega); rwa [hvv1] at this
      have hga : g a = ⟨v1 + f₁ (a.1 - u1), by omega⟩ := by
        ext
        have h0 : ¬ a.1 < Du.k₀ := by omega
        have h1 : ¬ a.1 < u1 := by omega
        have h2 : a.1 < u2 := by omega
        simp [g, gRaw, h0, h1, h2]
      have hgc : g c = ⟨v1 + f₁ (c.1 - u1), by omega⟩ := by
        ext
        have h0 : ¬ c.1 < Du.k₀ := by omega
        have h1 : ¬ c.1 < u1 := by omega
        have h2 : c.1 < u2 := by omega
        simp [g, gRaw, h0, h1, h2]
      rw [hga, hgc]
      exact (hp1 v (f₁ (a.1 - u1)) (f₁ (c.1 - u1)) hf1a hf1c).mp hnp'
    · have hnp : nForestPairs (F₂ u) (a.1 - u3) (c.1 - u3) := by
        apply (hp2 u (a.1 - u3) (c.1 - u3) (by omega) (by omega)).mpr
        convert hp using 2 <;> apply Fin.ext <;> dsimp <;> omega
      have hnp' : nForestPairs (F₂ v) (f₂ (a.1 - u3)) (f₂ (c.1 - u3)) :=
        (hif2 (a.1 - u3) (c.1 - u3) (by rw [hvu2]; omega) (by rw [hvu2]; omega)).mp hnp
      have hf2a : f₂ (a.1 - u3) < Dv.k₂ := by
        have := hbd2 (a.1 - u3) (by rw [hvu2]; omega); rwa [hvv2] at this
      have hf2c : f₂ (c.1 - u3) < Dv.k₂ := by
        have := hbd2 (c.1 - u3) (by rw [hvu2]; omega); rwa [hvv2] at this
      have hga : g a = ⟨v3 + f₂ (a.1 - u3), by omega⟩ := by
        ext
        have h0 : ¬ a.1 < Du.k₀ := by omega
        have h1 : ¬ a.1 < u1 := by omega
        have h2 : ¬ a.1 < u2 := by omega
        have h3 : ¬ a.1 < u3 := by omega
        have h4 : a.1 < u4 := by omega
        simp [g, gRaw, h0, h1, h2, h3, h4]
      have hgc : g c = ⟨v3 + f₂ (c.1 - u3), by omega⟩ := by
        ext
        have h0 : ¬ c.1 < Du.k₀ := by omega
        have h1 : ¬ c.1 < u1 := by omega
        have h2 : ¬ c.1 < u2 := by omega
        have h3 : ¬ c.1 < u3 := by omega
        have h4 : c.1 < u4 := by omega
        simp [g, gRaw, h0, h1, h2, h3, h4]
      rw [hga, hgc]
      exact (hp2 v (f₂ (a.1 - u3)) (f₂ (c.1 - u3)) hf2a hf2c).mp hnp'
  · intro hp
    rcases pairAtSomeScale_same_zone Dv hp with
      ⟨ha0, hc0⟩ | ⟨ha1, ha2, hc1, hc2⟩ | ⟨ha3, ha4, hc3, hc4⟩
    · -- Both `g a` and `g c` are in zone 0 of v → both `a` and `c` are in zone 0 of u
      have ha_u : a.1 < Du.k₀ := by
        by_contra h
        have : Dv.k₀ ≤ gRaw a.1 := by
          dsimp only [gRaw]
          by_cases h1 : a.1 < u1
          · simp [h, h1]
          · by_cases h2 : a.1 < u2
            · simp [h, h1, h2]; omega
            · by_cases h3 : a.1 < u3
              · simp [h, h1, h2, h3]; omega
              · by_cases h4 : a.1 < u4
                · simp [h, h1, h2, h3, h4]; omega
                · simp [h, h1, h2, h3, h4]; omega
        change gRaw a.1 < Dv.k₀ at ha0; omega
      have hc_u : c.1 < Du.k₀ := by
        by_contra h
        have : Dv.k₀ ≤ gRaw c.1 := by
          dsimp only [gRaw]
          by_cases h1 : c.1 < u1
          · simp [h, h1]
          · by_cases h2 : c.1 < u2
            · simp [h, h1, h2]; omega
            · by_cases h3 : c.1 < u3
              · simp [h, h1, h2, h3]; omega
              · by_cases h4 : c.1 < u4
                · simp [h, h1, h2, h3, h4]; omega
                · simp [h, h1, h2, h3, h4]; omega
        change gRaw c.1 < Dv.k₀ at hc0; omega
      have hf0a : f₀ a.1 < Dv.k₀ := by
        have := hbd0 a.1 (by rw [hvu0]; exact ha_u); rwa [hvv0] at this
      have hf0c : f₀ c.1 < Dv.k₀ := by
        have := hbd0 c.1 (by rw [hvu0]; exact hc_u); rwa [hvv0] at this
      have hnp' : nForestPairs (F₀ v) (f₀ a.1) (f₀ c.1) := by
        apply (hp0 v (f₀ a.1) (f₀ c.1) hf0a hf0c).mpr
        convert hp using 2 <;> ext <;> simp [g, gRaw, ha_u, hc_u]
      have hnp : nForestPairs (F₀ u) a.1 c.1 :=
        (hif0 a.1 c.1 (by rw [hvu0]; exact ha_u) (by rw [hvu0]; exact hc_u)).mpr hnp'
      exact (hp0 u a.1 c.1 ha_u hc_u).mp hnp
    · -- Both `g a` and `g c` are in zone 2 of v → both `a` and `c` are in zone 2 of u
      have h_in_z1 : ∀ x : Fin (seq u).1, v1 ≤ gRaw x.1 → gRaw x.1 < v2 → u1 ≤ x.1 ∧ x.1 < u2 := by
        intro x hlo hhi
        by_cases h0 : x.1 < Du.k₀
        · have := hg_z0 x.1 h0; omega
        · by_cases h1 : x.1 < u1
          · have : gRaw x.1 = Dv.k₀ := by simp [gRaw, h0, h1]
            have hb1_1 : Du.b₁.toNat = 1 := by
              cases h : Du.b₁
              · have hbt : Du.b₁.toNat = 0 := by simp [h]
                omega
              · rfl
            omega
          · by_cases h2 : x.1 < u2
            · exact ⟨by omega, h2⟩
            · have : v2 ≤ gRaw x.1 := by
                dsimp only [gRaw]
                by_cases h3 : x.1 < u3
                · simp [h0, h1, h2, h3]
                · by_cases h4 : x.1 < u4
                  · simp [h0, h1, h2, h3, h4]; omega
                  · simp [h0, h1, h2, h3, h4]; omega
              omega
      obtain ⟨ha1_u, ha2_u⟩ := h_in_z1 a ha1 ha2
      obtain ⟨hc1_u, hc2_u⟩ := h_in_z1 c hc1 hc2
      have hf1a : f₁ (a.1 - u1) < Dv.k₁ := by
        have := hbd1 (a.1 - u1) (by rw [hvu1]; omega); rwa [hvv1] at this
      have hf1c : f₁ (c.1 - u1) < Dv.k₁ := by
        have := hbd1 (c.1 - u1) (by rw [hvu1]; omega); rwa [hvv1] at this
      have hnp' : nForestPairs (F₁ v) (f₁ (a.1 - u1)) (f₁ (c.1 - u1)) := by
        apply (hp1 v (f₁ (a.1 - u1)) (f₁ (c.1 - u1)) hf1a hf1c).mpr
        convert hp using 2 <;> apply Fin.ext
        · have h0 : ¬ a.1 < Du.k₀ := by omega
          have h1 : ¬ a.1 < u1 := by omega
          simp [g, gRaw, h0, h1, ha2_u]; rfl
        · have h0 : ¬ c.1 < Du.k₀ := by omega
          have h1 : ¬ c.1 < u1 := by omega
          simp [g, gRaw, h0, h1, hc2_u]; rfl
      have hnp : nForestPairs (F₁ u) (a.1 - u1) (c.1 - u1) :=
        (hif1 (a.1 - u1) (c.1 - u1) (by rw [hvu1]; omega) (by rw [hvu1]; omega)).mpr hnp'
      have hp' := (hp1 u (a.1 - u1) (c.1 - u1) (by omega) (by omega)).mp hnp
      convert hp' using 2 <;> apply Fin.ext <;> dsimp <;> omega
    · -- Both `g a` and `g c` are in zone 4 of v → both `a` and `c` are in zone 4 of u
      have h_in_z2 : ∀ x : Fin (seq u).1, v3 ≤ gRaw x.1 → gRaw x.1 < v4 → u3 ≤ x.1 ∧ x.1 < u4 := by
        intro x hlo hhi
        by_cases h0 : x.1 < Du.k₀
        · have := hg_z0 x.1 h0; omega
        · by_cases h1 : x.1 < u1
          · have : gRaw x.1 = Dv.k₀ := by simp [gRaw, h0, h1]
            have hb1_1 : Du.b₁.toNat = 1 := by
              cases h : Du.b₁
              · have hbt : Du.b₁.toNat = 0 := by simp [h]
                omega
              · rfl
            omega
          · by_cases h2 : x.1 < u2
            · have := (hg_z1 x.1 (by omega) h2).2; omega
            · by_cases h3 : x.1 < u3
              · have : gRaw x.1 = v2 := by simp [gRaw, h0, h1, h2, h3]
                have hb2_1 : Du.b₂.toNat = 1 := by
                  cases h : Du.b₂
                  · have hbt : Du.b₂.toNat = 0 := by simp [h]
                    omega
                  · rfl
                omega
              · by_cases h4 : x.1 < u4
                · exact ⟨by omega, h4⟩
                · have : gRaw x.1 = v4 := by simp [gRaw, h0, h1, h2, h3, h4]
                  omega
      obtain ⟨ha3_u, ha4_u⟩ := h_in_z2 a ha3 ha4
      obtain ⟨hc3_u, hc4_u⟩ := h_in_z2 c hc3 hc4
      have hf2a : f₂ (a.1 - u3) < Dv.k₂ := by
        have := hbd2 (a.1 - u3) (by rw [hvu2]; omega); rwa [hvv2] at this
      have hf2c : f₂ (c.1 - u3) < Dv.k₂ := by
        have := hbd2 (c.1 - u3) (by rw [hvu2]; omega); rwa [hvv2] at this
      have hnp' : nForestPairs (F₂ v) (f₂ (a.1 - u3)) (f₂ (c.1 - u3)) := by
        apply (hp2 v (f₂ (a.1 - u3)) (f₂ (c.1 - u3)) hf2a hf2c).mpr
        convert hp using 2 <;> apply Fin.ext
        · have h0 : ¬ a.1 < Du.k₀ := by omega
          have h1 : ¬ a.1 < u1 := by omega
          have h2 : ¬ a.1 < u2 := by omega
          have h3 : ¬ a.1 < u3 := by omega
          simp [g, gRaw, h0, h1, h2, h3, ha4_u]; rfl
        · have h0 : ¬ c.1 < Du.k₀ := by omega
          have h1 : ¬ c.1 < u1 := by omega
          have h2 : ¬ c.1 < u2 := by omega
          have h3 : ¬ c.1 < u3 := by omega
          simp [g, gRaw, h0, h1, h2, h3, hc4_u]; rfl
      have hnp : nForestPairs (F₂ u) (a.1 - u3) (c.1 - u3) :=
        (hif2 (a.1 - u3) (c.1 - u3) (by rw [hvu2]; omega) (by rw [hvu2]; omega)).mpr hnp'
      have hp' := (hp2 u (a.1 - u3) (c.1 - u3) (by omega) (by omega)).mp hnp
      convert hp' using 2 <;> apply Fin.ext <;> dsimp <;> omega

/-! ### 6. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

/-- `R1Calculator` check at `width 0 = ρ = ω^ω` (`low 0 0 = ω^ω < ω^ω · 2 = high 0 0 < ε₀`):
in pure `R₁`, `endpoint (ω^ω) = ω^ω + ω + 1`, confirming that `high 0 0 = ω^ω · 2` lies strictly
above the pure-`R₁` endpoint of `ω^ω` (reflecting the distinct Candidate A native relation). -/
theorem r1calc_rho_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nww : ONote := ONote.oadd nw 1 .zero
    let end_ww : ONote := ONote.oadd nw 1 (ONote.oadd n1 1 n1)
    let nww2 : ONote := ONote.oadd nw 2 .zero
    R1Calculator.endpoint nww = end_ww ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨end_ww, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨nww2, by decide⟩ = false := by
  decide

/-- `R1Calculator` check at `C = ω^(ω²)`, `2C = ω^(ω²) · 2`, and `3C = ω^(ω²) · 3` (all `< ε₀`):
in pure `R₁`, `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`, so `2C` and `3C` lie strictly beyond the
pure-`R₁` reach of `C`. -/
theorem r1calc_triple_landmarks_check :
    let n2 : ONote := ONote.oadd .zero 2 .zero
    let nw2 : ONote := ONote.oadd n2 1 .zero
    let nC : ONote := ONote.oadd nw2 1 .zero
    let endC : ONote := ONote.oadd nw2 1 (ONote.oadd n2 1 n2)
    let n2C : ONote := ONote.oadd nw2 2 .zero
    let n3C : ONote := ONote.oadd nw2 3 .zero
    R1Calculator.endpoint nC = endC ∧
      R1Calculator.intervalCheck ⟨nC, by decide⟩ ⟨endC, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nC, by decide⟩ ⟨n2C, by decide⟩ = false ∧
      R1Calculator.intervalCheck ⟨nC, by decide⟩ ⟨n3C, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO

#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.pairAtSomeScale_laminar
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.pairAtSomeScale_avoid_limit
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.pairAtSomeScale_avoid_target
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.pairAtSomeScale_avoid_triple
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.exact_through_triple
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.nForest_wqo
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.nForestEmb_gives_map
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.parseLaminar_exists
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.native_allFiniteScales_wqo
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.forest_realizable_below_limit
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.native_through_triple_wqo
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.r1calc_rho_check
#print axioms LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO.r1calc_triple_landmarks_check
