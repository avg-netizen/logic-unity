import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw

/-!
# CROSS-ROOT: how many names have a given number of rows

* **`names_fin`**: for every `k` only finitely many names have at most `k` rows. **`names_card`**: at most `rowBound k = ∏ c(i)`, `i = 3,…,k`, have exactly `k` rows, where `c(3) = 1` and
  `c(i) = 2+3(i-3)+(i-3)(i-4)/2` is a bound on the number of rows that can stand in place `i`. `names_least`: at least one, for `k ≥ 2`.
* `tape_det`: a lawful tape is determined by the shapes of its rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Shape (Kd Law)
open Shape.Kd
variable {i j k m n : ℕ} {g h : ℕ → Kd}

/-! ## A lawful tape is determined by its shapes -/

theorem tape_det (G : Shape.Good g (n+1)) (E : ∀ i, 1 ≤ i → i ≤ n → h i = g i) : Shape.tape h n = Shape.tape g n := by
  refine Shape.tape_congr fun i a b => ?_
  have L := G i a (by omega)
  have P : ∀ i, 1 ≤ i → i ≤ n → Shape.pt h i = Shape.pt g i := fun i a b => Shape.pt_congr (E i a b)
  have En := E i a b
  have key : ∀ t, 3 ≤ t → t < i → Shape.Key g t → Shape.pt h (Shape.pt h t) = Shape.pt g (Shape.pt g t) ∧ 3 ≤ Shape.pt g t ∧ Shape.pt g t < t := by
    rintro t t3 ti ⟨y,k,_⟩
    have := (Shape.law_K k).mp (G t (by omega) (by omega))
    rw [P t (by omega) (by omega),Shape.pt_K k,P y (by omega) (by omega)]
    exact ⟨rfl,this.1,this.2.1⟩
  cases e : g i with
  | B => unfold Shape.row; rw [En,e]
  | R => rw [Shape.row_R e,Shape.row_R (En.trans e)]
  | N a => rw [Shape.row_N e,Shape.row_N (En.trans e)]
  | K b =>
    have := (Shape.law_K e).mp L
    rw [Shape.row_K e,Shape.row_K (En.trans e),P b (by omega) (by omega)]
  | F z =>
    have := (Shape.law_F e).mp L
    rw [Shape.row_F e,Shape.row_F (En.trans e),(key z this.1 this.2.1 this.2.2.1).1,P z (by omega) (by omega)]
  | S t z =>
    have := (Shape.law_S e).mp L
    rw [Shape.row_S e,Shape.row_S (En.trans e),(key t this.1 (by omega) this.2.2.2.1).1,P t (by omega) (by omega)]
  | V =>
    obtain ⟨n5,t,_,k⟩ := (Shape.law_V e).mp L
    have := (Shape.law_F k).mp (G (i-2) (by omega) (by omega))
    have q := key t this.1 (by omega) this.2.2.1
    have p2 : Shape.pt h (i-2) = t := by rw [P _ (by omega) (by omega),Shape.pt_F k]
    rw [Shape.row_V e,Shape.row_V (En.trans e),p2,Shape.pt_F k,q.1,P t (by omega) (by omega)]

/-! ## The shapes that can stand in one place -/

/-- The shapes that can stand in place `i`. -/
def shapesAt (i : ℕ) : List Kd :=
  if i ≤ 2 then [B] else if i = 3 then [R] else
    R :: V :: ((List.range (i-3)).map (fun a => Kd.N (a+3)) ++ (List.range (i-3)).map (fun a => Kd.K (a+3)) ++ (List.range (i-3)).map (fun a => Kd.F (a+3)) ++
      (List.range (i-3)).flatMap fun z => (List.range z).map fun t => Kd.S (t+3) (z+3))

theorem shapesAt_mem (L : Law g i) (p : 1 ≤ i) : g i ∈ shapesAt i := by
  unfold shapesAt
  cases e : g i with
  | B => rw [if_pos ((Shape.law_B e).mp L)]; exact List.mem_singleton_self _
  | R =>
    have := (Shape.law_R e).mp L
    rw [if_neg (by omega)]; split
    · exact List.mem_singleton_self _
    · exact List.mem_cons_self
  | V =>
    have := ((Shape.law_V e).mp L).1
    rw [if_neg (by omega),if_neg (by omega)]; simp
  | N a =>
    have := (Shape.law_N e).mp L
    rw [if_neg (by omega),if_neg (by omega)]; simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
    exact .inr (.inr (.inl (.inl (.inl ⟨a-3,by omega,by congr 1; omega⟩))))
  | K a =>
    have := (Shape.law_K e).mp L
    rw [if_neg (by omega),if_neg (by omega)]; simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
    exact .inr (.inr (.inl (.inl (.inr ⟨a-3,by omega,by congr 1; omega⟩))))
  | F a =>
    have := (Shape.law_F e).mp L
    rw [if_neg (by omega),if_neg (by omega)]; simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
    exact .inr (.inr (.inl (.inr ⟨a-3,by omega,by congr 1; omega⟩)))
  | S t z =>
    have := (Shape.law_S e).mp L
    rw [if_neg (by omega),if_neg (by omega)]; simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap]
    exact .inr (.inr (.inr ⟨z-3,by omega,t-3,by omega,by congr 1 <;> omega⟩))

/-- The bound for one place. -/
def rowCount (i : ℕ) : ℕ := if i ≤ 3 then 1 else 2+3*(i-3)+(i-3)*(i-4)/2
theorem shapesAt_len (i : ℕ) : (shapesAt i).length = rowCount i := by
  unfold shapesAt rowCount
  by_cases a : i ≤ 2
  · rw [if_pos a,if_pos (by omega)]; rfl
  by_cases b : i = 3
  · subst b; rfl
  rw [if_neg a,if_neg b,if_neg (by omega)]
  have s : ((List.range (i-3)).map fun z => z).sum = (i-3)*(i-4)/2 := by
    have := Finset.sum_range_id (i-3)
    rw [show i-4 = i-3-1 by omega,← this]; simp [Finset.sum,Finset.range,Multiset.range]
  simp only [List.length_cons,List.length_append,List.length_map,List.length_range,List.length_flatMap]
  rw [s]; omega

/-- The bound on the number of names with exactly `k` rows. -/
def rowBound : ℕ → ℕ
  | 0 => 1
  | k+1 => rowBound k*rowCount (k+1)

/-- The shape lists of length `k`, last place first. -/
def shapeL : ℕ → List (List Kd)
  | 0 => [[]]
  | k+1 => (shapeL k).flatMap fun l => (shapesAt (k+1)).map fun c => c::l
theorem shapeL_len : ∀ k, (shapeL k).length = rowBound k
  | 0 => rfl
  | k+1 => by
    rw [shapeL,rowBound,List.length_flatMap]
    simp only [List.length_map,shapesAt_len]
    rw [List.map_const',List.sum_replicate,shapeL_len k]; rfl

/-- The shapes of the first `k` rows, last place first. -/
def shapeOf (g : ℕ → Kd) : ℕ → List Kd
  | 0 => []
  | k+1 => g (k+1)::shapeOf g k
theorem shapeOf_mem : ∀ {k}, Shape.Good g (k+1) → shapeOf g k ∈ shapeL k
  | 0, _ => List.mem_singleton_self _
  | k+1, G => by
    rw [shapeL,List.mem_flatMap]
    exact ⟨_,shapeOf_mem (G.mono (by omega)),List.mem_map.mpr ⟨_,shapesAt_mem (G (k+1) (by omega) (by omega)) (by omega),rfl⟩⟩
theorem shapeOf_inj : ∀ {k}, shapeOf h k = shapeOf g k → ∀ i, 1 ≤ i → i ≤ k → h i = g i
  | 0, _, i, a, b => by omega
  | k+1, e, i, a, b => by
    obtain ⟨p,q⟩ := List.cons.inj e
    rcases b.eq_or_lt with rfl|l
    · exact p
    · exact shapeOf_inj q i a (by omega)

namespace CNam
variable {u v : CNam}

theorem leastT_shape (u : CNam) : ∃ g, leastT u = Shape.tape g (rowsC u) ∧ Shape.Good g (rowsC u+1) := by
  obtain ⟨i,w⟩ := (leastT_early u).cone
  obtain ⟨g,n,e,G⟩ := Shape.cone_lawful w
  have : rowsC u = n := by rw [rowsC,e,Shape.tape_length]
  rw [this]; exact ⟨g,e,G⟩
/-- The shapes of the least tape. -/
noncomputable def shapeC (u : CNam) : List Kd := shapeOf (leastT_shape u).choose (rowsC u)
theorem shapeC_mem (e : rowsC u = k) : shapeC u ∈ shapeL k := e ▸ shapeOf_mem (leastT_shape u).choose_spec.2
theorem shapeC_inj (e : rowsC u = rowsC v) (h : shapeC u = shapeC v) : u = v := by
  obtain ⟨a,_⟩ := (leastT_shape u).choose_spec
  obtain ⟨c,G⟩ := (leastT_shape v).choose_spec
  unfold shapeC at h
  generalize (leastT_shape u).choose = f at a h
  rw [e] at a h
  have t := tape_det G (shapeOf_inj h)
  have : leastT u = leastT v := a.trans (t.trans c.symm)
  exact ord_inj (hasRankRaw_unique (leastT_rank u) (this ▸ leastT_rank v))

theorem names_eq_fin (k : ℕ) : {u | rowsC u = k}.Finite := by
  classical
  have fin : ((shapeL k).toFinset : Set (List Kd)).Finite := Finset.finite_toSet _
  refine Set.Finite.of_finite_image (f:=shapeC) (fin.subset ?_) fun u a v b h => shapeC_inj (Eq.trans a (Eq.symm b)) h
  rintro _ ⟨u,h,rfl⟩
  exact List.mem_toFinset.mpr (shapeC_mem h)
/-- **At most `rowBound k` names have exactly `k` rows.** -/
theorem names_card (k : ℕ) : {u | rowsC u = k}.ncard ≤ rowBound k := by
  classical
  rw [← shapeL_len k]
  refine le_trans ?_ (List.toFinset_card_le (shapeL k))
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn shapeC (fun u h => List.mem_toFinset.mpr (shapeC_mem h)) (fun u a v b h => shapeC_inj (Eq.trans a (Eq.symm b)) h) (Finset.finite_toSet _)
/-- **Finitely many names have at most `k` rows.** -/
theorem names_fin (k : ℕ) : {u | rowsC u ≤ k}.Finite := by
  have : {u : CNam | rowsC u ≤ k} = ⋃ i ∈ Finset.range (k+1), {u | rowsC u = i} := by
    ext u; simp only [Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_range,exists_prop,exists_eq_right']; omega
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => names_eq_fin i
theorem names_card_le (k : ℕ) : {u | rowsC u ≤ k}.ncard ≤ ∑ i ∈ Finset.range (k+1), rowBound i := by
  induction k with
  | zero =>
    have : {u : CNam | rowsC u ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem fun u (h : rowsC u ≤ 0) => by have := rowsC_two u; omega
    rw [this,Set.ncard_empty]; exact Nat.zero_le _
  | succ k ih =>
    have : {u : CNam | rowsC u ≤ k+1} = {u | rowsC u ≤ k} ∪ {u | rowsC u = k+1} := by ext u; simp only [Set.mem_setOf_eq,Set.mem_union]; omega
    rw [this,Finset.sum_range_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add ih (names_card _))
/-- Every number from 2 on is met. -/
theorem names_least (k : ℕ) (h : 2 ≤ k) : ∃ u : CNam, rowsC u = k := ⟨(k-2) • 1,by rw [rowsC_nat]; omega⟩
end CNam
example : (List.range 9).map rowBound = [1,1,1,1,5,45,630,12600,340200] := by decide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.names_card
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.names_card_le
