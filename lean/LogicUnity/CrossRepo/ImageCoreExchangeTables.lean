import LogicUnity.CrossRepo.ImageCoreExchangeQuantifiers

/-!
# Finite position tables with variable coordinates

The entries of the lists may be repeated or unordered.
The number of truth values is bounded in terms of their length.
The first failure ordinals are free to vary through the entire order.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}

open ExchangeWindows
variable {N D : ℕ}


def wordsAt (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] ((Finset.range N).biUnion fun i =>
      (wordsAt N n).image (i :: ·))

theorem wordsAt.mem {v : List ℕ} (lo : ∀ i ∈ v, i < N) (len : v.length ≤ n) :
    v ∈ wordsAt N n := by
  induction n generalizing v with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by omega : v.length = 0)
    simp [e,wordsAt]
  | succ n ih =>
    rw [wordsAt]
    cases v with
    | nil => exact Finset.mem_insert_self ..
    | cons a l =>
      rw [List.length_cons] at len
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_range.mpr (lo _ List.mem_cons_self),Finset.mem_image.mpr
          ⟨l,ih (fun _ j => lo _ (List.mem_cons_of_mem _ j)) (by omega),rfl⟩⟩)

def cell (q : Ω) (V : List Ω) (i : ℕ) := (V[i]?).getD q

omit [WellFoundedLT Ω] [LinearOrder Ω] in
theorem cell.at_index {i : ℕ} (k : i < V.length) : cell q V i = V[i] := by
  simp [cell,List.getElem?_eq_getElem k]

omit [WellFoundedLT Ω] in
theorem cell.at_label (k : x ∈ V) : cell q V (V.idxOf x) = x :=
  (cell.at_index (List.idxOf_lt_length_of_mem k)).trans (List.getElem_idxOf _)

def Sized (q : Ω) (N : ℕ) (V : List Ω) : Prop := V.length = N ∧ ∀ z ∈ V, z < q

structure Tables (q d : Ω) (N : ℕ) (V W : List Ω) : Prop where
  size : Sized q N V ↔ Sized q N W
  order : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
    cell q V i < cell q V j ↔ cell q W i < cell q W j
  rows : ∀ js ∈ wordsAt N N, ∀ n ∈ Finset.range (N+1),
    (Fact (js.map (cell q V)) n ↔ Fact (js.map (cell q W)) n) ∧
    expires q d (js.map (cell q V)) n ≤ expires q d (js.map (cell q W)) n

theorem regular_tables (q d : Ω) (N : ℕ) : Regular (Tables q d N) := by
  have ord := Regular.all (Finset.range N) (fun i V W => ∀ j ∈ Finset.range N,
    cell q V i < cell q V j ↔ cell q W i < cell q W j)
    (fun i => Regular.all _ _ fun j => regular_flag _)
  have rows := Regular.all (wordsAt N N) (fun js V W => ∀ n ∈ Finset.range (N+1),
    (Fact (js.map (cell q V)) n ↔ Fact (js.map (cell q W)) n) ∧
    expires q d (js.map (cell q V)) n ≤ expires q d (js.map (cell q W)) n)
    (fun js => Regular.all _ _ fun n => (regular_flag _).both (regular_le.pull _))
  exact ((regular_flag (Sized q N)).both (ord.both rows)).weaken
    fun _ _ u => ⟨u.1,u.2.1,u.2.2⟩

def relabel (q : Ω) (V W : List Ω) (x : Ω) := if x < q then cell q W (V.idxOf x) else x

omit [WellFoundedLT Ω] in
theorem relabel.high (v : q ≤ x) : relabel q V W x = x := if_neg v.not_gt

omit [WellFoundedLT Ω] in
theorem relabel.low (v : x < q) : relabel q V W x = cell q W (V.idxOf x) := if_pos v

theorem Tables.aligned (u : Tables q d N V W) (v : Sized q N V) :
    V.map (relabel q V W) = W := by
  have w := u.size.mp v
  apply List.ext_getElem (by simp [v.1,w.1])
  intro i k j
  rw [List.length_map] at k
  have m := List.getElem_mem k
  have a := Finset.mem_range.mpr ((List.idxOf_lt_length_of_mem m).trans_eq v.1)
  have b := Finset.mem_range.mpr (k.trans_eq v.1)
  rw [List.getElem_map,relabel.low (v.2 _ m),←cell.at_index (q:=q) j]
  apply le_antisymm
  · exact le_of_not_gt fun t => (lt_irrefl V[i]) (by simpa only [cell.at_label m,cell.at_index k] using (u.order _ b _ a).mpr t)
  exact le_of_not_gt fun t => (lt_irrefl V[i]) (by simpa only [cell.at_label m,cell.at_index k] using (u.order _ a _ b).mpr t)

theorem Tables.strict (u : Tables q d N V W) (v : Sized q N V)
    (i : x ∈ V) (j : y ∈ V) (xy : x < y) :
    relabel q V W x < relabel q V W y := by
  rw [relabel.low (v.2 _ i),relabel.low (v.2 _ j)]
  apply (u.order _ (Finset.mem_range.mpr ((List.idxOf_lt_length_of_mem i).trans_eq v.1))
    _ (Finset.mem_range.mpr ((List.idxOf_lt_length_of_mem j).trans_eq v.1))).mp
  rwa [cell.at_label i,cell.at_label j]

theorem Tables.profile (u : Tables q d N V W) (v : Sized q N V)
    (pw : xs.Pairwise (· < ·)) (sub : ∀ z ∈ xs, z ∈ V) (len : n ≤ xs.length) :
    (Fact xs n ↔ Fact (xs.map (relabel q V W)) n) ∧
    expires q d xs n ≤ expires q d (xs.map (relabel q V W)) n := by
  have m := (List.subperm_of_subset (pw.imp ne_of_lt) (fun _ i => sub _ i)).length_le
  have j := m.trans_eq v.1
  let js := xs.map (fun x => V.idxOf x)
  have e : js ∈ wordsAt N N := by
    refine wordsAt.mem ?_ (by simpa [js] using j)
    intro a k
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp k
    exact (List.idxOf_lt_length_of_mem (sub _ i)).trans_eq v.1
  have o : js.map (cell q V) = xs := by
    unfold js
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) fun x i => cell.at_label (sub _ i)).trans (List.map_id _)
  have t : js.map (cell q W) = xs.map (relabel q V W) := by
    unfold js
    rw [List.map_map]
    exact List.map_congr_left fun x i => (relabel.low (v.2 _ (sub _ i))).symm
  have z := u.rows _ e n (Finset.mem_range.mpr (by omega))
  rwa [o,t] at z


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wordsAt.mem
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cell.at_index
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cell.at_label
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.regular_tables
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.relabel.high
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.relabel.low
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.aligned
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.profile
