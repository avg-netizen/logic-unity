import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborKernel
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Sort

/-! Encode tagged affine keys injectively before sorting the large
literal balances. Proof soundness does not rely on any bound on
suffix length or on a modular/hash comparison. -/
namespace LogicUnity.Lanes.AstraC4.SingletonZeroNeighborNumericKernel

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

private def bitsTag : List Bool→ℕ
  | []=>0
  | b::u=>(if b then 2 else 1)+2*bitsTag u

private theorem bitsTag_injective : Function.Injective bitsTag := by
  intro u v
  induction u generalizing v with
  | nil =>
    cases v with
    | nil=>intro _;rfl
    | cons b v=>cases b <;> simp [bitsTag] <;> omega
  | cons b u ih=>
    cases v with
    | nil=>cases b <;> simp [bitsTag]
    | cons c v=>
      cases b <;> cases c <;> simp only [bitsTag,if_true,Bool.false_eq_true,if_false] <;>
        intro e
      · exact congrArg (List.cons false) (ih (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (by omega))

private def padTag : List (Fin 3)→ℕ
  | []=>0
  | b::u=>1+b.val+3*padTag u

private theorem padTag_injective : Function.Injective padTag := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil=>rfl
    | cons b v=>simp only [padTag] at h; omega
  | cons b u ih=>
    cases v with
    | nil=>simp only [padTag] at h; omega
    | cons c v=>
      simp only [padTag] at h
      have b3 := b.isLt
      have c3 := c.isLt
      have first : b=c := Fin.ext (by omega)
      have rest : u=v := ih (by omega)
      rw [first,rest]

private def affTag : SingletonAffineKey→ℕ
  | .offset l r=>Nat.pair 0 (Nat.pair (bitsTag l) (bitsTag r))
  | .tail s l r=>Nat.pair (bitsTag s+1) (Nat.pair (bitsTag l) (bitsTag r))

private theorem affTag_injective : Function.Injective affTag := by
  intro a b h
  cases a <;> cases b <;> simp only [affTag,Nat.pair_eq_pair] at h
  · obtain ⟨_,l,r⟩ := h
    rw [bitsTag_injective l,bitsTag_injective r]
  · omega
  · omega
  · obtain ⟨s,l,r⟩ := h
    have e := Nat.add_right_cancel s
    rw [bitsTag_injective e,bitsTag_injective l,bitsTag_injective r]

def keyTag (x : ZeroNeighborKey) : ℕ := Nat.pair (padTag x.1) (affTag x.2)

theorem keyTag_injective : Function.Injective keyTag := by
  intro a b h
  obtain ⟨p,q⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (padTag_injective p) (affTag_injective q)

abbrev NatRows := List (ℕ × ℕ)

private def addHead (p : ℕ × ℕ) : NatRows→NatRows
  | []=>[p]
  | q::qs=>
    match p.1 == q.1 with
    | true=>(p.1,p.2+q.2)::qs
    | false=>p::q::qs

private theorem weight_addHead (j : ℕ) (p : ℕ × ℕ) (rows : NatRows) :
    keyWeight j (addHead p rows)=(if j=p.1 then p.2 else 0)+keyWeight j rows := by
  cases rows with
  | nil=>simp [addHead,keyWeight]
  | cons q qs=>
    by_cases h : p.1=q.1
    · by_cases e : j=q.1 <;> simp [addHead,keyWeight,h,e,Nat.add_assoc]
    · have e : (p.1 == q.1)=false := by
        cases E : p.1 == q.1
        · rfl
        · exact (h (beq_iff_eq.mp E)).elim
      simp [addHead,keyWeight,e]

private def radixNat : ℕ→NatRows→NatRows
  | 0, rows=>rows
  | _+1, []=>[]
  | _+1, [p]=>[p]
  | d+1, p::q::qs=>
    let rows := p::q::qs
    let low := fun x : ℕ×ℕ=>!(x.1.testBit d)
    radixNat d (rows.filter low)++radixNat d (rows.filter (fun x=>!low x))

private theorem radixNat_perm (d : ℕ) (rows : NatRows) :
    (radixNat d rows).Perm rows := by
  induction d generalizing rows with
  | zero=>exact List.Perm.refl _
  | succ d ih=>
    match rows with
    | []=>exact List.Perm.refl _
    | [p]=>exact List.Perm.refl _
    | p::q::qs=>exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def packNat (rows : NatRows) : NatRows :=
  (radixNat 32 rows).foldr addHead []

theorem weight_packNat (j : ℕ) (rows : NatRows) :
    keyWeight j (packNat rows)=keyWeight j rows := by
  have W (l : NatRows) : keyWeight j (l.foldr addHead [])=keyWeight j l := by
    induction l with
    | nil=>rfl
    | cons p ps ih=>rw [List.foldr_cons,weight_addHead,ih]; rfl
  rw [packNat,W]
  exact ((radixNat_perm 32 rows).map _).sum_eq

def numericFeatures (side : ZeroNeighborSide) (e : PadPoint) : NatRows :=
  (zeroNeighborFeatures side e).map (fun p=>(keyTag p.1,p.2))

theorem weight_numericFeatures (side : ZeroNeighborSide) (e : PadPoint) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) (numericFeatures side e)=keyWeight j (zeroNeighborFeatures side e) := by
  simp only [numericFeatures,keyWeight,List.map_map,Function.comp_def,keyTag_injective.eq_iff]

def packedNumericChunk (side : ZeroNeighborSide) (d : List PadEdge) : NatRows × NatRows :=
  (packNat (SparsePadBalance.rowsOf (numericFeatures side) d PadEdge.src),
   packNat (SparsePadBalance.rowsOf (numericFeatures side) d PadEdge.dst))

def numericSlice (b : Fin 32) (rows : NatRows) : NatRows :=
  packNat (rows.filter (fun p=>p.1 % 32 == b.val))

theorem weight_numericSlice (j : ℕ) (rows : NatRows) :
    keyWeight j (numericSlice ⟨j%32,Nat.mod_lt _ (by decide)⟩ rows)=keyWeight j rows := by
  unfold numericSlice
  rw [weight_packNat]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun x=>x%32 == j%32) (by simp) rows

private theorem weight_rows (j : ℕ) (features : PadPoint→NatRows) (d : List PadEdge) (s : PadEdge→PadPoint) :
    keyWeight j (SparsePadBalance.rowsOf features d s)=featureTally features d s j := by
  have h := SparsePadBalance.keyWeight_totals j id features [d] s
  simpa only [SparsePadBalance.totals,SparsePadBalance.at_pack_sorted,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil] using h

private theorem weight_flatMap {α : Type} (j : ℕ) (chunks : List α) (f : α→NatRows) :
    keyWeight j (chunks.flatMap f)=(chunks.map fun c=>keyWeight j (f c)).sum := by
  induction chunks with
  | nil=>rfl
  | cons c cs ih=>simpa [keyWeight] using congrArg (keyWeight j (f c)+·) ih

private theorem weight_chunks (side : ZeroNeighborSide) (chunks : List (List PadEdge))
    (s : PadEdge→PadPoint) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) (chunks.flatMap (fun d=>packNat (SparsePadBalance.rowsOf (numericFeatures side) d s)))=
      featureTally (zeroNeighborFeatures side) chunks.flatten s j := by
  simp only [weight_flatMap,weight_packNat,weight_rows,featureTally,weight_numericFeatures]
  simp [List.map_flatten,Function.comp_def]

theorem balanced_of_numeric_buckets (side : ZeroNeighborSide) (chunks : List (List PadEdge))
    (packed : List (NatRows × NatRows)) (eq : chunks.map (packedNumericChunk side)=packed)
    (checks : ∀ b, numericSlice b (packed.flatMap Prod.fst)=numericSlice b (packed.flatMap Prod.snd))
    (j : ZeroNeighborKey) :
    featureTally (zeroNeighborFeatures side) chunks.flatten PadEdge.src j =
      featureTally (zeroNeighborFeatures side) chunks.flatten PadEdge.dst j := by
  have src := weight_chunks side chunks PadEdge.src j
  have dst := weight_chunks side chunks PadEdge.dst j
  rw [←eq] at checks
  simp only [List.flatMap_map,Function.comp_def,packedNumericChunk] at checks
  have H := congrArg (keyWeight (keyTag j)) (checks ⟨keyTag j%32,Nat.mod_lt _ (by decide)⟩)
  rw [weight_numericSlice,weight_numericSlice] at H
  exact src.symm.trans (H.trans dst)

end LogicUnity.Lanes.AstraC4.SingletonZeroNeighborNumericKernel

#print axioms LogicUnity.Lanes.AstraC4.SingletonZeroNeighborNumericKernel.balanced_of_numeric_buckets
