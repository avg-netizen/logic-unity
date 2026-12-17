import LogicUnity.CrossRepo.Wilken2021TSExt
import Mathlib.Data.List.Chain

namespace LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
noncomputable section

abbrev O := Ordinal.{0}
abbrev Grid := List (List O)
abbrev Segment := O × ℕ

structure IndexChain where
  rows : Grid
  nonempty : rows≠[]
  nonemptyRow : ∀ r∈rows, r≠[]

def assoc (r : Grid) : Grid := r.map (List.map tEnd)

/-- Address input is zero-based in Lean; (i,j) represents (i+1,j+1). -/
def entryAt (r : Grid) (i j : ℕ) : Option O := r[i]?.bind (fun xs => xs[j]?)

def dom (r : Grid) : Set (ℕ × ℕ) := {ij | (entryAt r ij.1 ij.2).isSome}

def indexPrefix (r : Grid) (i j : ℕ) : Grid :=
  r.take i ++ [(r[i]?.getD []).take (j+1)]

/-- Printed α↾(i,0), with i zero-based. Passing back over a singleton row
continues to its own preceding boundary, not to an empty row. -/
def before (r : Grid) : ℕ → Grid
  | 0 => []
  | i+1 =>
    let row := r[i]?.getD []
    if 1<row.length then r.take i++[row.take (row.length-1)] else before r i

theorem at_assoc (r : Grid) (i j : ℕ) :
    entryAt (assoc r) i j = (entryAt r i j).map tEnd := by
  simp only [entryAt,assoc,List.getElem?_map]
  cases r[i]? <;> simp

theorem dom_assoc (r : Grid) : dom (assoc r)=dom r := by
  ext ⟨i,j⟩
  simp [dom,at_assoc]

theorem assoc_prefix (r : Grid) (i j : ℕ) :
    assoc (indexPrefix r i j)=indexPrefix (assoc r) i j := by
  simp only [assoc,indexPrefix,List.map_append,List.map_take,List.map_cons,List.map_nil,List.getElem?_map]
  cases r[i]? <;> simp

def NuEdge (x y : O) : Prop := IsEps (tEnd x) ∧ y≤segmentMu (tEnd x)

def NuRegularRows (r : Grid) : Prop :=
  ∀ row∈r, row.dropLast.Pairwise (fun x y => tEnd x<tEnd y) ∧ row.IsChain NuEdge

def headVal (r : List O) : O := r.headD 0
def firstRow (r : Grid) : List O := r.headD []
def firstVal (r : Grid) : O := headVal (firstRow r)

theorem segPrefix_length (l : O) (n : ℕ) : (segPrefix l n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [segPrefix,ih]

def prefixLen (l : O) (r : List O) : ℕ :=
  Nat.findGreatest (fun n => segPrefix l n <+: r) r.length

theorem prefixLen_spec (l : O) (r : List O) :
    segPrefix l (prefixLen l r) <+: r ∧ ∀ n, segPrefix l n <+: r → n≤prefixLen l r := by
  have z : segPrefix l 0 <+: r := ⟨r,rfl⟩
  refine ⟨Nat.findGreatest_spec (P := fun n => segPrefix l n <+: r) (n := r.length) (Nat.zero_le _) z,?_⟩
  intro n h
  have q := h.length_le
  rw [segPrefix_length] at q
  exact Nat.le_findGreatest q h

theorem no_extend_prefix {l x : O} {r tail : List O}
    (h : r=segPrefix l (prefixLen l r)++x::tail) :
    x≠upsilon (l+↑(prefixLen l r)+1) := by
  intro e
  have H : segPrefix l (prefixLen l r+1) <+: r := ⟨tail,by rw [segPrefix,List.append_assoc]; simpa [e] using h.symm⟩
  exact (Nat.not_succ_le_self _) ((prefixLen_spec l r).2 _ H)

/-- First tail entry is strictly below the next υ boundary, not merely ≤.
The weak bound where a prefix is present comes from the last ν-edge. -/
theorem first_row_after_prefix {l x : O} {r tail : List O}
    (nu : r.IsChain NuEdge) (first : headVal r≤upsilon (l+1))
    (h : r=segPrefix l (prefixLen l r)++x::tail) :
    x<upsilon (l+↑(prefixLen l r)+1) := by
  refine lt_of_le_of_ne ?_ (no_extend_prefix h)
  let n := prefixLen l r
  change x≤upsilon (l+(n:O)+1)
  cases N : n with
  | zero =>
    have eq : r=x::tail := by
      change r=segPrefix l n++x::tail at h
      simpa [N,segPrefix] using h
    rw [eq] at first
    simpa [headVal] using first
  | succ m =>
    have e : r=segPrefix l m ++ upsilon (l+(m:O)+1)::x::tail := by
      change r=segPrefix l n++x::tail at h
      simpa [N,segPrefix] using h
    rw [e] at nu
    have step := (List.isChain_append_cons_cons.1 nu).2.1.2
    have ee := upsilon_succ_eps (l+(m:O))
    have endE := tEnd_of_principal (principal_of_eps ee) ((zero_lt_one.trans (one_lt_of_eps ee)).ne')
    rw [endE,segmentMu_endpoint] at step
    simpa [Nat.cast_succ,add_assoc] using step

def initialSegment (r : Grid) : Segment :=
  let l := (upsilonSeg (firstVal r)).1
  (l,prefixLen l (firstRow r))

def segLE (a b : Segment) : Prop := toLex a≤toLex b
def segLT (a b : Segment) : Prop := toLex a<toLex b

def headSegments (r : Grid) : List Segment := r.map (fun xs => upsilonSeg (headVal xs))

/-- Definitions 3.55–3.57 on nonempty rows. The first-line head is special;
the two weakly descending sequences begin on the second line. -/
def Segmented (c : IndexChain) : Prop :=
  let r := c.rows
  let v := initialSegment r
  let x := firstVal r
  upsilon v.1≤x ∧ x≤upsilon (v.1+1) ∧
    (x=upsilon v.1 → ∃ y, r=[[y]]) ∧
    (r=[[0]] ∨ ∀ row∈r, ∀ a∈row,a≠0) ∧
    (v::headSegments r.tail).Pairwise (fun a b => segLE b a) ∧
    (v::headSegments (assoc r).tail).Pairwise (fun a b => segLE b a)

abbrev Mark := ℕ × Segment

/-- The first mark is the first head with endpoint below υ_l. From there,
emit exactly the strict drops between consecutive tail-head segments. -/
def scan (l : O) : ℕ → Option Segment → List O → List Mark
  | _,_,[] => []
  | i,none,a::r =>
    let v := upsilonSeg a
    if a<upsilon l then (i,v)::scan l (i+1) (some v) r else scan l (i+1) none r
  | i,some last,a::r =>
    let v := upsilonSeg a
    if segLT v last then (i,v)::scan l (i+1) (some v) r else scan l (i+1) (some v) r

theorem scan_bounds (l : O) (i : ℕ) (s : Option Segment) (r : List O) :
    ∀ m∈scan l i s r, i≤m.1 ∧ m.1 < i+r.length := by
  induction r generalizing i s with
  | nil => simp [scan]
  | cons a r ih =>
    intro m hm
    cases s with
    | none =>
      rw [scan] at hm
      split at hm
      · rcases List.mem_cons.1 hm with rfl | h
        · simp
        · obtain ⟨l,u⟩ := ih _ _ m h
          simp only [List.length_cons]
          omega
      · obtain ⟨l,u⟩ := ih _ _ m hm
        simp only [List.length_cons]
        omega
    | some s =>
      rw [scan] at hm
      split at hm
      · rcases List.mem_cons.1 hm with rfl | h
        · simp
        · obtain ⟨l,u⟩ := ih _ _ m h
          simp only [List.length_cons]
          omega
      · obtain ⟨l,u⟩ := ih _ _ m hm
        simp only [List.length_cons]
        omega

theorem scan_strict (l : O) (i : ℕ) (s : Option Segment) (r : List O) :
    (scan l i s r).Pairwise (fun a b => a.1<b.1) := by
  induction r generalizing i s with
  | nil => exact .nil
  | cons a r ih =>
    cases s with
    | none =>
      rw [scan]
      split
      · exact List.pairwise_cons.2 ⟨fun b q => (scan_bounds _ _ _ _ b q).1,ih _ _⟩
      · exact ih _ _
    | some s =>
      rw [scan]
      split
      · exact List.pairwise_cons.2 ⟨fun b q => (scan_bounds _ _ _ _ b q).1,ih _ _⟩
      · exact ih _ _

/-- One-based row numbers in the printed signature; entry one may itself
be marked, because its *endpoint* can lie in a much earlier segment. -/
def signature (r : Grid) : List Mark :=
  scan (initialSegment r).1 1 none ((assoc r).map headVal)

def segmentSequence (r : Grid) : List Segment := initialSegment r::(signature r).map Prod.snd

def segmentDepth (r : Grid) : ℕ := (signature r).length

theorem signature_strict (r : Grid) : (signature r).Pairwise (fun a b => a.1<b.1) :=
  scan_strict _ _ _ _

theorem signature_in_domain (r : Grid) {m : Mark} (h : m∈signature r) :
    1≤m.1 ∧ m.1≤r.length := by
  have q := scan_bounds _ _ _ _ m h
  simp only [assoc,List.length_map] at q
  omega


private theorem add_nat_below_limit {a l : O} (h : a<l) (hl : IsSuccLimit l) (n : ℕ) :
    a+(n:O)<l := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,←Order.succ_eq_add_one]
    exact hl.succ_lt ih

/-- The segment's limit index really is the greatest limit-or-zero index
whose υ value is no larger than the first entry. -/
theorem initial_limit_maximal (r : Grid) :
    IsGreatest { l : O | (l=0 ∨ IsSuccLimit l) ∧ upsilon l≤firstVal r } (initialSegment r).1 := by
  let x := firstVal r
  let p := upsilonSeg x
  have h := upsilonSeg_spec x
  change IsGreatest {l : O | (l=0 ∨ IsSuccLimit l) ∧ upsilon l≤x } p.1
  refine ⟨⟨h.1,(upsilon_strictMono.monotone le_self_add).trans h.2.1⟩,?_⟩
  intro l hl
  by_contra u
  have u' : p.1 < l := lt_of_not_ge u
  rcases hl.1 with e | t
  · rw [e] at u'; exact not_lt_zero u'
  · have z : p.1+(p.2:O)+1<l := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
      exact add_nat_below_limit u' t (p.2+1)
    exact ((h.2.2.trans (upsilon_strictMono z)).not_ge hl.2)

private theorem scan_entry (l : O) (i : ℕ) (s : Option Segment) (r : List O) :
    ∀ m∈scan l i s r, ∃ j : ℕ, m.1=i+j ∧ ∃ x, r[j]?=some x ∧ m.2=upsilonSeg x := by
  induction r generalizing i s with
  | nil => simp [scan]
  | cons a r ih =>
    intro m hm
    have lift (σ : Option Segment) (q : m∈scan l (i+1) σ r) :
        ∃ j : ℕ, m.1=i+j ∧ ∃ x, (a::r)[j]?=some x ∧ m.2=upsilonSeg x := by
      obtain ⟨j,e,x,g,h⟩ := ih _ _ _ q
      exact ⟨j+1,by omega,x,by simpa using g,h⟩
    cases s with
    | none =>
      rw [scan] at hm
      split at hm
      · rcases List.mem_cons.1 hm with rfl | q
        · exact ⟨0,by simp,a,rfl,rfl⟩
        · exact lift _ q
      · exact lift _ hm
    | some s =>
      rw [scan] at hm
      split at hm
      · rcases List.mem_cons.1 hm with rfl | q
        · exact ⟨0,by simp,a,rfl,rfl⟩
        · exact lift _ q
      · exact lift _ hm

theorem signature_actual_endpoint (r : Grid) {m : Mark} (h : m∈signature r) :
    ∃ row : List O, r[m.1-1]?=some row ∧ m.2=upsilonSeg (headVal (row.map tEnd)) := by
  obtain ⟨j,e,x,q,w⟩ := scan_entry _ _ _ _ m h
  have eq : m.1-1=j := by omega
  rw [eq]
  simp only [assoc,List.map_map,List.getElem?_map] at q
  cases R : r[j]? with
  | none => simp [R] at q
  | some row =>
    simp only [R,Option.map_some,Option.some.injEq,Function.comp_apply] at q
    exact ⟨row,rfl,w.trans (congrArg upsilonSeg q.symm)⟩

end
end LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation

#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.at_assoc
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.dom_assoc
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.assoc_prefix
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.prefixLen_spec
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.first_row_after_prefix
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.initial_limit_maximal
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.signature_strict
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.signature_in_domain
#print axioms LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation.signature_actual_endpoint
