import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.PointerCoverDepth
import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathArityDerivative
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

/-!
# RANK (a): the Mixed height `H` is attained, so `R ≠ H`

`H = height F = sup Hₙ` is the strict rank supremum of the recursive Mixed language over a
supported base `Jumps T F` (`PointerCoverTower`, `PointerCoverDepth`).  The witnesses of the
`Hₙ` are a literal prefix chain: the `n`-th iterate of the base change `largeRows` appends the
same six rows `tail j q` again, shifted.  That is exactly what one limit row copies.

* `TailOp`, `TailOp.Sound`: a base change that only appends rows after the block, repeats by
  shift, preserves `Jumps`, and whose function has values fixed by the old function.
* `TailOp.Sound.diag`: **the diagonal of a sound tail change is a sound tail change.**  Rows:
  one more limit row whose parent is the first appended row.  Function: `derivFamily` of the
  finite iterates, the enumeration of their common fixed points.
* `large_sound`: `largeRows`/`largeOn` is a sound tail change.
* `height_eq`: `H` is the first value of the diagonal function `diagOn F` above `C`.
* `peak_block`, `attained`, `below_stable`, `all_room`: a valid stable ranked tape has rank
  exactly `H`; every tape of the Mixed language has rank below `H`; `H + ε₀ ≤ U ≤ R`.
* `peak_rows`: at the epsilon base the tape is 17 explicit rows.
* `beyond`, `tower_block`: the Mixed language over the base `diagOn F` is supported and has
  height strictly above `H`; every finite iterate of the diagonal is supported.

No display, measure or rank-existence hypothesis is used.
-/

namespace LogicUnity.CrossRepo.RoadRankA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack PointerCover.Stack.Mixed.Parse
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction (allRankSup)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {X : Pat} {z x : O} {n k m : ℕ}

/-! ### Tail changes -/

/-- A base change given by rows appended after the block: `rows j q` are the rows put at
row `q` for a block that starts at row `j`; `on` is the change of the function. -/
structure TailOp where
  rows : ℕ → ℕ → Pat
  len : ℕ
  on : (O → O) → O → O

namespace TailOp
variable (Φ : TailOp)

/-- The change of the row template. -/
def op (T : ℕ → Pat) (j : ℕ) : Pat := T j ++ Φ.rows j (j+(T j).length)

/-- What the argument needs from a tail change. -/
structure Sound : Prop where
  pos : 0 < Φ.len
  size : ∀ j q, (Φ.rows j q).length = Φ.len
  /-- Appending the rows again is the literal Qi copy of the rows from `q`. -/
  again : ∀ j q d, 4 < j → j < q → liftAt q d (Φ.rows j q) = Φ.rows j (q+d)
  jumps : ∀ {T : ℕ → Pat} {F : O → O}, Jumps T F → Jumps (Φ.op T) (Φ.on F)
  /-- The new function takes values among the fixed points of the old one. -/
  fixes : ∀ {T : ℕ → Pat} {F : O → O}, Jumps T F → ∀ x, F (Φ.on F x) = Φ.on F x

/-- **The diagonal.**  One more limit row, with parent the first appended row; the function
enumerates the common fixed points of all finite iterates. -/
noncomputable def diag : TailOp where
  rows j q := Φ.rows j q ++ [nodeRow q (q+Φ.len)]
  len := Φ.len+1
  on F := derivFamily fun i : ℕ => Φ.on^[i] F

variable {Φ}

theorem Sound.support (h : Φ.Sound) (g : Jumps T F) (n : ℕ) :
    Jumps (Φ.op^[n] T) (Φ.on^[n] F) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h.jumps ih

theorem Sound.iter_len (h : Φ.Sound) (T : ℕ → Pat) (n j : ℕ) :
    (Φ.op^[n] T j).length = (T j).length+Φ.len*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',op,List.length_append,h.size,ih,Nat.mul_succ]
    omega

theorem Sound.range_step (h : Φ.Sound) (g : Jumps T F) (n : ℕ)
    (m : x ∈ Set.range (Φ.on^[n+1] F)) : Φ.on^[n] F x = x := by
  obtain ⟨y,rfl⟩ := m
  rw [Function.iterate_succ_apply']
  exact h.fixes (h.support g n) y

theorem Sound.range_anti (h : Φ.Sound) (g : Jumps T F) (l : k ≤ m)
    (r : x ∈ Set.range (Φ.on^[m] F)) : x ∈ Set.range (Φ.on^[k] F) := by
  induction m, l using Nat.le_induction with
  | base => exact r
  | succ m _ ih => exact ih ⟨x,h.range_step g m r⟩

theorem Sound.fixed_below (h : Φ.Sound) (g : Jumps T F) (l : k < m)
    (r : x ∈ Set.range (Φ.on^[m] F)) : Φ.on^[k] F x = x :=
  h.range_step g k (h.range_anti g (Nat.succ_le_of_lt l) r)

theorem Sound.next_mono (h : Φ.Sound) (g : Jumps T F) (z : O) :
    Monotone fun n : ℕ => nextOf (Φ.on^[n] F) z := by
  apply monotone_nat_of_le_succ
  intro n
  have a := next_spec (h.support g (n+1)).normal z
  exact (next_spec (h.support g n).normal z).2 ⟨a.1.1,h.range_anti g (Nat.le_succ n) a.1.2⟩

/-- The first value of the diagonal function above `z` is the supremum of the first values of
the finite iterates. -/
theorem Sound.next_diag (h : Φ.Sound) (g : Jumps T F) (z : O) :
    nextOf (Φ.diag.on F) z = ⨆ n : ℕ, nextOf (Φ.on^[n] F) z := by
  have nor : ∀ i : ℕ, IsNormal (Φ.on^[i] F) := fun i => (h.support g i).normal
  have a := next_spec (isNormal_derivFamily fun i : ℕ => Φ.on^[i] F) z
  have le (n : ℕ) : nextOf (Φ.on^[n] F) z ≤ ⨆ n : ℕ, nextOf (Φ.on^[n] F) z :=
    Ordinal.le_iSup (fun n : ℕ => nextOf (Φ.on^[n] F) z) n
  refine le_antisymm (a.2 ⟨(next_spec (nor 0) z).1.1.trans_le (le 0),?_⟩) ?_
  · apply (mem_range_derivFamily nor).mpr
    intro i
    refine le_antisymm ?_ (nor i).strictMono.le_apply
    rw [(nor i).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have p := (next_spec (nor (max n (i+1))) z).1.2
    have q := h.fixed_below g (show i < max n (i+1) by omega) p
    exact ((nor i).monotone (h.next_mono g z (le_max_left n (i+1)))).trans
      (q.le.trans (le _))
  · apply Ordinal.iSup_le
    intro n
    have f := (mem_range_derivFamily nor).mp a.1.2 n
    exact (next_spec (nor n) z).2 ⟨a.1.1,_,f⟩

/-- Repeating the appended rows is the same as iterating the base change. -/
theorem Sound.seq_eq (h : Φ.Sound) (s : Segment T) (l : 0 < X.length) (n : ℕ) :
    sequence (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) n =
      X++Φ.op^[n] T (slot X) := by
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    have g := slot_gt l
    have p := s.pos g
    rw [sequence_step,ih,Function.iterate_succ_apply',op,h.iter_len,h.size,
      h.again _ _ _ g (by rw [slot_add]; omega),slot_add,List.append_assoc,Nat.add_assoc]

theorem Sound.seq_block (h : Φ.Sound) (g : Jumps T F) (b : Block X z) (e : (ω:O)^z = z)
    (l : 0 < X.length) (n : ℕ) :
    Block (sequence (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) n)
      (nextOf (Φ.on^[n] F) z) := by
  rw [h.seq_eq g.toSegment l]
  exact (h.support g n).step b e l

theorem Sound.close_eq (h : Φ.Sound) (T : ℕ → Pat) (X : Pat) :
    X++Φ.diag.op T (slot X) =
      closeAt (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) := by
  simp only [closeAt,op,diag,slot_add,List.length_append,h.size,List.append_assoc,Nat.add_assoc]

/-- **The diagonal over depth.**  Over any block the diagonal rows have rank the first value
of the diagonal function. -/
theorem Sound.diag_takes (h : Φ.Sound) (g : Jumps T F) : Takes (Φ.diag.op T) (Φ.diag.on F) := by
  intro X z b e l
  have one := h.seq_block g b e l 1
  rw [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] at one
  rw [h.close_eq,h.next_diag g,←dyadic_subseq (h.next_mono g z)]
  exact Block.close one (by rw [h.size]; exact h.pos) fun m => h.seq_block g b e l _

theorem Sound.diag_segment (h : Φ.Sound) (g : Jumps T F) : Segment (Φ.diag.op T) := by
  have s := g.toSegment
  have split (j : ℕ) : Φ.diag.op T j =
      Φ.op T j ++ [nodeRow (j+(T j).length) (j+(T j).length+Φ.len)] := by
    simp only [op,diag,List.append_assoc]
  constructor
  · intro j w
    obtain ⟨R,e⟩ := s.head _ w
    unfold op
    rw [e]
    exact ⟨_,rfl⟩
  intro j w c e l d
  have t := (h.jumps g).toSegment.shift j w c e l d
  have len : (T (j+d)).length = (T j).length := by rw [←s.shift j w c e l d,lift_len]
  rw [split,split,lift_append,t,len,
    lift_row (by omega : 3 ≤ c) (by omega : 3 ≤ j+(T j).length)
      (by omega : c ≤ j+(T j).length+Φ.len),
    sh,if_neg (by omega : ¬j+(T j).length < c)]
  congr 3 <;> omega

/-- **The diagonal of a sound tail change is a sound tail change.** -/
theorem Sound.diag (h : Φ.Sound) : Φ.diag.Sound where
  pos := Nat.succ_pos _
  size j q := by simp [TailOp.diag,h.size]
  again j q d g l := by
    change liftAt q d (Φ.rows j q ++ [nodeRow q (q+Φ.len)]) =
      Φ.rows j (q+d) ++ [nodeRow (q+d) (q+d+Φ.len)]
    rw [lift_append,h.again j q d g l,
      lift_row (by omega : 3 ≤ q) (by omega : 3 ≤ q) (by omega : q ≤ q+Φ.len),
      sh,if_neg (lt_irrefl q)]
    congr 3; omega
  jumps {T F} g := by
    refine ⟨h.diag_segment g,isNormal_derivFamily _,?_,h.diag_takes g⟩
    intro x
    have f : F (Φ.diag.on F x) = Φ.diag.on F x :=
      derivFamily_fp (f := fun i : ℕ => Φ.on^[i] F) (i := 0) g.normal x
    rw [←f]
    exact g.eps _
  fixes {T F} g x := derivFamily_fp (f := fun i : ℕ => Φ.on^[i] F) (i := 0) g.normal x

end TailOp

/-! ### The base change of the Mixed language is a tail change -/

/-- The six rows one base change appends at row `q`, for a block that starts at row `j`. -/
def tail (j q : ℕ) : Pat :=
  [back j q, nodeRow j (q+1), readAt j q (q+2), nodeRow j (q+3), readAt j (q+2) (q+4),
    nodeRow j (q+5)]

theorem large_tail (T : ℕ → Pat) (j : ℕ) :
    largeRows T j = T j ++ tail j (j+(T j).length) := by
  simp [largeRows,capStep,movePosition,BOPath.Above.Product.attach,atBlock,extendBy,
    Product.placed,Product.relabel,pairAt,arityPair,tail,add_assoc]

theorem tail_lift {j q : ℕ} (g : 4 < j) (h : j < q) (d : ℕ) :
    liftAt q d (tail j q) = tail j (q+d) := by
  have a : sh q d j = j := if_pos h
  have e (i : ℕ) : sh q d (q+i) = q+i+d := if_neg (by omega)
  have e0 : sh q d q = q+d := if_neg (by omega)
  have s3 : sh q d 3 = 3 := if_pos (by omega)
  have s4 : sh q d 4 = 4 := if_pos (by omega)
  have s0 : sh q d 0 = 0 := if_pos (by omega)
  have s1 : sh q d 1 = 1 := if_pos (by omega)
  have s2 : sh q d 2 = 2 := if_pos (by omega)
  have j0 : j ≠ 0 := by omega
  simp only [liftAt,tail,List.map_cons,List.map_nil,mapRow,back,readAt,nodeRow,if_neg j0,
    a,e,e0,s0,s1,s2,s3,s4,add_assoc]
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and]
  omega

/-- `largeRows` with `largeOn`, as a tail change. -/
noncomputable def large : TailOp := ⟨tail,6,largeOn⟩

theorem large_op : large.op = largeRows := by
  funext T j
  exact (large_tail T j).symm

theorem large_sound : large.Sound where
  pos := by decide
  size _ _ := rfl
  again _ _ d g l := tail_lift g l d
  jumps g := by rw [large_op]; exact g.large
  fixes g x := ((large_mem g.normal g.eps).mp ⟨x,rfl⟩).1

/-- The rows of the diagonal over the Mixed base changes. -/
def diagRows (T : ℕ → Pat) (j : ℕ) : Pat :=
  T j ++ (tail j (j+(T j).length) ++ [nodeRow (j+(T j).length) (j+(T j).length+6)])

/-- The diagonal function: the common fixed points of all `stage F n`. -/
noncomputable def diagOn (F : O → O) : O → O := derivFamily fun i : ℕ => stage F i

theorem diagRows_eq : diagRows = large.diag.op := rfl
theorem diagOn_eq : diagOn = large.diag.on := rfl

/-- **The next constructor is supported.** -/
theorem diag_jumps (g : Jumps T F) : Jumps (diagRows T) (diagOn F) :=
  large_sound.diag.jumps g

theorem diag_range (g : Jumps T F) : x ∈ Set.range (diagOn F) ↔ ∀ n, stage F n x = x :=
  mem_range_derivFamily fun i => (support g i).normal

/-- **`H` is the first value of the diagonal function above `C`.** -/
theorem height_eq (g : Jumps T F) : height F = nextOf (diagOn F) coreBound := by
  have m := large_sound.next_mono g coreBound
  have e (n : ℕ) : nextOf (large.on^[n+1] F) coreBound = ceilingAt (stage F n) := by
    rw [Function.iterate_succ_apply']; rfl
  rw [diagOn_eq,large_sound.next_diag g]
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n => ?_)
  · rw [←e]
    exact Ordinal.le_iSup (fun n : ℕ => nextOf (large.on^[n] F) coreBound) (n+1)
  · refine (m (Nat.le_succ n)).trans ?_
    change nextOf (large.on^[n+1] F) coreBound ≤ _
    rw [e]
    exact Ordinal.le_iSup (fun n => ceilingAt (stage F n)) n

/-! ### The tape of rank `H` -/

/-- The tape: stem, the seed block, the base step, one base change, one limit row. -/
def peak (T : ℕ → Pat) : Pat := stem++(factorRows++diagRows T (slot factorRows))

theorem peak_block (g : Jumps T F) :
    Block (factorRows++diagRows T (slot factorRows)) (height F) := by
  rw [height_eq g]
  exact (diag_jumps g).step factor_block core_power (by decide)

theorem peak_valid (g : Jumps T F) : Valid (peak T) := (peak_block g).root.valid
theorem peak_stable (g : Jumps T F) : Stable (peak T) := (peak_block g).root.stable
theorem peak_rank (g : Jumps T F) : HasRankRaw (peak T) (height F) := (peak_block g).rank

/-- Every tape of the Mixed language has rank below `H`. -/
theorem language_below (g : Jumps T F) {U : Pat} {a : O} (h : InLanguage T U)
    (r : HasRankRaw U a) : a < height F := by
  obtain ⟨p,v,rfl⟩ := h
  rw [hasRankRaw_unique r (Mixed.exact g p v).block.rank]
  exact Mixed.below_height g p

theorem peak_outside (g : Jumps T F) : ¬InLanguage T (peak T) :=
  fun h => (language_below g h (peak_rank g)).false

/-- **`H` is attained** by a valid stable ranked tape, and by no tape of the Mixed language. -/
theorem attained (g : Jumps T F) :
    (∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (height F)) ∧
      ∀ U a, InLanguage T U → HasRankRaw U a → a < height F :=
  ⟨⟨_,peak_valid g,peak_stable g,peak_rank g⟩,fun _ _ => language_below g⟩

/-- **`H < U`**, with a whole `ε₀` block of room. -/
theorem stable_room (g : Jumps T F) : height F+ε₀ ≤ stableSup :=
  BOPath.Projection.extend_stable (peak_valid g) (peak_stable g) (peak_rank g)

theorem below_stable (g : Jumps T F) : height F < stableSup :=
  BOPath.Projection.below_stable (peak_valid g) (peak_stable g) (peak_rank g)

/-- **`R ≠ H`**: the Mixed language is not cofinal in the valid ranked tapes. -/
theorem below_all (g : Jumps T F) : height F < allRankSup :=
  (below_stable g).trans_le BOPath.Projection.stable_below

theorem all_room (g : Jumps T F) : height F+ε₀ ≤ allRankSup :=
  (stable_room g).trans BOPath.Projection.stable_below

/-- At the epsilon base the tape is these seventeen rows: the sixteen rows of rank `H₀` and
the limit row `(0,1,2,11,17,18)/3`. -/
theorem peak_rows : peak epsStep =
    [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
      ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),
      ([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),
      ([3,4,9,13,15,16],3),([0,1,2,9,16,17],3),([0,1,2,11,17,18],3)] := by decide

theorem epsilon_peak :
    Valid (peak epsStep) ∧ Stable (peak epsStep) ∧
      HasRankRaw (peak epsStep) (height fun x => ε_ x) :=
  ⟨peak_valid epsilon_jump,peak_stable epsilon_jump,peak_rank epsilon_jump⟩

/-! ### Above `H` -/

theorem height_stable {S : ℕ → Pat} {G : O → O} (g : Jumps S G) : height G ≤ stableSup := by
  apply Ordinal.iSup_le
  intro n
  have h := (support g n).large.step factor_block core_power (by decide)
  exact (BOPath.Projection.below_stable h.root.valid h.root.stable h.rank).le

/-- The Mixed language over the diagonal base is supported, and its height is strictly above
`H` and still at most `U`. -/
theorem beyond (g : Jumps T F) :
    height F < height (diagOn F) ∧ height (diagOn F) ≤ stableSup := by
  have j := diag_jumps g
  refine ⟨lt_of_le_of_lt ?_ (under_height j 0),height_stable j⟩
  have c := ceiling_spec j
  rw [height_eq g]
  exact (next_spec j.normal coreBound).2
    ⟨c.1.1,_,((large_mem j.normal j.eps).mp c.1.2).1⟩

/-- All finite iterates of the diagonal. -/
noncomputable def tower : ℕ → TailOp
  | 0 => large
  | k+1 => (tower k).diag

theorem tower_sound : ∀ k, (tower k).Sound
  | 0 => large_sound
  | k+1 => (tower_sound k).diag

/-- Every finite iterate of the diagonal is realised over the seed block by a valid stable
ranked tape: the tape of `H₀` followed by `k` limit rows with parent the first tail row. -/
theorem tower_block (g : Jumps T F) (k : ℕ) :
    Block (factorRows++(tower k).op T (slot factorRows))
      (nextOf ((tower k).on F) coreBound) :=
  ((tower_sound k).jumps g).step factor_block core_power (by decide)

end LogicUnity.CrossRepo.RoadRankA

#print axioms LogicUnity.CrossRepo.RoadRankA.TailOp.Sound.next_diag
#print axioms LogicUnity.CrossRepo.RoadRankA.TailOp.Sound.diag
#print axioms LogicUnity.CrossRepo.RoadRankA.large_sound
#print axioms LogicUnity.CrossRepo.RoadRankA.diag_jumps
#print axioms LogicUnity.CrossRepo.RoadRankA.height_eq
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_block
#print axioms LogicUnity.CrossRepo.RoadRankA.attained
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_outside
#print axioms LogicUnity.CrossRepo.RoadRankA.stable_room
#print axioms LogicUnity.CrossRepo.RoadRankA.below_all
#print axioms LogicUnity.CrossRepo.RoadRankA.all_room
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_rows
#print axioms LogicUnity.CrossRepo.RoadRankA.epsilon_peak
#print axioms LogicUnity.CrossRepo.RoadRankA.beyond
#print axioms LogicUnity.CrossRepo.RoadRankA.tower_block
