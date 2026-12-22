import LogicUnity.CrossRepo.RoadRankADiagonal

/-!
# One limit row closes any copy chain of sound tail changes

`RoadRankADiagonal` closes the finite iterates of one tail change.  The same argument closes
any sequence `Ψ n` of sound tail changes whose rows are a fixed head followed by `n` literal
copies of a fixed unit, as soon as the functions have decreasing ranges.

* `family_next`: for normal `G n` with `G n` fixing the range of `G (n+1)`, the first common
  fixed point above `z` is the supremum of the first values above `z`.
* `TailOp.Chain.limit_sound`: **the limit of a copy chain is a sound tail change**: rows
  `head ++ unit ++ [limit row with parent the first unit row]`, function `derivFamily`.
* `tower_chain`, `second_sound`: the finite iterates of the diagonal form such a chain, so
  the second diagonal (over the number of diagonals) is supported, by two limit rows.
-/

namespace LogicUnity.CrossRepo.RoadRankA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open RawTransientClosure (copies_one)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {X : Pat} {z x : O} {n k m : ℕ}

section family
variable {G : ℕ → O → O}

theorem family_anti (fx : ∀ i x, G i (G (i+1) x) = G (i+1) x) (l : k ≤ m)
    (r : x ∈ Set.range (G m)) : x ∈ Set.range (G k) := by
  induction m, l using Nat.le_induction with
  | base => exact r
  | succ m _ ih =>
    obtain ⟨y,rfl⟩ := r
    exact ih ⟨_,fx m y⟩

theorem family_fixed (fx : ∀ i x, G i (G (i+1) x) = G (i+1) x) (l : k < m)
    (r : x ∈ Set.range (G m)) : G k x = x := by
  obtain ⟨y,rfl⟩ := family_anti fx (Nat.succ_le_of_lt l) r
  exact fx k y

theorem family_mono (nor : ∀ i, IsNormal (G i)) (fx : ∀ i x, G i (G (i+1) x) = G (i+1) x)
    (z : O) : Monotone fun n : ℕ => nextOf (G n) z := by
  apply monotone_nat_of_le_succ
  intro n
  have a := next_spec (nor (n+1)) z
  exact (next_spec (nor n) z).2 ⟨a.1.1,family_anti fx (Nat.le_succ n) a.1.2⟩

theorem family_next (nor : ∀ i, IsNormal (G i)) (fx : ∀ i x, G i (G (i+1) x) = G (i+1) x)
    (z : O) : nextOf (derivFamily G) z = ⨆ n : ℕ, nextOf (G n) z := by
  have a := next_spec (isNormal_derivFamily G) z
  have le (n : ℕ) : nextOf (G n) z ≤ ⨆ n : ℕ, nextOf (G n) z :=
    Ordinal.le_iSup (fun n : ℕ => nextOf (G n) z) n
  refine le_antisymm (a.2 ⟨(next_spec (nor 0) z).1.1.trans_le (le 0),?_⟩) ?_
  · apply (mem_range_derivFamily nor).mpr
    intro i
    refine le_antisymm ?_ (nor i).strictMono.le_apply
    rw [(nor i).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have p := (next_spec (nor (max n (i+1))) z).1.2
    have q := family_fixed fx (show i < max n (i+1) by omega) p
    exact ((nor i).monotone (family_mono nor fx z (le_max_left n (i+1)))).trans
      (q.le.trans (le _))
  · apply Ordinal.iSup_le
    intro n
    have f := (mem_range_derivFamily nor).mp a.1.2 n
    exact (next_spec (nor n) z).2 ⟨a.1.1,_,f⟩

end family

namespace TailOp
variable {Ψ : ℕ → TailOp} {A V : ℕ → ℕ → Pat} {a v : ℕ}

/-- A copy chain: the `n`-th change appends the head `A` and `n` literal copies of the unit
`V`, and each function fixes the values of the next. -/
structure Chain (Ψ : ℕ → TailOp) (A V : ℕ → ℕ → Pat) (a v : ℕ) : Prop where
  sound : ∀ n, (Ψ n).Sound
  headLen : ∀ j q, (A j q).length = a
  unitLen : ∀ j q, (V j q).length = v
  pos : 0 < v
  rows : ∀ n j q, 4 < j → j < q →
    (Ψ n).rows j q = A j q ++ RawTransientClosure.copies (q+a) (V j q) n
  nested : ∀ {T : ℕ → Pat} {F : O → O}, Jumps T F →
    ∀ n x, (Ψ n).on F ((Ψ (n+1)).on F x) = (Ψ (n+1)).on F x

/-- The limit of a chain: head, one unit, and a limit row with parent the first unit row. -/
noncomputable def limit (Ψ : ℕ → TailOp) (A V : ℕ → ℕ → Pat) (a v : ℕ) : TailOp where
  rows j q := A j q ++ V j q ++ [nodeRow (q+a) (q+a+v)]
  len := a+v+1
  on F := derivFamily fun i : ℕ => (Ψ i).on F

theorem Chain.one (c : Chain Ψ A V a v) {j q : ℕ} (g : 4 < j) (l : j < q) :
    (Ψ 1).rows j q = A j q ++ V j q := by
  rw [c.rows 1 j q g l,copies_one]

theorem Chain.fixed (c : Chain Ψ A V a v) (g : Jumps T F) (x : O) :
    F ((limit Ψ A V a v).on F x) = (limit Ψ A V a v).on F x := by
  have f : (Ψ 0).on F ((limit Ψ A V a v).on F x) = (limit Ψ A V a v).on F x :=
    derivFamily_fp (f := fun i : ℕ => (Ψ i).on F) (i := 0) ((c.sound 0).jumps g).normal x
  rw [←f]
  exact (c.sound 0).fixes g _

theorem Chain.segment (c : Chain Ψ A V a v) (g : Jumps T F) :
    Segment ((limit Ψ A V a v).op T) := by
  have s := g.toSegment
  have split (j : ℕ) (w : 4 < j) : (limit Ψ A V a v).op T j =
      (Ψ 1).op T j ++ [nodeRow (j+(T j).length+a) (j+(T j).length+a+v)] := by
    have p := s.pos w
    simp only [op,limit,c.one w (show j < j+(T j).length by omega),List.append_assoc]
  constructor
  · intro j w
    obtain ⟨R,e⟩ := s.head _ w
    unfold op
    rw [e]
    exact ⟨_,rfl⟩
  intro j w c' e l d
  have t := ((c.sound 1).jumps g).toSegment.shift j w c' e l d
  have len : (T (j+d)).length = (T j).length := by rw [←s.shift j w c' e l d,lift_len]
  rw [split j w,split (j+d) (by omega),lift_append,t,len,
    lift_row (by omega : 3 ≤ c') (by omega : 3 ≤ j+(T j).length+a)
      (by omega : c' ≤ j+(T j).length+a+v),
    sh,if_neg (by omega : ¬j+(T j).length+a < c')]
  congr 3 <;> omega

theorem Chain.takes (c : Chain Ψ A V a v) (g : Jumps T F) :
    Takes ((limit Ψ A V a v).op T) ((limit Ψ A V a v).on F) := by
  intro X z b e l
  have w := slot_gt l
  have p := g.toSegment.pos w
  have lt : slot X < slot X+(T (slot X)).length := by omega
  let U := X++T (slot X)++A (slot X) (slot (X++T (slot X)))
  let W := V (slot X) (slot (X++T (slot X)))
  have su : slot U = slot X+(T (slot X)).length+a := by
    simp only [U,slot_add,c.headLen]
  have seq (n : ℕ) : sequence U W n = X++(Ψ n).op T (slot X) := by
    simp only [Product.sequence,TailOp.op,c.rows n _ _ w lt,U,W,slot_add,List.length_append,
      c.headLen,List.append_assoc,Nat.add_assoc]
  have blk (n : ℕ) : Block (sequence U W n) (nextOf ((Ψ n).on F) z) := by
    rw [seq]
    exact ((c.sound n).jumps g).step b e l
  have one := blk 1
  rw [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] at one
  have nor : ∀ i : ℕ, IsNormal ((Ψ i).on F) := fun i => ((c.sound i).jumps g).normal
  have cl : X++(limit Ψ A V a v).op T (slot X) = closeAt U W := by
    simp only [closeAt,op,limit,U,W,slot_add,List.length_append,c.headLen,c.unitLen,
      List.append_assoc,Nat.add_assoc]
  rw [cl]
  change Block (closeAt U W) (nextOf (derivFamily fun i : ℕ => (Ψ i).on F) z)
  rw [family_next nor (c.nested g),←dyadic_subseq (family_mono nor (c.nested g) z)]
  exact Block.close one (by rw [c.unitLen]; exact c.pos) fun m => blk _

/-- **The limit of a copy chain of sound tail changes is a sound tail change.** -/
theorem Chain.limit_sound (c : Chain Ψ A V a v) : (limit Ψ A V a v).Sound where
  pos := Nat.succ_pos _
  size j q := by simp [limit,c.headLen,c.unitLen,Nat.add_assoc]
  again j q d g l := by
    have r := (c.sound 1).again j q d g l
    rw [c.one g l,c.one g (by omega)] at r
    change liftAt q d (A j q ++ V j q ++ [nodeRow (q+a) (q+a+v)]) =
      A j (q+d) ++ V j (q+d) ++ [nodeRow (q+d+a) (q+d+a+v)]
    rw [lift_append,r,
      lift_row (by omega : 3 ≤ q) (by omega : 3 ≤ q+a) (by omega : q ≤ q+a+v),
      sh,if_neg (by omega : ¬q+a < q)]
    congr 3 <;> omega
  jumps {T F} g := by
    refine ⟨c.segment g,isNormal_derivFamily _,?_,c.takes g⟩
    intro x
    rw [←c.fixed g x]
    exact g.eps _
  fixes {T F} g x := c.fixed g x

end TailOp

/-! ### The finite iterates of the diagonal form a copy chain -/

theorem tower_len (n : ℕ) : (tower n).len = 6+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (tower n).len+1 = _; omega

theorem tower_rows (n : ℕ) {j q : ℕ} (l : 4 < q) :
    (tower n).rows j q = tail j q ++ RawTransientClosure.copies (q+6) [nodeRow q (q+6)] n := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ n ih =>
    change (tower n).rows j q ++ [nodeRow q (q+(tower n).len)] = _
    have e := lift_row (s:=q+6) (d:=n) (i:=q) (j:=q+6) (by omega) (by omega) le_rfl
    rw [sh,if_pos (by omega : q < q+6)] at e
    have f : RawTransientClosure.copies (q+6) [nodeRow q (q+6)] (n+1) =
        RawTransientClosure.copies (q+6) [nodeRow q (q+6)] n ++
          liftAt (q+6) n [nodeRow q (q+6)] := by
      simp [RawTransientClosure.copies,liftAt]
    rw [ih,tower_len,f,e,List.append_assoc,Nat.add_assoc]

theorem tower_chain :
    TailOp.Chain tower tail (fun _ q => [nodeRow q (q+6)]) 6 1 where
  sound := tower_sound
  headLen _ _ := rfl
  unitLen _ _ := rfl
  pos := Nat.one_pos
  rows n j q g l := tower_rows n (by omega)
  nested {T F} g n x :=
    derivFamily_fp (f := fun i : ℕ => (tower n).on^[i] F) (i := 1)
      ((tower_sound n).jumps g).normal x

/-- The second diagonal, over the number of diagonals: rows
`tail ++ [limit row at q, limit row at q+6]`. -/
noncomputable def second : TailOp :=
  TailOp.limit tower tail (fun _ q => [nodeRow q (q+6)]) 6 1

theorem second_sound : second.Sound := tower_chain.limit_sound

/-- The second diagonal is realised over the seed block; its rank is the supremum of the
ranks of all finite iterates of the diagonal. -/
theorem second_block (g : Jumps T F) :
    Block (factorRows++second.op T (slot factorRows))
      (⨆ k : ℕ, nextOf ((tower k).on F) coreBound) := by
  have h := (second_sound.jumps g).step factor_block core_power (by decide)
  rwa [show second.on F = derivFamily fun i : ℕ => (tower i).on F from rfl,
    family_next (fun i => ((tower_sound i).jumps g).normal) (tower_chain.nested g)] at h

/-- At the epsilon base: the sixteen rows of rank `H₀` and two limit rows. -/
theorem second_rows : stem++(factorRows++second.op epsStep (slot factorRows)) =
    [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
      ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),
      ([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),
      ([3,4,9,13,15,16],3),([0,1,2,9,16,17],3),([0,1,2,11,17,18],3),([0,1,2,17,18,19],3)] := by
  decide

end LogicUnity.CrossRepo.RoadRankA

#print axioms LogicUnity.CrossRepo.RoadRankA.family_next
#print axioms LogicUnity.CrossRepo.RoadRankA.TailOp.Chain.limit_sound
#print axioms LogicUnity.CrossRepo.RoadRankA.tower_chain
#print axioms LogicUnity.CrossRepo.RoadRankA.second_sound
#print axioms LogicUnity.CrossRepo.RoadRankA.second_block
#print axioms LogicUnity.CrossRepo.RoadRankA.second_rows
