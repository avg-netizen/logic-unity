import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-! Second reading of `RoadCrossRootSevenRows` and of `block_back`. Scratch, no module. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
namespace ReadSeven
open Count
abbrev O := Ordinal.{0}
variable {P U V W : Pat} {x y α : O}

/-! 1. The tapes written out, and the walk. -/
def seven : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1),([3,4,7,8],1)]
def twinL : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,4,6,7],3),([0,1,2,4,7,8],3)]
example : sevenT = seven := by decide
example : Count.twinT = twinL := by decide
open Plain Plain.PlainMain in
theorem walk : follow (T 0) [.cut 6,.call 0,.call 0,.call 0,.call 0,.call 0] = some twinL := by decide +kernel
open Plain Plain.PlainMain in
/-- The name as data, in the sense of the main question: `.inr 6` is cut 6, `.inl 0` call 0. -/
theorem name_data : ofAddr sevenN = (0,[.inr 6,.inl 0,.inl 0,.inl 0,.inl 0,.inl 0]) := by decide
open Plain Plain.PlainMain in
theorem mine_name : IsName (0,[.inr 6,.inl 0,.inl 0,.inl 0,.inl 0,.inl 0]) ((ω:O)^(ω:O)^(3:O)) := name_data ▸ seven_isName seven_name.1
open Plain Plain.PlainMain in
theorem mine_low : (ω:O)^(ω:O)^(3:O) < Plain.H := (namesAll _).mp ⟨_,mine_name⟩
open Plain in
#eval do
  let mut P := T 0
  IO.println s!"T_0: {P.length} rows"
  for m in [Move.cut 6,.call 0,.call 0,.call 0,.call 0,.call 0] do
    match move P m with
    | some Q => P := Q; IO.println (" ".intercalate (P.map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}"))
    | none => IO.println "none"

/-! 2. Inside and outside. -/
/-- The block to which the call leads, a block of the class. -/
def cubeW : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)]
theorem step_cube : Raw.case (stem++cubeU) = .M ∧ M (stem++cubeU) = some (stem++cubeW) := by decide
theorem cubeW_in : Wide.BlkA cubeW := .leaf (.inr (wide_run (by decide +kernel)))
/-- If `cubeU` were a block of the class, `sevenT` would be in it; the converse is not used and not claimed. -/
theorem would_be (h : Wide.BlkA cubeU) : Wide.OrdA sevenT := Wide.BlkA.ordA (BlkG.self h (by decide))
/-- The same for any larger choice of leaves with `cubeU`: then the rows after the stem are a block. -/
theorem suffices_one {L : Pat → Prop} (h : L cubeU) : BlkG L (sevenT.drop 3) := BlkG.self (.leaf h) (by decide)
/-- Both calls keep the first six rows. -/
theorem keep6 : seven1.take 6 = sevenT.take 6 ∧ seven2.take 6 = sevenT.take 6 ∧ sevenT.take 6 = stem++cubeU := by decide

/-! 3. `block_back`: over which bases? -/
/-- What `Block` says: rows of an allowed form, and four facts on the one tape stem U. -/
theorem block_iff : Block U x ↔ Linked U ∧ (Valid (stem++U) ∧ Stable (stem++U) ∧ NoDel (stem++U)) ∧ HasRankRaw (stem++U) x :=
  ⟨fun h => ⟨h.linked,⟨h.root.valid,h.root.stable,h.root.free⟩,h.rank⟩,fun ⟨a,⟨b,c,d⟩,e⟩ => ⟨a,⟨b,c,d,_,e⟩,e⟩⟩
/-- The conditions of `block_back`. -/
structure Back (U W : Pat) : Prop where
  l : Linked U
  v : Valid (stem++U)
  s : Stable (stem++U)
  c : Raw.case (stem++U) = .M
  e : M (stem++U) = some (stem++W)
theorem back (b : Back U W) (h : Block W x) : Block U x := block_back b.l b.v b.s b.c b.e h
/-- A block of rank x adds x over every valid stable tape with a rank. -/
theorem over_base (h : Block U x) (v : Valid P) (s : Stable P) (r : HasRankRaw P α) : HasRankRaw (inflate P (Above.leaf++U)) (α+x) :=
  have p := h.powered
  add_isolated v s p.ok p.iso r p.rank
/-- **Not only over the stem**: over every valid stable tape P with a rank, U and W give the same rank. -/
theorem same_over (b : Back U W) (h : Block W x) (v : Valid P) (s : Stable P) (r : HasRankRaw P α) :
    HasRankRaw (inflate P (Above.leaf++U)) (α+x) ∧ HasRankRaw (inflate P (Above.leaf++W)) (α+x) := ⟨over_base (back b h) v s r,over_base h v s r⟩
/-- **And as a part of the operations of the class**: products on both sides, powers with U below and above, the self-power. -/
theorem same_ops (b : Back U W) (h : Block W x) (k : Block V y) (n : 0 < V.length) (m : 0 < U.length) (m' : 0 < W.length) :
    (Block (product V U) (y*x) ∧ Block (product V W) (y*x)) ∧ (Block (product U V) (x*y) ∧ Block (product W V) (x*y)) ∧
    (Block (layer 1 V U) (y^x) ∧ Block (layer 1 V W) (y^x)) ∧ (Block (layer 1 U V) (x^y) ∧ Block (layer 1 W V) (x^y)) ∧
    (Block (Calc.ready U) (x^x) ∧ Block (Calc.ready W) (x^x)) :=
  have u := back b h
  ⟨⟨k.mul u,k.mul h⟩,⟨u.mul k,h.mul k⟩,⟨k.opow u n,k.opow h n⟩,⟨u.opow k m,h.opow k m'⟩,⟨u.diagonal_rank m,h.diagonal_rank m'⟩⟩
/-- The bound that every block of `OrdA` has goes back too. -/
theorem same_low (b : Back U W) (h : ∃ x, Block W x ∧ x < height (fun a : O => ε_ a)) : ∃ x, Block U x ∧ x < height (fun a : O => ε_ a) := h.imp fun _ h => ⟨back b h.1,h.2⟩
/-- The conditions hold for `cubeU`. -/
theorem cube_back : Back cubeU cubeW :=
  ⟨cubeU_block.linked,cubeU_block.root.valid,cubeU_block.root.stable,step_cube.1,step_cube.2⟩

#print axioms walk
#print axioms mine_name
#print axioms mine_low
#print axioms cubeW_in
#print axioms would_be
#print axioms suffices_one
#print axioms same_over
#print axioms same_ops
#print axioms cube_back
end ReadSeven
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
