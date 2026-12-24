import LogicUnity.CrossRepo.RoadCrossRootOrdETest
import LogicUnity.CrossRepo.RoadCrossRootBackBlocksNames
/-!
# CROSS-ROOT: the test for `OrdE` as one partial recursive function

`uni`: both searches of `RoadCrossRootOrdETest` as one function, with a mark for the kind.

* **`ordE_test`**: a partial recursive function that halts on every valid tape with a rank and answers rightly whether the tape is in `OrdE`, on every tape where it halts.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open RawMacroLeaves (Ranked)
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open
open Compose.Tm (unlayer)
namespace ETp
variable (rb : Pat → Ans3) (rw' : Pat → Pat → Ans3)
def partT (p : ℕ) (A V : Pat) : Ans3 := if V ≠ [] ∧ V = relabel p A.length (unlayer p A.length V) then rb (unlayer p A.length V) else some false
def catT (A V : Pat) (i : ℕ) : Ans3 := if 0 < i then (rw' A (V.take i)).bind fun b => if b = true then rw' (A ++ V.take i) (V.drop i) else some false else some false
def capT (A V : Pat) : Ans3 := if V.dropLast ≠ [] ∧ V = V.dropLast ++ [nodeRow (slot A) (slot A + V.dropLast.length)] then rw' A V.dropLast else some false
def lapT (A V : Pat) : Ans3 := if V.dropLast.dropLast ≠ [] ∧ V = V.dropLast.dropLast ++ [nodeRow (slot A) (slot A + V.dropLast.dropLast.length)] ++
  [nodeRow (slot A + V.dropLast.dropLast.length) (slot A + V.dropLast.dropLast.length + 1)] then rw' A V.dropLast.dropLast else some false
def stepW (A V : Pat) : Ans3 := if V = [BOGainMultiplication.stub (slot A)] then some true else
    (partT rb 0 A V).or fun _ => (partT rb 1 A V).or fun _ => (capT rw' A V).or fun _ => (lapT rw' A V).or fun _ => anyT (fun i => catT rw' A V i) V.length
def cutT (U : Pat) (i : ℕ) : Ans3 := if 0 < i then (rw' (U.take i) (U.drop i)).bind fun b => if b = true then rb (U.take i) else some false else some false
def stepB (lf : Pat → Bool) (U : Pat) : Ans3 :=
  if Back.preB U = true then if lf U = true then some true else (anyT (fun i => cutT rb rw' U i) U.length).or fun _ => Back.fiveT rb U else some false
/-- Both searches in one: `(true,_,U)` asks for a block, `(false,A,V)` for a word. -/
def uni (lf : Pat → Bool) : ℕ → Bool × Pat × Pat → Ans3
  | 0, _ => none
  | k+1, q => if q.1 = true then stepB (fun U => uni lf k (true,[],U)) (fun A V => uni lf k (false,A,V)) lf q.2.2
      else stepW (fun U => uni lf k (true,[],U)) (fun A V => uni lf k (false,A,V)) q.2.1 q.2.2

theorem uni_eq (lf : Pat → Bool) : ∀ k, (fun U => uni lf k (true,[],U)) = OrdETest.blk lf k ∧ (fun A V => uni lf k (false,A,V)) = OrdETest.wrd lf k
  | 0 => ⟨rfl,rfl⟩
  | k+1 => by
    obtain ⟨a,b⟩ := uni_eq lf k
    constructor
    · funext U
      rw [uni,if_pos rfl,a,b]; rfl
    · funext A V
      rw [uni,if_neg (by simp),a,b]; rfl
end ETp
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomb] theorem r_ETp_partT {f0 : γ → Pat → Ans3} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @ETp.partT (f0 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_ETp_catT {f2 : γ → Pat → Pat → Ans3} {a0 : γ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @ETp.catT (f2 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_ETp_capT {f2 : γ → Pat → Pat → Ans3} {a0 : γ → Pat} {a1 : γ → Pat} (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @ETp.capT (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_ETp_lapT {f2 : γ → Pat → Pat → Ans3} {a0 : γ → Pat} {a1 : γ → Pat} (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @ETp.lapT (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_ETp_stepW {f0 : γ → Pat → Ans3} {f2 : γ → Pat → Pat → Ans3} {a0 : γ → Pat} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @ETp.stepW (f0 c) (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_ETp_cutT {f0 : γ → Pat → Ans3} {f2 : γ → Pat → Pat → Ans3} {a0 : γ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @ETp.cutT (f0 c) (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_ETp_stepB {f0 : γ → Pat → Ans3} {f2 : γ → Pat → Pat → Ans3} {f3 : γ → Pat → Bool} {a0 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h2 : RC F (fun p : γ × (Pat × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (h3 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f3 p.1 p.2) (k0 : RC F I R a0) : RC F I R fun c => @ETp.stepB (f0 c) (f2 c) (f3 c) (a0 c) := by rel
@[rcomb] theorem r_ETp_uni {f3 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Bool × Pat × Pat} (h3 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f3 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @ETp.uni (f3 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × Bool × Pat × Pat) => I p.1) (fun p => R p.1) fun p => @ETp.uni (f3 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
end
theorem blkAQ_plain : Wide.blkAQ = fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U := by
  funext U
  rw [Wide.blkAQ,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
theorem leafE_plain : OrdETest.leafP Wide.blkAQ = fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then
    ETp.uni (fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U) k (true,[],P.drop 3) else some false := by
  funext k P
  rw [OrdETest.leafP,Tool.leafKR_eq,← blkAQ_plain,← (ETp.uni_eq _ k).1]
theorem inE_computable : Computable₂ OrdETest.inE := by
  have h : Computable fun p : ℕ × Pat => Back.askP (fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then
      ETp.uni (fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U) k (true,[],P.drop 3) else some false) p.1 p.2 := by comp
  unfold OrdETest.inE
  rw [leafE_plain]
  exact h
/-- **One partial recursive test for `OrdE`**: it halts on every valid tape with a rank, and its answer is right on every tape. -/
theorem ordE_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OutsideFour.OrdE P := by
  refine ⟨run OrdETest.inE,run_partrec inE_computable,fun P v r => ?_,fun P b m => ?_⟩
  · obtain ⟨N,h⟩ := OrdETest.inE_halts v r
    obtain ⟨_,m,_⟩ := run_spec ⟨N,h N le_rfl⟩
    exact Part.dom_iff_mem.mpr ⟨_,m⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    cases b with
    | true => exact ⟨fun _ => OrdETest.inE_yes h,fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h),fun c => absurd c (OrdETest.inE_no h)⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.ordE_test
