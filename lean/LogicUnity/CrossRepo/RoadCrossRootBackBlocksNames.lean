import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
/-!
# CROSS-ROOT: names for the blocks that go back over rule 5

The program `blkNm` of `RoadCrossRootOpsNames` with one more line: if rule 5 leads from `U` to `W`, the name of `W` is the name of `U` (the ranks are equal).

* `blkNF`, `clauseF`, **`nameF`**: the program, with a budget. `nameF_sound`: every answer is right, on every tape.
* `BlkF A`: the blocks of `BlkA A` with the operation `five`. The conditions at a product or a power are the old ones (both ranks in `Cl A`), and since
  the rank of `U` is that of `W`, they can be checked at `W`. `NamedF A` is the class of tapes; `NamedC.toF`: it contains `NamedC A`.
* **`nameF_halts`**: on `NamedF A` all large budgets give a name. `seven_named`: `sevenT` is in `NamedF tabS`, and it is not in `NamedC tabS`.

* `namesF_right`: one partial recursive function names the ranks on `NamedF tabS` and is never wrong. `ordB_test`: the same kind of statement for the test of `OrdB`.

The leaves are those of `OrdC`, as in `NamedC`; the wide blocks of `OrdA` are not among them.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' AtomsOk)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Joint (JointInput nameJ nameJ_sound nameJ_halts low_closed all_closed low_leaves)
namespace Back
variable {U V W P Q : Pat} {x y : O} {n k f c : ℕ} {i j : CutAddr} {A : ℕ → Pat}

/-! ## The program -/

def fiveN (rec : Pat → Option CutAddr) (U : Pat) : Option CutAddr := if preB U = true then (next5 U).bind rec else none

/-- **The name of the rank of a block**, with budget `f` and depth `k`. -/
def blkNF (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0, _ => none
  | k+1, U => ((((leafN f U).orElse fun _ => selfA A (blkNF A f k) f U).orElse
      fun _ => firstSome (cutA A (blkNF A f k) f 0 .mul U) U.length).orElse fun _ => firstSome (cutA A (blkNF A f k) f 1 .pow U) U.length).orElse
      fun _ => fiveN (blkNF A f k) U

/-- **Every answer is right.** -/
theorem blkNF_sound (ok : AtomsOk epsStep A) : ∀ k {U i}, blkNF A f k U = some i → ∃ x, Block U x ∧ CanAt i x
  | 0, _, _, h => by cases h
  | k+1, U, i, h => by
    have ih := @blkNF_sound ok k
    unfold blkNF at h
    rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · rcases Compose.Tm.orElse_cases h with h|h
        · rcases Compose.Tm.orElse_cases h with h|h
          · exact leafN_sound h
          · unfold selfA at h
            split at h
            swap; · cases h
            next q =>
            obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨x,bx,cx⟩ := ih ha
            refine ⟨_,?_,canO_some h (Compose.opR_sound ok epsilon_jump cx.1 cx.1 hm)⟩
            rw [q.2]; exact bx.diagonal_rank (List.length_pos_iff.mpr q.1)
        · obtain ⟨c,h⟩ := firstSome_some h
          exact cutA_sound ok ih mul_law h
      · obtain ⟨c,h⟩ := firstSome_some h
        exact cutA_sound ok ih pow_law h
    · unfold fiveN at h
      split at h
      swap; · cases h
      next p =>
      have p := preB_iff.mp p
      obtain ⟨W,e,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,m⟩ := next5_iff.mp e
      obtain ⟨x,b,d⟩ := ih h
      exact ⟨x,Count.block_back p.linked p.valid p.stable c m b,d⟩

/-! ## Where there is an answer -/

/-- The blocks of `BlkA A`, and backwards over rule 5. -/
inductive BlkF (A : ℕ → Pat) : Pat → Prop
  | leaf {U : Pat} (h : LeafC U) : BlkF A U
  | mul {U V : Pat} {x y : O} (u : BlkF A U) (v : BlkF A V) (a : Block U x) (b : Block V y) (hx : Compose.Cl A x) (hy : Compose.Cl A y) : BlkF A (product U V)
  | pow {U V : Pat} {x y : O} (u : BlkF A U) (v : BlkF A V) (a : Block U x) (b : Block V y) (hx : Compose.Cl A x) (hy : Compose.Cl A y) (l : U ≠ []) :
      BlkF A (layer 1 U V)
  | self {U : Pat} {x : O} (u : BlkF A U) (a : Block U x) (hx : Compose.Cl A x) (l : U ≠ []) : BlkF A (Calc.ready U)
  | five {U W : Pat} (p : Pre U) (s : Five U W) (w : BlkF A W) : BlkF A U

theorem BlkF.of (h : BlkA A U) : BlkF A U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b hx hy
  | pow _ _ a b hx hy l u v => exact .pow u v a b hx hy l
  | self _ a hx l u => exact .self u a hx l

/-- They are blocks of `OrdB`. -/
theorem BlkF.toB (h : BlkF A U) : BlkB U := by
  induction h with
  | leaf h => exact .leaf (.inl h)
  | mul _ _ _ _ _ _ u v => exact .mul u v
  | pow _ _ _ _ _ _ l u v => exact .pow u v l
  | self _ _ _ l u => exact .self u l
  | five p s _ w => exact .five p s w

/-- All large depths and budgets give a name. -/
def HitF (A : ℕ → Pat) (U : Pat) : Prop := ∃ N, ∀ k f, N ≤ k → N ≤ f → (blkNF A f k U).isSome = true

/-- The answer does not depend on depth and budget. -/
theorem HitF.settle (ok : AtomsOk epsStep A) (h : HitF A U) (b : Block U x) : ∃ i, CanAt i x ∧ ∃ N, ∀ k f, N ≤ k → N ≤ f → blkNF A f k U = some i := by
  have r : ∀ {k f i}, blkNF A f k U = some i → CanAt i x := fun h => by
    obtain ⟨y,b',c⟩ := blkNF_sound ok _ h
    exact hasRankRaw_unique b'.rank b.rank ▸ c
  obtain ⟨N,h⟩ := h
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N N le_rfl le_rfl)
  refine ⟨i,r e,N,fun k f l m => ?_⟩
  obtain ⟨j,e'⟩ := Option.isSome_iff_exists.mp (h k f l m)
  rw [e',(r e').unique (r e)]

theorem cutF_hit (ok : AtomsOk epsStep A) {p : ℕ} (o : Compose.Op) (u : HitF A V) (v : HitF A W) (a : Block V x) (b : Block W y)
    (hx : Compose.Cl A x) (hy : Compose.Cl A y) (lv : V ≠ []) (lw : W ≠ []) :
    ∃ N, ∀ k f, N ≤ k → N ≤ f → (firstSome (cutA A (blkNF A f k) f p o (layer p V W)) (layer p V W).length).isSome = true := by
  have vp := List.length_pos_iff.mpr lv
  have wp := List.length_pos_iff.mpr lw
  have ln := Compose.Tm.lay_len p V W
  obtain ⟨tk,dr⟩ := lay_parts p V W
  obtain ⟨i,ci,N,s⟩ := u.settle ok a
  obtain ⟨j,cj,M,t⟩ := v.settle ok b
  obtain ⟨K,q⟩ := opR_can ok o ci cj hx hy
  refine ⟨max N (max M K),fun k f hk hf => firstSome_hits (c:=V.length) ?_ (by omega)⟩
  unfold cutA
  rw [tk,dr,if_pos ⟨⟨vp,by omega⟩,rfl⟩,s k f (by omega) (by omega),t k f (by omega) (by omega)]
  exact q f (by omega)

theorem BlkF.hit (ok : AtomsOk epsStep A) (h : BlkF A U) : HitF A U := by
  induction h with
  | leaf h =>
    obtain ⟨N,a⟩ := leafN_halts h
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some' (orElse_some' (orElse_some' (orElse_some' (a f (by omega)))))
  | @mul V W _ _ _ _ a b hx hy u v =>
    rcases eq_or_ne V [] with rfl|lv
    · have e : product [] W = W := by
        simp only [product,liftAt,List.nil_append,List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl|lw
    · rwa [show product V [] = V by simp [product,liftAt]]
    rw [← layer_mul]
    obtain ⟨N,q⟩ := cutF_hit ok (p:=0) .mul u v a b hx hy lv lw
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some' (orElse_some' (orElse_some (q k f (by omega) (by omega))))
  | @pow V W _ _ _ _ a b hx hy lv u v =>
    rcases eq_or_ne W [] with rfl|lw
    · rwa [Compose.Tm.layer_nil]
    obtain ⟨N,q⟩ := cutF_hit ok (p:=1) .pow u v a b hx hy lv lw
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some' (orElse_some (q k f (by omega) (by omega)))
  | @self V _ _ a hx lv u =>
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    obtain ⟨i,ci,N,s⟩ := u.settle ok a
    obtain ⟨K,q⟩ := opR_can ok .pow ci ci hx hx
    refine ⟨max N K+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    refine orElse_some' (orElse_some' (orElse_some' (orElse_some ?_)))
    unfold selfA
    rw [e,if_pos ⟨lv,rfl⟩,s k f (by omega) (by omega)]
    exact q f (by omega)
  | five p s _ w =>
    obtain ⟨N,q⟩ := w
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    refine orElse_some ?_
    unfold fiveN
    rw [if_pos (preB_iff.mpr p),next5_iff.mpr s]
    exact q k f (by omega) (by omega)

/-! ## Names of tapes -/

/-- The depth is the budget, since rule 5 makes tapes longer. -/
def clauseF (A : ℕ → Pat) : Joint.Clause := fun f P => (clauseK f P).orElse fun _ => if P = stem ++ P.drop 3 then blkNF A f f (P.drop 3) else none

theorem clauseF_sound (ok : AtomsOk epsStep A) (h : clauseF A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Compose.Tm.orElse_cases h with h|h
  · exact clauseK_sound h
  · split at h
    next e =>
      obtain ⟨x,b,c⟩ := blkNF_sound ok _ h
      exact ⟨x,by rw [e]; exact b.rank,c.1⟩
    next => cases h

/-- The leaves with a name. -/
def WideF (A : ℕ → Pat) (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkF A U

theorem clauseF_settles (ok : AtomsOk epsStep A) (v : Valid P) (h : WideF A P) : Some' fun f => clauseF A f P := by
  rcases h with h|⟨U,rfl,h⟩
  · obtain ⟨N,a⟩ := clauseK_settles v h
    exact ⟨N,fun f l => orElse_some' (a f l)⟩
  · obtain ⟨N,a⟩ := h.hit ok
    refine ⟨N,fun f l => orElse_some ?_⟩
    rw [show (stem++U).drop 3 = U from rfl,if_pos rfl]
    exact a f f l l

/-- **A name of the rank of a tape**, with a budget. -/
def nameF (A : ℕ → Pat) : ℕ → Pat → Option CutAddr := nameJ (clauseF A)

/-- **Every answer is right**, on every tape. -/
theorem nameF_sound (ok : AtomsOk epsStep A) (h : nameF A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound all_closed (fun _ h => clauseF_sound ok h) trivial h

/-- The tapes with a name relative to the table. -/
abbrev NamedF (A : ℕ → Pat) (P : Pat) : Prop := JointInput (WideF A) P

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.NamedC.toF (h : NamedC A P) : NamedF A P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,.of h⟩
theorem NamedF.toB (h : NamedF A P) : OrdB P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,h.toB⟩

/-- **On this class all large budgets give a name.** -/
theorem nameF_halts (ok : AtomsOk epsStep A) (h : NamedF A P) : Some' fun f => nameF A f P := by
  have l := OrdB.low (NamedF.toB h)
  exact nameJ_halts (g:=clauseF A) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideF A P) low_closed
    (fun _ h => clauseF_sound ok h) (fun h => clauseF_settles ok h.1 h.2.2) (low_leaves h l) l

/-- **`sevenT` is in the new class for the standard table**; it is not in the old one. -/
theorem seven_named : NamedF tabS Count.sevenT ∧ ¬ NamedC tabS Count.sevenT := by
  have low : (ω:O)^(3:O) < ε_ (ε₀) := by
    have h := (isNormal_opow one_lt_omega0).strictMono (show (3:O) < ε₀ from (natCast_lt_omega0 3).trans (omega0_lt_epsilon 0))
    refine (show (ω:O)^(3:O) < ε₀ by simpa using h).trans_le ?_
    exact base_step.normal.monotone zero_le
  have c : BlkF tabS Count.cubeU := .five (W:=[([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)])
    (Pre.of Count.cubeU_block) ⟨by decide,by decide⟩ (.leaf (leafCB_iff.mp (by rw [← Wide.leafBF_eq]; decide +kernel)))
  refine ⟨.extra Count.sevenT_spec.2.1 (.inr ⟨Calc.ready Count.cubeU,rfl,.self c Count.cubeU_block (cl_seed.1 _ low) (by decide)⟩),fun h => ?_⟩
  exact Count.sevenT_spec.2.2.2.2 (Wide.OrdC.toA h.toC)
end Back
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

/-! ## The programs are computable -/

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
private abbrev O := Ordinal.{0}
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

@[rcomp] theorem c_Back_preB : Computable fun p : Pat => @Back.preB p := by comp
@[rcomp] theorem c_Back_next5 : Computable fun p : Pat => @Back.next5 p := by comp
@[rcomb] theorem r_Back_fiveN {f1 : γ → Pat → Option Walk.CutAddr} {a3 : γ → Pat} (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Back.fiveN (f1 c) (a3 c) := by rel
@[rcomb] theorem r_Back_blkNF {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Back.blkNF (f0 c) (a1 c) (a2 c) (a3 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Back.blkNF (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Back_clauseF {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Back.clauseF (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Back_nameF {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Back.nameF (f0 c) (a1 c) (a2 c) := by rel

@[rcomb] theorem r_Back_selfT {f0 : γ → Pat → Ans3} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Back.selfT (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Back_rightT {f0 : γ → Pat → Ans3} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Back.rightT (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Back_cutT {f0 : γ → Pat → Ans3} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Back.cutT (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Back_fiveT {f0 : γ → Pat → Ans3} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Back.fiveT (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Back_blkT {f0 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Back.blkT (f0 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Back.blkT (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Back_stepB {a : γ → Ans3} {f0 : γ → Pat → Ans3} {a1 : γ → Pat} (h : RC F I R a) (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Back.stepB (a c) (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Back_askP {f0 : γ → ℕ → Pat → Ans3} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Back.askP (f0 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Back.askP (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
end

/-- `leafP` in plain form. -/
theorem leafP_plain : Back.leafP Wide.leafAB = fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then Back.blkT (fun U => leafCB U || (rdP U).isSome) k (P.drop 3) else some false := by
  funext k P
  rw [Back.leafP,Tool.leafKR_eq,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
theorem inB_computable : Computable₂ Back.inB := by
  have h : Computable fun p : ℕ × Pat => Back.askP (fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then Back.blkT (fun U => leafCB U || (rdP U).isSome) k (P.drop 3) else some false) p.1 p.2 := by comp
  unfold Back.inB
  rw [leafP_plain]
  exact h
/-- **One partial recursive test for `OrdB`**: it halts on every valid tape with a rank, and its answer is right on every tape. -/
theorem ordB_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ Back.OrdB P := by
  refine ⟨run Back.inB,run_partrec inB_computable,fun P v r => ?_,fun P b m => ?_⟩
  · obtain ⟨N,h⟩ := Back.inB_halts v r
    obtain ⟨_,m,_⟩ := run_spec ⟨N,h N le_rfl⟩
    exact Part.dom_iff_mem.mpr ⟨_,m⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    cases b with
    | true => exact ⟨fun _ => Back.inB_yes h,fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h),fun c => absurd c (Back.inB_no h)⟩

/-- **The translator is computable.** -/
theorem nameF_computable : Computable₂ (Back.nameF tabS) := by
  have h : Computable fun p : ℕ × Pat => Back.nameF (fun n => tabS n) p.1 p.2 := by comp
  exact h
theorem namedF_known : NamesBy (Back.NamedF tabS) (run (Back.nameF tabS)) := fun P x k _ r _ => by
  obtain ⟨N,a⟩ := Back.nameF_halts tabS_ok k
  obtain ⟨i,m,j,e⟩ := run_spec ⟨N,a N le_rfl⟩
  obtain ⟨_,y,s,d⟩ := Back.nameF_sound tabS_ok e
  exact ⟨i,m,hasRankRaw_unique s r ▸ d⟩
/-- **One partial recursive function names the ranks on `NamedF tabS`**, and it never returns a wrong name, on any tape. -/
theorem namesF_right : ∃ f : Pat →. CutAddr, Partrec f ∧ NamesBy (Back.NamedF tabS) f ∧ ∀ P, ∀ i ∈ f P, Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  ⟨_,run_partrec nameF_computable,namedF_known,fun _ _ m => let ⟨_,h⟩ := Nat.rfindOpt_spec m; Back.nameF_sound tabS_ok h⟩
theorem namesF : Names (Back.NamedF tabS) := ⟨_,run_partrec nameF_computable,namedF_known⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.nameF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.nameF_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.seven_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.namesF_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.ordB_test
