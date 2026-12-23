import LogicUnity.CrossRepo.RoadCrossRootOpsUnique
import LogicUnity.CrossRepo.RoadCrossRootBasesTimes

/-!
# CROSS-ROOT: names for the tapes of the common class, relative to a table of epsilon numbers

A *table* `A` (`AtomsOk epsStep A`, from `BasesPower`) lists blocks of epsilon rank; `Cl A` is the least set with 0 and their ranks, closed under
sum and ω^x. Products and powers of names are computed by `opR`, which answers exactly if both ordinals are in `Cl A`.
* `BlkA A U`: blocks built from the leaves of `BlkC` by products, powers and self-powers whose two ranks are in `Cl A`.
* `nameCl A f P`: a name, with budget `f`. **`nameCl_sound`**: right on every tape. **`nameCl_halts`**: there is an answer on `NamedC A`: the class with
  `BlkA A` in place of `BlkC`. It contains `OrdK` (`OrdK.named`), and the tapes over products and powers of leaves with rank in `Cl A` (`BlkG.named`).
* `cl_seed`: for the standard table these are at least the leaves with rank below `ε_(ε₀)` and the seed.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' AtomsOk Cl opR opR_sound opR_settles opR_only cl_op atomTab atomTab_ok opens_eps posBase cl_low cl_pos cl_eps)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Joint (JointInput nameJ nameJ_sound nameJ_halts SoundOn SettlesOn low_closed all_closed low_leaves)
variable {U V W P Q : Pat} {x y z : O} {n k f c : ℕ} {i j : CutAddr} {A : ℕ → Pat}

/-! ## Canonical answers -/

/-- The canonical name, or nothing if the walk does not exist. -/
def canO (i : CutAddr) : Option CutAddr := if h : isName i = true then some (canN i h) else none

/-- `i` is the canonical name of `x`. -/
def CanAt (i : CutAddr) (x : O) : Prop := denotesE epsStep i x ∧ ∃ j h, i = canN j h

theorem CanAt.unique (h : CanAt i x) (k : CanAt j x) : i = j := by
  obtain ⟨d,i',hi,rfl⟩ := h
  obtain ⟨e,j',hj,rfl⟩ := k
  obtain ⟨a,da⟩ := isName_iff.mp hi
  obtain ⟨b,db⟩ := isName_iff.mp hj
  obtain rfl := denotesE_unique (canN_spec hi da) d
  obtain rfl := denotesE_unique (canN_spec hj db) e
  exact canN_eq hi hj da db

theorem canO_spec (d : denotesE epsStep i x) : ∃ j, canO i = some j ∧ CanAt j x := by
  have h := isName_iff.mpr ⟨x,d⟩
  exact ⟨canN i h,by rw [canO,dif_pos h],canN_spec h d,i,h,rfl⟩

theorem canO_some (h : canO i = some j) (d : denotesE epsStep i x) : CanAt j x := by
  obtain ⟨k,e,c⟩ := canO_spec d
  rw [e] at h; exact Option.some.inj h ▸ c

/-- Canonical answers for one ordinal, given for all large budgets, settle. -/
theorem settle_can {p : ℕ → Option CutAddr} (h : Some' p) (s : ∀ f i, p f = some i → CanAt i x) : ∃ i, Walk.Settles p i ∧ CanAt i x := by
  obtain ⟨N,h⟩ := h
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
  refine ⟨i,⟨N,fun f l => ?_⟩,s _ _ e⟩
  obtain ⟨j,e'⟩ := Option.isSome_iff_exists.mp (h f l)
  rw [e',(s _ _ e').unique (s _ _ e)]

/-! ## Names of blocks -/

/-- The name of a leaf. -/
def leafN (f : ℕ) (U : Pat) : Option CutAddr := if leafCB U = true then (nameK f (stem++U)).bind canO else none

/-- The name of a product or a power, cut at `c`. -/
def cutA (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f : ℕ) (p : ℕ) (o : Compose.Op) (U : Pat) (c : ℕ) : Option CutAddr :=
  if (0 < c ∧ c < U.length) ∧ U = layer p (U.take c) (unlayer p c (U.drop c)) then
    (rec (U.take c)).bind fun i => (rec (unlayer p c (U.drop c))).bind fun j => (opR epsStep A o f i j).bind canO else none

def selfA (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f : ℕ) (U : Pat) : Option CutAddr :=
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (rec U.dropLast).bind fun i => (opR epsStep A .pow f i i).bind canO else none

/-- **The name of the rank of a block**, with budget `f` and depth `k`. -/
def blkNm (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0, _ => none
  | k+1, U => (((leafN f U).orElse fun _ => selfA A (blkNm A f k) f U).orElse
      fun _ => firstSome (cutA A (blkNm A f k) f 0 .mul U) U.length).orElse fun _ => firstSome (cutA A (blkNm A f k) f 1 .pow U) U.length

theorem leafN_sound (h : leafN f U = some i) : ∃ x, Block U x ∧ CanAt i x := by
  unfold leafN at h
  split at h
  swap; · cases h
  next c =>
  have L := leafCB_iff.mp c
  obtain ⟨x,b,_⟩ := L.block
  obtain ⟨j,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,y,r,d⟩ := nameJ_sound low_closed (fun _ h => clauseK_sound h) L.ordK.low e
  exact ⟨x,b,canO_some h (hasRankRaw_unique r b.rank ▸ d)⟩

theorem cutA_sound (ok : AtomsOk epsStep A) {rec : Pat → Option CutAddr} (ih : ∀ {V i}, rec V = some i → ∃ x, Block V x ∧ CanAt i x)
    {p : ℕ} {o : Compose.Op} (hp : ∀ {V W : Pat} {x y : O}, Block V x → 0 < V.length → Block W y → Block (layer p V W) (o.ord x y))
    (h : cutA A rec f p o U c = some i) : ∃ x, Block U x ∧ CanAt i x := by
  unfold cutA at h
  split at h
  swap; · cases h
  next q =>
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,bx,cx⟩ := ih ha
  obtain ⟨y,bY,cy⟩ := ih hb
  refine ⟨_,?_,canO_some h (opR_sound ok epsilon_jump cx.1 cy.1 hm)⟩
  rw [q.2]; exact hp bx (by rw [List.length_take]; omega) bY

theorem mul_law {V W : Pat} {x y : O} (p : Block V x) (_ : 0 < V.length) (q : Block W y) : Block (layer 0 V W) (Compose.Op.mul.ord x y) := by
  rw [layer_mul]; exact p.mul q
theorem pow_law {V W : Pat} {x y : O} (p : Block V x) (l : 0 < V.length) (q : Block W y) : Block (layer 1 V W) (Compose.Op.pow.ord x y) := p.opow q l

theorem blkNm_sound (ok : AtomsOk epsStep A) : ∀ k {U i}, blkNm A f k U = some i → ∃ x, Block U x ∧ CanAt i x
  | 0, _, _, h => by cases h
  | k+1, U, i, h => by
    have ih := @blkNm_sound ok k
    unfold blkNm at h
    rcases Compose.Tm.orElse_cases h with h|h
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
          refine ⟨_,?_,canO_some h (opR_sound ok epsilon_jump cx.1 cx.1 hm)⟩
          rw [q.2]; exact bx.diagonal_rank (List.length_pos_iff.mpr q.1)
      · obtain ⟨c,h⟩ := firstSome_some h
        exact cutA_sound ok ih mul_law h
    · obtain ⟨c,h⟩ := firstSome_some h
      exact cutA_sound ok ih pow_law h

/-! ## Where there is an answer -/

/-- Blocks whose products and powers have both ranks in the closure of the table. -/
inductive BlkA (A : ℕ → Pat) : Pat → Prop
  | leaf {U : Pat} (h : LeafC U) : BlkA A U
  | mul {U V : Pat} {x y : O} (u : BlkA A U) (v : BlkA A V) (a : Block U x) (b : Block V y) (hx : Cl A x) (hy : Cl A y) : BlkA A (product U V)
  | pow {U V : Pat} {x y : O} (u : BlkA A U) (v : BlkA A V) (a : Block U x) (b : Block V y) (hx : Cl A x) (hy : Cl A y) (l : U ≠ []) :
      BlkA A (layer 1 U V)
  | self {U : Pat} {x : O} (u : BlkA A U) (a : Block U x) (hx : Cl A x) (l : U ≠ []) : BlkA A (Calc.ready U)

theorem BlkA.toC (h : BlkA A U) : BlkC U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ _ _ _ _ u v => exact .mul u v
  | pow _ _ _ _ _ _ l u v => exact .pow u v l
  | self _ _ _ l u => exact .self u l

/-- At every sufficient depth all large budgets give a name. -/
def HitA (A : ℕ → Pat) (U : Pat) : Prop := ∀ k, U.length < k → Some' fun f => blkNm A f k U

theorem HitA.settle (ok : AtomsOk epsStep A) (h : HitA A U) (b : Block U x) (l : U.length < k) :
    ∃ i, Walk.Settles (fun f => blkNm A f k U) i ∧ CanAt i x :=
  settle_can (h k l) fun f i e => by
    obtain ⟨y,b',c⟩ := blkNm_sound ok k e
    exact hasRankRaw_unique b'.rank b.rank ▸ c

theorem leafN_halts (h : LeafC U) : Some' fun f => leafN f U := by
  have o := h.ordK
  obtain ⟨N,a⟩ := nameJ_halts (g:=clauseK) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideK P) low_closed
    (fun _ h => clauseK_sound h) (fun h => clauseK_settles h.1 h.2.2) (low_leaves o o.low) o.low
  refine ⟨N,fun f l => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a f l)
  obtain ⟨_,x,_,d⟩ := nameJ_sound low_closed (fun _ h => clauseK_sound h) o.low e
  obtain ⟨j,q,_⟩ := canO_spec d
  show (leafN f U).isSome = true
  rw [leafN,if_pos (leafCB_iff.mpr h),show nameK f (stem++U) = some i from e]
  exact Option.isSome_iff_exists.mpr ⟨j,q⟩

theorem opR_can (ok : AtomsOk epsStep A) (o : Compose.Op) (d : CanAt i x) (e : CanAt j y) (hx : Cl A x) (hy : Cl A y) :
    Some' fun f => (opR epsStep A o f i j).bind canO := by
  obtain ⟨k,⟨N,s⟩,dk⟩ := opR_settles ok epsilon_jump o d.1 e.1 hx hy
  obtain ⟨m,q,_⟩ := canO_spec dk
  refine ⟨N,fun f l => ?_⟩
  have s := s f l
  show ((opR epsStep A o f i j).bind canO).isSome = true
  rw [show opR epsStep A o f i j = some k from s]; exact Option.isSome_iff_exists.mpr ⟨m,q⟩

theorem cutA_hit (ok : AtomsOk epsStep A) {p : ℕ} (o : Compose.Op) (u : HitA A V) (v : HitA A W) (a : Block V x) (b : Block W y)
    (hx : Cl A x) (hy : Cl A y) (lv : V ≠ []) (lw : W ≠ []) (l : (layer p V W).length ≤ k) :
    Some' fun f => firstSome (cutA A (blkNm A f k) f p o (layer p V W)) (layer p V W).length := by
  have vp := List.length_pos_iff.mpr lv
  have wp := List.length_pos_iff.mpr lw
  have ln := Compose.Tm.lay_len p V W
  obtain ⟨tk,dr⟩ := lay_parts p V W
  obtain ⟨i,⟨N,s⟩,ci⟩ := u.settle ok a (k:=k) (by omega)
  obtain ⟨j,⟨M,t⟩,cj⟩ := v.settle ok b (k:=k) (by omega)
  obtain ⟨K,q⟩ := opR_can ok o ci cj hx hy
  refine ⟨max N (max M K),fun f hf => firstSome_hits (c:=V.length) ?_ (by omega)⟩
  have s : blkNm A f k V = some i := s f (by omega)
  have t : blkNm A f k W = some j := t f (by omega)
  have q := q f (by omega)
  unfold cutA
  rw [tk,dr,if_pos ⟨⟨vp,by omega⟩,rfl⟩,s,t]
  exact q

theorem BlkA.hit (ok : AtomsOk epsStep A) (h : BlkA A U) : HitA A U := by
  induction h with
  | leaf h =>
    rintro (_|k) l
    · omega
    obtain ⟨N,a⟩ := leafN_halts h
    exact ⟨N,fun f m => orElse_some' (orElse_some' (orElse_some' (a f m)))⟩
  | @mul V W _ _ _ _ a b hx hy u v =>
    rcases eq_or_ne V [] with rfl|lv
    · have e : product [] W = W := by
        simp only [product,liftAt,List.nil_append,List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl|lw
    · rwa [show product V [] = V by simp [product,liftAt]]
    rw [← layer_mul]
    rintro (_|k) l
    · omega
    obtain ⟨N,q⟩ := cutA_hit ok (p:=0) .mul u v a b hx hy lv lw (k:=k) (by omega)
    exact ⟨N,fun f m => orElse_some' (orElse_some (q f m))⟩
  | @pow V W _ _ _ _ a b hx hy lv u v =>
    rcases eq_or_ne W [] with rfl|lw
    · rwa [Compose.Tm.layer_nil]
    rintro (_|k) l
    · omega
    obtain ⟨N,q⟩ := cutA_hit ok (p:=1) .pow u v a b hx hy lv lw (k:=k) (by omega)
    exact ⟨N,fun f m => orElse_some (q f m)⟩
  | @self V _ _ a hx lv u =>
    rintro (_|k) l
    · omega
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    obtain ⟨i,⟨N,s⟩,ci⟩ := u.settle ok a (k:=k) (by simp only [Calc.ready,List.length_append,List.length_singleton] at l; omega)
    obtain ⟨K,q⟩ := opR_can ok .pow ci ci hx hx
    refine ⟨max N K,fun f m => orElse_some' (orElse_some' (orElse_some ?_))⟩
    have s : blkNm A f k V = some i := s f (by omega)
    unfold selfA
    rw [e,if_pos ⟨lv,rfl⟩,s]
    exact q f (by omega)

/-- **At a product or a power of two named blocks the rule answers exactly if both ranks are in the closure of the table.** -/
theorem rule_iff (ok : AtomsOk epsStep A) (o : Compose.Op) (d : denotesE epsStep i x) (e : denotesE epsStep j y) :
    (∃ f, (opR epsStep A o f i j).isSome = true) ↔ Cl A x ∧ Cl A y := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp h
    exact opR_only ok epsilon_jump d e h
  · rintro ⟨a,b⟩
    obtain ⟨k,⟨N,s⟩,_⟩ := opR_settles ok epsilon_jump o d e a b
    exact ⟨N,by rw [show opR epsStep A o N i j = some k from s N le_rfl]; rfl⟩

/-- Products and powers of leaves with ranks in the closure are named, and their ranks are in the closure. -/
theorem BlkG.named (ok : AtomsOk epsStep A) (h : BlkG (fun U => LeafC U ∧ ∃ x, Block U x ∧ Cl A x) U) :
    BlkA A U ∧ ∃ x, Block U x ∧ Cl A x := by
  induction h with
  | leaf h => exact ⟨.leaf h.1,h.2⟩
  | mul _ _ u v =>
    obtain ⟨u,x,a,hx⟩ := u
    obtain ⟨v,y,b,hy⟩ := v
    exact ⟨.mul u v a b hx hy,_,a.mul b,cl_op ok .mul hx hy⟩
  | pow _ _ l u v =>
    obtain ⟨u,x,a,hx⟩ := u
    obtain ⟨v,y,b,hy⟩ := v
    exact ⟨.pow u v a b hx hy l,_,a.opow b (List.length_pos_iff.mpr l),cl_op ok .pow hx hy⟩
  | self _ l u =>
    obtain ⟨u,x,a,hx⟩ := u
    exact ⟨.self u a hx l,_,a.diagonal_rank (List.length_pos_iff.mpr l),cl_op ok .pow hx hx⟩

/-! ## Names of tapes -/

def clauseC (A : ℕ → Pat) : Joint.Clause := fun f P => (clauseK f P).orElse fun _ => if P = stem ++ P.drop 3 then blkNm A f P.length (P.drop 3) else none

theorem clauseC_sound (ok : AtomsOk epsStep A) (h : clauseC A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Compose.Tm.orElse_cases h with h|h
  · exact clauseK_sound h
  · split at h
    next e =>
      obtain ⟨x,b,c⟩ := blkNm_sound ok _ h
      exact ⟨x,by rw [e]; exact b.rank,c.1⟩
    next => cases h

/-- The leaves with a name. -/
def WideN (A : ℕ → Pat) (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkA A U

theorem clauseC_settles (ok : AtomsOk epsStep A) (v : Valid P) (h : WideN A P) : Some' fun f => clauseC A f P := by
  rcases h with h|⟨U,rfl,h⟩
  · obtain ⟨N,a⟩ := clauseK_settles v h
    exact ⟨N,fun f l => orElse_some' (a f l)⟩
  · obtain ⟨N,a⟩ := h.hit ok (stem++U).length (by simp [show stem.length = 3 from rfl])
    refine ⟨N,fun f l => orElse_some ?_⟩
    rw [show (stem++U).drop 3 = U from rfl,if_pos rfl]
    exact a f l

/-- **A name of the rank of a tape**, with a budget. -/
def nameCl (A : ℕ → Pat) : ℕ → Pat → Option CutAddr := nameJ (clauseC A)

/-- **Every answer is right**, on every tape. -/
theorem nameCl_sound (ok : AtomsOk epsStep A) (h : nameCl A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound all_closed (fun _ h => clauseC_sound ok h) trivial h

/-- The tapes with a name relative to the table. -/
abbrev NamedC (A : ℕ → Pat) (P : Pat) : Prop := JointInput (WideN A) P

theorem OrdK.named (h : OrdK P) : NamedC A P := h.mono fun _ h => .inl h
theorem NamedC.toC (h : NamedC A P) : OrdC P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,h.toC⟩

/-- **On this class all large budgets give a name.** -/
theorem nameCl_halts (ok : AtomsOk epsStep A) (h : NamedC A P) : Some' fun f => nameCl A f P := by
  have l := h.toC.low
  exact nameJ_halts (g:=clauseC A) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideN A P) low_closed
    (fun _ h => clauseC_sound ok h) (fun h => clauseC_settles ok h.1 h.2.2) (low_leaves h l) l

/-! ## The standard table -/

/-- The table of `BasesTable` at the epsilon base, without added blocks. -/
def tabS : ℕ → Pat := atomTab [] epsStep epsStep
theorem tabS_ok : AtomsOk epsStep tabS := atomTab_ok epsilon_jump epsilon_jump opens_eps opens_eps fun _ h => by cases h

/-- **What the standard table contains**: all ordinals below `ε_(ε₀)`, and the rank of the seed. -/
theorem cl_seed : (∀ x < ε_ (ε₀), Cl tabS x) ∧ Cl tabS coreBound := by
  refine ⟨fun x l => cl_low [] l,?_⟩
  have e : posBase epsStep 0 = factorRows := rfl
  have h := cl_pos (S:=epsStep) epsilon_jump [] 0
  have b := Compose.posBase_block epsilon_jump 0
  rw [e] at b
  rwa [← hasRankRaw_unique factor_block.rank b.rank] at h

theorem power_low : (powerLimit : O) ≤ ε_ (ε₀) := by
  refine base_step.normal.monotone ?_
  rw [← omega0_opow_epsilon 0]
  exact opow_le_opow_right omega0_pos (omega0_lt_epsilon 0).le

/-- **A product or power of assembled blocks and seeds** has a name by the standard table. -/
theorem seeds_named (h : BlkG (fun U => U = factorRows ∨ ∃ x, Assembled U x) U) : NamedC tabS (stem++U) := by
  have g : BlkG (fun U => LeafC U ∧ ∃ x, Block U x ∧ Cl tabS x) U := by
    induction h with
    | leaf h =>
      rcases h with rfl|⟨x,h⟩
      · exact .leaf ⟨.tree factor_tree,_,factor_block,cl_seed.2⟩
      · exact .leaf ⟨.asm h,x,h.block,cl_seed.1 _ (h.bound.trans_le power_low)⟩
    | mul _ _ u v => exact .mul u v
    | pow _ _ l u v => exact .pow u v l
    | self _ l u => exact .self u l
  obtain ⟨a,x,b,_⟩ := g.named tabS_ok
  exact .extra b.root.valid (.inr ⟨U,rfl,a⟩)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameCl_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameCl_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seeds_named
