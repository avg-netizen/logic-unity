import LogicUnity.CrossRepo.RoadCrossRootLimitEntries
import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
/-!
# CROSS-ROOT: names for blocks with ε-jumps

The program `blkNF` of `RoadCrossRootBackBlocksNames` with one more line, and with any program for the leaves.

* `jumpN`: the name after one ε-jump. If x is the rank of `U`, search a block of rank v with v ≤ x < `endHeight v`, among `nodeRow 3 4` (rank ω) and the entries of the table;
  then `endHeight x = endHeight v`, and the answer is the name of `Product.advance` of that block. The comparison is on names (`cmpE`).
* **`end_eq`**, **`cl_end`**: this is right, and for x ≥ ω in `Cl A x` there is such a block. So the condition at an ε-jump is the one at a self-power.
* `Namer lN L`: a program for names on a class L of leaves of `OrdA`. **`nameH_sound`**, **`nameH_halts`**: then the program is right on every tape, and has an answer on `NamedH L A`.
* **`far_named`**: with the table `tabU` and the one wide leaf `coreU` added to the leaves of `OrdC`, `farQ` and its first eleven rows are named, and so is `eightT`.
* **`namesH_right`**: one partial recursive function names the ranks there and is never wrong. **`ordE_test`**: the test of `OrdE` is partial recursive.

Not proved: names for all wide leaves. If a computable `Namer` for them is given, `namesH_of` applies to it.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab (tabU tabU_ok tabU_spec cl_core cl_more)
open Alexander313.Carlson (coreBound)
namespace Entry
open Back (Pre Five preB preB_iff next5 next5_iff fiveN)
variable {U V W P Q : Pat} {x y v : O} {n k f c : ℕ} {i j : CutAddr} {A : ℕ → Pat} {L : Pat → Prop} {lN : ℕ → Pat → Option CutAddr}

/-! ## The name after one ε-jump -/

theorem end_eq (o : ω ≤ v) (l : v ≤ x) (h : x < endHeight v) : endHeight x = endHeight v :=
  le_antisymm ((jump_least (o.trans l)).2 ⟨h,(jump_least o).1.2⟩) ((jump_least o).2 ⟨l.trans_lt (jump_least (o.trans l)).1.1,(jump_least (o.trans l)).1.2⟩)

/-- The blocks to compare with: `nodeRow 3 4` of rank ω, and the table. -/
def cand (A : ℕ → Pat) : ℕ → Pat
  | 0 => [nodeRow 3 4]
  | k+1 => A k

theorem unit_leaf : LeafC [nodeRow 3 4] := leafCB_iff.mp (by decide +kernel)
theorem unit_jump : LeafC (Product.advance [nodeRow 3 4]) := leafCB_iff.mp (by decide +kernel)
theorem unit_block : Block [nodeRow 3 4] ω := by
  obtain ⟨x,b,_⟩ := unit_leaf.block
  have w : HasRankRaw (stem++[nodeRow 3 4]) ω := by
    have := Count.rank_run (U:=[nodeRow 3 4]) (t:=.pw .z .z) (by decide +kernel)
    simpa [Wide.Tm.val] using this.rank
  exact hasRankRaw_unique b.rank w ▸ b

/-- Every candidate and its ε-jump are leaves of `OrdC`. -/
theorem cand_leaf (ok : AtomsOk epsStep A) : ∀ k, LeafC (cand A k) ∧ LeafC (Product.advance (cand A k)) ∧ cand A k ≠ [] ∧ ∃ v, Block (cand A k) v
  | 0 => ⟨unit_leaf,unit_jump,by simp [cand],_,unit_block⟩
  | k+1 => by
    obtain ⟨e,n,b,r⟩ := ok k
    obtain ⟨m,q⟩ := Compose.ind_reach ok epsilon_jump k
    refine ⟨.cone ⟨b.linked,m,q m le_rfl⟩,.cone ⟨(b.advance (omega0_lt_epsilon _).le).linked,n,r⟩,fun h => ?_,_,b⟩
    have z : ε_ e = 1 := by
      change A k = [] at h
      rw [h] at b
      exact hasRankRaw_unique b.rank stem_rank
    exact (one_lt_omega0.trans (omega0_lt_epsilon e)).ne' z

/-- Every x in `Cl A` is below ε₀, or between the rank of an entry and the next epsilon number. -/
theorem cl_end (h : Compose.Cl A x) (ok : AtomsOk epsStep A) : x < ε₀ ∨ ∃ k v, Block (A k) v ∧ v ≤ x ∧ x < endHeight v := by
  have om : ∀ {k v}, Block (A k) v → ω ≤ v := fun {k v} b => by
    obtain ⟨e,_,b',_⟩ := ok k
    exact hasRankRaw_unique b.rank b'.rank ▸ (omega0_lt_epsilon e).le
  have ad : ∀ {e a b : O}, (ω:O)^e = e → a < e → b < e → a+b < e := fun h p q => by
    rw [← h] at p q ⊢; exact isPrincipal_add_omega0_opow _ p q
  induction h with
  | zero => exact .inl (epsilon_pos 0)
  | atom b => exact .inr ⟨_,_,b,le_rfl,(jump_least (om b)).1.1⟩
  | @add x y _ _ p q =>
    rcases p with p|⟨k,v,b,l,h⟩
    · rcases q with q|⟨m,w,d,l',h'⟩
      · exact .inl (ad (omega0_opow_epsilon 0) p q)
      · refine .inr ⟨m,w,d,l'.trans le_add_self,ad (jump_least (om d)).1.2 (p.trans ?_) h'⟩
        exact (epsilon_zero_le_of_omega0_opow_le (jump_least (om d)).1.2.le).lt_of_ne fun e => by
          obtain ⟨g,_,b',_⟩ := ok m
          have := hasRankRaw_unique d.rank b'.rank
          exact absurd ((jump_least (om d)).1.1) (by rw [← e,this]; exact not_lt.mpr (base_step.normal.monotone zero_le))
    · rcases q with q|⟨m,w,d,l',h'⟩
      · refine .inr ⟨k,v,b,l.trans (le_add_right le_rfl),ad (jump_least (om b)).1.2 h (q.trans_le ?_)⟩
        exact epsilon_zero_le_of_omega0_opow_le (jump_least (om b)).1.2.le
      · rcases le_total (endHeight v) (endHeight w) with g|g
        · exact .inr ⟨m,w,d,l'.trans le_add_self,ad (jump_least (om d)).1.2 (h.trans_le g) h'⟩
        · exact .inr ⟨k,v,b,l.trans (le_add_right le_rfl),ad (jump_least (om b)).1.2 h (h'.trans_le g)⟩
  | @exp x _ p =>
    rcases p with p|⟨k,v,b,l,h⟩
    · exact .inl (((isNormal_opow one_lt_omega0).strictMono p).trans_eq (omega0_opow_epsilon 0))
    · exact .inr ⟨k,v,b,l.trans (right_le_opow _ one_lt_omega0),((isNormal_opow one_lt_omega0).strictMono h).trans_eq (jump_least (om b)).1.2⟩

def jumpAt (A : ℕ → Pat) (f : ℕ) (i : CutAddr) (k : ℕ) : Option CutAddr :=
  (leafN f (cand A k)).bind fun j => (leafN f (Product.advance (cand A k))).bind fun l =>
    if cand A k ≠ [] ∧ cmpE epsStep j i ≠ .gt ∧ cmpE epsStep i l = .lt then some l else none
def jumpN (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f : ℕ) (U : Pat) : Option CutAddr :=
  if U.dropLast.dropLast ≠ [] ∧ U = Product.advance U.dropLast.dropLast then (rec U.dropLast.dropLast).bind fun i => firstSome (jumpAt A f i) f else none

theorem jumpAt_sound (h : jumpAt A f i k = some j) (b : Block U x) (c : CanAt i x) (l : U ≠ []) : CanAt j (endHeight x) := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap; · cases h
  next q =>
  obtain rfl := Option.some.inj h
  obtain ⟨v,bv,cv⟩ := leafN_sound ha
  obtain ⟨w,bw,cw⟩ := leafN_sound hm
  have ne := q.1
  replace q := q.2
  have o := omega_le bv ne
  have e := hasRankRaw_unique bw.rank (bv.jump ne).rank
  subst e
  have p : v ≤ x := by
    have := cmpE_spec epsilon_jump cv.1 c.1
    rcases hc : cmpE epsStep a i with _|_|_ <;> rw [hc] at this
    · exact le_of_lt this
    · exact le_of_eq this
    · exact absurd hc q.1
  have r : x < endHeight v := by
    have := cmpE_spec epsilon_jump c.1 cw.1
    rw [q.2] at this; exact this
  rw [end_eq o p r]; exact cw

theorem jumpN_sound {rec : Pat → Option CutAddr} (ih : ∀ {U i}, rec U = some i → ∃ x, Block U x ∧ CanAt i x) (h : jumpN A rec f U = some j) :
    ∃ x, Block U x ∧ CanAt j x := by
  unfold jumpN at h
  split at h
  swap; · cases h
  next q =>
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,h⟩ := firstSome_some h
  obtain ⟨x,b,c⟩ := ih hi
  exact ⟨_,by rw [q.2]; exact b.jump q.1,jumpAt_sound h b c q.1⟩

theorem jumpN_hit (ok : AtomsOk epsStep A) (b : Block V x) (c : CanAt i x) (hx : Compose.Cl A x) (l : V ≠ []) :
    ∃ N, ∀ (rec : Pat → Option CutAddr) f, rec V = some i → N ≤ f → (jumpN A rec f (Product.advance V)).isSome = true := by
  have o := omega_le b l
  obtain ⟨k,v,bv,p,q⟩ : ∃ k v, Block (cand A k) v ∧ v ≤ x ∧ x < endHeight v := by
    rcases cl_end hx ok with h|⟨k,v,h⟩
    · refine ⟨0,ω,unit_block,o,h.trans_le ?_⟩
      exact epsilon_zero_le_of_omega0_opow_le (jump_least le_rfl).1.2.le
    · exact ⟨k+1,v,h⟩
  obtain ⟨l1,l2,ne,_⟩ := cand_leaf ok k
  obtain ⟨N,h1⟩ := leafN_halts l1
  obtain ⟨M,h2⟩ := leafN_halts l2
  refine ⟨max (k+1) (max N M),fun rec f e g => ?_⟩
  unfold jumpN
  rw [drop_two,if_pos ⟨l,rfl⟩,e]
  refine firstSome_hits (c:=k) ?_ (by omega)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h1 f (by omega))
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (h2 f (by omega))
  dsimp only at ha hm
  obtain ⟨_,b1,c1⟩ := leafN_sound ha
  obtain ⟨_,b2,c2⟩ := leafN_sound hm
  obtain rfl := hasRankRaw_unique b1.rank bv.rank
  obtain rfl := hasRankRaw_unique b2.rank (bv.jump ne).rank
  unfold jumpAt
  rw [ha,Option.bind_some,hm,Option.bind_some,if_pos]
  · rfl
  refine ⟨ne,?_,?_⟩
  · intro h
    have := cmpE_spec epsilon_jump c1.1 c.1
    rw [h] at this; exact absurd this (not_lt.mpr p)
  · have := cmpE_spec epsilon_jump c.1 c2.1
    rcases hc : cmpE epsStep i m with _|_|_ <;> rw [hc] at this
    · exact absurd this q.ne
    · exact absurd this (not_lt.mpr q.le)

/-! ## The program -/

/-- A program for names on the leaves `L`, all of them leaves of `OrdA`. -/
structure Namer (lN : ℕ → Pat → Option CutAddr) (L : Pat → Prop) : Prop where
  sound : ∀ {f U i}, lN f U = some i → ∃ x, Block U x ∧ CanAt i x
  halts : ∀ {U}, L U → Some' fun f => lN f U
  old : ∀ U, L U → Wide.LeafA U
theorem leafNamer : Namer leafN LeafC := ⟨leafN_sound,leafN_halts,fun _ h => .inl h⟩

/-- **The name of the rank of a block**, with budget `f` and depth `k`. -/
def blkNH (lN : ℕ → Pat → Option CutAddr) (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0, _ => none
  | k+1, U => ((((lN f U).orElse fun _ => selfA A (blkNH lN A f k) f U).orElse
      fun _ => firstSome (cutA A (blkNH lN A f k) f 0 .mul U) U.length).orElse fun _ => firstSome (cutA A (blkNH lN A f k) f 1 .pow U) U.length).orElse
      fun _ => (fiveN (blkNH lN A f k) U).orElse fun _ => jumpN A (blkNH lN A f k) f U

/-- **Every answer is right.** -/
theorem blkNH_sound (nl : Namer lN L) (ok : AtomsOk epsStep A) : ∀ k {U i}, blkNH lN A f k U = some i → ∃ x, Block U x ∧ CanAt i x
  | 0, _, _, h => by cases h
  | k+1, U, i, h => by
    have ih := @blkNH_sound nl ok k
    unfold blkNH at h
    rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · rcases Compose.Tm.orElse_cases h with h|h
        · rcases Compose.Tm.orElse_cases h with h|h
          · exact nl.sound h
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
    rcases Compose.Tm.orElse_cases h with h|h
    swap; · exact jumpN_sound ih h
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
inductive BlkH (L : Pat → Prop) (A : ℕ → Pat) : Pat → Prop
  | leaf {U : Pat} (h : L U) : BlkH L A U
  | mul {U V : Pat} {x y : O} (u : BlkH L A U) (v : BlkH L A V) (a : Block U x) (b : Block V y) (hx : Compose.Cl A x) (hy : Compose.Cl A y) : BlkH L A (product U V)
  | pow {U V : Pat} {x y : O} (u : BlkH L A U) (v : BlkH L A V) (a : Block U x) (b : Block V y) (hx : Compose.Cl A x) (hy : Compose.Cl A y) (l : U ≠ []) :
      BlkH L A (layer 1 U V)
  | self {U : Pat} {x : O} (u : BlkH L A U) (a : Block U x) (hx : Compose.Cl A x) (l : U ≠ []) : BlkH L A (Calc.ready U)
  | jump {U : Pat} {x : O} (u : BlkH L A U) (a : Block U x) (hx : Compose.Cl A x) (l : U ≠ []) : BlkH L A (Product.advance U)
  | five {U W : Pat} (p : Pre U) (s : Five U W) (w : BlkH L A W) : BlkH L A U

theorem BlkH.of (sub : ∀ U, LeafC U → L U) (h : Back.BlkF A U) : BlkH L A U := by
  induction h with
  | leaf h => exact .leaf (sub _ h)
  | mul _ _ a b hx hy u v => exact .mul u v a b hx hy
  | pow _ _ a b hx hy l u v => exact .pow u v a b hx hy l
  | self _ a hx l u => exact .self u a hx l
  | five p s _ w => exact .five p s w

/-- They are blocks of `OrdE`, if the leaves are leaves of `OrdA`. -/
theorem BlkH.toE (sub : ∀ U, L U → Wide.LeafA U) (h : BlkH L A U) : BlkE U := by
  induction h with
  | leaf h => exact .leaf (sub _ h)
  | mul _ _ _ _ _ _ u v => exact .mul u v
  | pow _ _ _ _ _ _ l u v => exact .pow u v l
  | self _ _ _ l u => exact .self u l
  | jump _ _ _ l u => exact .jump u l
  | five p s _ w => exact .five p s w

/-- All large depths and budgets give a name. -/
def HitH (lN : ℕ → Pat → Option CutAddr) (A : ℕ → Pat) (U : Pat) : Prop := ∃ N, ∀ k f, N ≤ k → N ≤ f → (blkNH lN A f k U).isSome = true

/-- The answer does not depend on depth and budget. -/
theorem HitH.settle (nl : Namer lN L) (ok : AtomsOk epsStep A) (h : HitH lN A U) (b : Block U x) : ∃ i, CanAt i x ∧ ∃ N, ∀ k f, N ≤ k → N ≤ f → blkNH lN A f k U = some i := by
  have r : ∀ {k f i}, blkNH lN A f k U = some i → CanAt i x := fun h => by
    obtain ⟨y,b',c⟩ := blkNH_sound nl ok _ h
    exact hasRankRaw_unique b'.rank b.rank ▸ c
  obtain ⟨N,h⟩ := h
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N N le_rfl le_rfl)
  refine ⟨i,r e,N,fun k f l m => ?_⟩
  obtain ⟨j,e'⟩ := Option.isSome_iff_exists.mp (h k f l m)
  rw [e',(r e').unique (r e)]

theorem cutH_hit (nl : Namer lN L) (ok : AtomsOk epsStep A) {p : ℕ} (o : Compose.Op) (u : HitH lN A V) (v : HitH lN A W) (a : Block V x) (b : Block W y)
    (hx : Compose.Cl A x) (hy : Compose.Cl A y) (lv : V ≠ []) (lw : W ≠ []) :
    ∃ N, ∀ k f, N ≤ k → N ≤ f → (firstSome (cutA A (blkNH lN A f k) f p o (layer p V W)) (layer p V W).length).isSome = true := by
  have vp := List.length_pos_iff.mpr lv
  have wp := List.length_pos_iff.mpr lw
  have ln := Compose.Tm.lay_len p V W
  obtain ⟨tk,dr⟩ := lay_parts p V W
  obtain ⟨i,ci,N,s⟩ := u.settle nl ok a
  obtain ⟨j,cj,M,t⟩ := v.settle nl ok b
  obtain ⟨K,q⟩ := opR_can ok o ci cj hx hy
  refine ⟨max N (max M K),fun k f hk hf => firstSome_hits (c:=V.length) ?_ (by omega)⟩
  unfold cutA
  rw [tk,dr,if_pos ⟨⟨vp,by omega⟩,rfl⟩,s k f (by omega) (by omega),t k f (by omega) (by omega)]
  exact q f (by omega)

theorem BlkH.hit (nl : Namer lN L) (ok : AtomsOk epsStep A) (h : BlkH L A U) : HitH lN A U := by
  induction h with
  | leaf h =>
    obtain ⟨N,a⟩ := nl.halts h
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
    obtain ⟨N,q⟩ := cutH_hit nl ok (p:=0) .mul u v a b hx hy lv lw
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some' (orElse_some' (orElse_some (q k f (by omega) (by omega))))
  | @pow V W _ _ _ _ a b hx hy lv u v =>
    rcases eq_or_ne W [] with rfl|lw
    · rwa [Compose.Tm.layer_nil]
    obtain ⟨N,q⟩ := cutH_hit nl ok (p:=1) .pow u v a b hx hy lv lw
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some' (orElse_some (q k f (by omega) (by omega)))
  | @self V _ _ a hx lv u =>
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    obtain ⟨i,ci,N,s⟩ := u.settle nl ok a
    obtain ⟨K,q⟩ := opR_can ok .pow ci ci hx hx
    refine ⟨max N K+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    refine orElse_some' (orElse_some' (orElse_some' (orElse_some ?_)))
    unfold selfA
    rw [e,if_pos ⟨lv,rfl⟩,s k f (by omega) (by omega)]
    exact q f (by omega)
  | @jump V _ _ a hx lv u =>
    obtain ⟨i,ci,N,s⟩ := u.settle nl ok a
    obtain ⟨M,q⟩ := jumpN_hit ok a ci hx lv
    refine ⟨max N M+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact orElse_some (orElse_some (q _ f (s k f (by omega) (by omega)) (by omega)))
  | five p s _ w =>
    obtain ⟨N,q⟩ := w
    refine ⟨N+1,fun k f l m => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    refine orElse_some (orElse_some' ?_)
    unfold fiveN
    rw [if_pos (preB_iff.mpr p),next5_iff.mpr s]
    exact q k f (by omega) (by omega)

/-! ## Names of tapes -/

/-- The depth is the budget, since rule 5 makes tapes longer. -/
def clauseH (lN : ℕ → Pat → Option CutAddr) (A : ℕ → Pat) : Joint.Clause := fun f P => (clauseK f P).orElse fun _ => if P = stem ++ P.drop 3 then blkNH lN A f f (P.drop 3) else none

theorem clauseH_sound (nl : Namer lN L) (ok : AtomsOk epsStep A) (h : clauseH lN A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Compose.Tm.orElse_cases h with h|h
  · exact clauseK_sound h
  · split at h
    next e =>
      obtain ⟨x,b,c⟩ := blkNH_sound nl ok _ h
      exact ⟨x,by rw [e]; exact b.rank,c.1⟩
    next => cases h

/-- The leaves with a name. -/
def WideH (L : Pat → Prop) (A : ℕ → Pat) (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkH L A U

theorem clauseH_settles (nl : Namer lN L) (ok : AtomsOk epsStep A) (v : Valid P) (h : WideH L A P) : Some' fun f => clauseH lN A f P := by
  rcases h with h|⟨U,rfl,h⟩
  · obtain ⟨N,a⟩ := clauseK_settles v h
    exact ⟨N,fun f l => orElse_some' (a f l)⟩
  · obtain ⟨N,a⟩ := h.hit nl ok
    refine ⟨N,fun f l => orElse_some ?_⟩
    rw [show (stem++U).drop 3 = U from rfl,if_pos rfl]
    exact a f f l l

/-- **A name of the rank of a tape**, with a budget. -/
def nameH (lN : ℕ → Pat → Option CutAddr) (A : ℕ → Pat) : ℕ → Pat → Option CutAddr := nameJ (clauseH lN A)

/-- **Every answer is right**, on every tape. -/
theorem nameH_sound (nl : Namer lN L) (ok : AtomsOk epsStep A) (h : nameH lN A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound all_closed (fun _ h => clauseH_sound nl ok h) trivial h

/-- The tapes with a name relative to the table. -/
abbrev NamedH (L : Pat → Prop) (A : ℕ → Pat) (P : Pat) : Prop := JointInput (WideH L A) P

theorem NamedH.of (sub : ∀ U, LeafC U → L U) (h : Back.NamedF A P) : NamedH L A P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,.of sub h⟩
theorem NamedH.toE (sub : ∀ U, L U → Wide.LeafA U) (h : NamedH L A P) : OrdE P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,h.toE sub⟩

/-- **On this class all large budgets give a name.** -/
theorem nameH_halts (nl : Namer lN L) (ok : AtomsOk epsStep A) (h : NamedH L A P) : Some' fun f => nameH lN A f P := by
  have l := OrdE.low (NamedH.toE nl.old h)
  exact nameJ_halts (g:=clauseH lN A) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideH L A P) low_closed
    (fun _ h => clauseH_sound nl ok h) (fun h => clauseH_settles nl ok h.1 h.2.2) (low_leaves h l) l

/-! ## `farQ` has a name -/

/-- The leaves of `OrdC`, and the wide block `coreU` of rank C. -/
def LeafQ (U : Pat) : Prop := LeafC U ∨ U = Count.coreU
theorem core_entry : ∃ k, Block (tabU k) (ε_ coreBound) := tabU_spec.2.2 _ (Wide.height_index core_low) (.inr epsilon_jump.normal.strictMono.le_apply)
noncomputable def coreK : ℕ := core_entry.choose
/-- `coreU` gets the name of the table entry of the same rank. -/
noncomputable def leafQN (f : ℕ) (U : Pat) : Option CutAddr := (leafN f U).orElse fun _ => if U = Count.coreU then leafN f (tabU coreK) else none
theorem queNamer : Namer leafQN LeafQ where
  sound {f U i} h := by
    rcases Compose.Tm.orElse_cases h with h|h
    · exact leafN_sound h
    · split at h
      swap; · cases h
      next e =>
      obtain ⟨x,b,c⟩ := leafN_sound h
      exact ⟨x,by rw [e,hasRankRaw_unique b.rank core_entry.choose_spec.rank]; exact Count.coreU_block,c⟩
  halts {U} h := by
    rcases h with h|rfl
    · obtain ⟨N,a⟩ := leafN_halts h
      exact ⟨N,fun f l => orElse_some' (a f l)⟩
    · obtain ⟨N,a⟩ := leafN_halts (cand_leaf tabU_ok (coreK+1)).1
      exact ⟨N,fun f l => orElse_some (by rw [if_pos rfl]; exact a f l)⟩
  old U h := h.imp id fun e => by rw [e]; exact Count.coreU_wide

theorem next_cl (n : ℕ) : Compose.Cl tabU (ε_ (coreBound+n)) :=
  cl_core ((le_add_right le_rfl).trans epsilon_jump.normal.strictMono.le_apply) (Wide.height_index (by
    induction n with
    | zero => simpa using core_low
    | succ n ih => rw [Nat.cast_add,Nat.cast_one,← add_assoc]; exact height_add ih one_low))
theorem core_named : ∀ n, BlkH LeafQ tabU (Product.advance^[n] Count.coreU)
  | 0 => .leaf (.inr rfl)
  | n+1 => by rw [Function.iterate_succ_apply']; exact .jump (core_named n) (entry_eps Count.coreU_block n) (next_cl n) (adv_ne (by decide) n)

/-- **All calls of `farP`, in particular `farQ`, have names by the program**, and so has `eightT`. -/
theorem far_named : (∀ m, ∃ Q, rawStep Count.farP m = some Q ∧ NamedH LeafQ tabU Q) ∧ NamedH LeafQ tabU Count.farQ ∧ NamedH LeafQ tabU (Count.farQ.take 11) ∧ NamedH LeafQ tabU Count.eightT := by
  obtain ⟨_,q,r,e,c⟩ := farP_shape
  have key : ∀ n, NamedH LeafQ tabU (stem++Product.advance^[n] Count.coreU) := fun n => .extra (entry_eps Count.coreU_block n).root.valid (.inr ⟨_,rfl,core_named n⟩)
  refine ⟨fun m => ⟨_,(c m).1,key _⟩,by rw [q]; exact key 2,by rw [r]; exact key 1,?_⟩
  have low : (ω:O)^(3:O) < ε_ (ε₀) := by
    have h := (isNormal_opow one_lt_omega0).strictMono (show (3:O) < ε₀ from (natCast_lt_omega0 3).trans (omega0_lt_epsilon 0))
    refine (show (ω:O)^(3:O) < ε₀ by simpa using h).trans_le ?_
    exact base_step.normal.monotone zero_le
  have s : BlkH LeafQ tabU Count.cubeU := .five (W:=[([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)])
    (Pre.of Count.cubeU_block) ⟨by decide,by decide⟩ (.leaf (.inl (leafCB_iff.mp (by rw [← Wide.leafBF_eq]; decide +kernel))))
  rw [e]
  exact .extra (Count.cubeU_block.jump (by decide)).root.valid (.inr ⟨_,rfl,.jump s Count.cubeU_block (cl_more (cl_seed.1 _ low)) (by decide)⟩)
end Entry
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (AtomsOk)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab (tabU tabU_ok tabU_spec)
private abbrev O := Ordinal.{0}
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

@[rcomb] theorem r_Entry_cand {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Entry.cand (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Entry_jumpAt {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → CutAddr} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Entry.jumpAt (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Entry_jumpN {f0 : γ → ℕ → Pat} {f1 : γ → Pat → Option CutAddr} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Entry.jumpN (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Entry_blkNH {l0 : γ → ℕ → Pat → Option CutAddr} {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (hl : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => l0 p.1 p.2.1 p.2.2) (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Entry.blkNH (l0 c) (f0 c) (a1 c) (a2 c) (a3 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Entry.blkNH (l0 p.1) (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Entry_clauseH {l0 : γ → ℕ → Pat → Option CutAddr} {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (hl : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => l0 p.1 p.2.1 p.2.2) (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Entry.clauseH (l0 c) (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Entry_nameH {l0 : γ → ℕ → Pat → Option CutAddr} {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (hl : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => l0 p.1 p.2.1 p.2.2) (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Entry.nameH (l0 c) (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Entry_jumpT {f0 : γ → Pat → Ans3} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Entry.jumpT (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Entry_blkT {f0 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Entry.blkT (f0 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Entry.blkT (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
end

theorem leafPE_plain : Entry.leafP Wide.leafAB = fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then Entry.blkT (fun U => leafCB U || (rdP U).isSome) k (P.drop 3) else some false := by
  funext k P
  rw [Entry.leafP,Tool.leafKR_eq,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
theorem inE_computable : Computable₂ Entry.inE := by
  have h : Computable fun p : ℕ × Pat => Back.askP (fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then Entry.blkT (fun U => leafCB U || (rdP U).isSome) k (P.drop 3) else some false) p.1 p.2 := by comp
  unfold Entry.inE
  rw [leafPE_plain]
  exact h
/-- **One partial recursive test for `OrdE`**: it halts on every valid tape with a rank, and its answer is right on every tape. -/
theorem ordE_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ Entry.OrdE P := by
  refine ⟨run Entry.inE,run_partrec inE_computable,fun P v r => ?_,fun P b m => ?_⟩
  · obtain ⟨N,h⟩ := Entry.inE_halts v r
    obtain ⟨_,m,_⟩ := run_spec ⟨N,h N le_rfl⟩
    exact Part.dom_iff_mem.mpr ⟨_,m⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    cases b with
    | true => exact ⟨fun _ => Entry.inE_yes h,fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h),fun c => absurd c (Entry.inE_no h)⟩

variable {A : ℕ → Pat} {L : Pat → Prop} {lN : ℕ → Pat → Option CutAddr}
theorem nameH_computable (hl : Computable₂ lN) (hA : Computable A) : Computable₂ (Entry.nameH lN A) :=
  RC.plain (r_Entry_nameH (.of_computable (hl.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))) (.of_computable (hA.comp .snd)) (.of_computable .fst) (.of_computable .snd))
/-- **For every computable program on the leaves and every computable table**: one partial recursive function names the ranks on `NamedH L A`, and it never returns a wrong name. -/
theorem namesH_of (hl : Computable₂ lN) (hA : Computable A) (nl : Entry.Namer lN L) (ok : AtomsOk epsStep A) :
    ∃ f : Pat →. CutAddr, Partrec f ∧ NamesBy (Entry.NamedH L A) f ∧ ∀ P, ∀ i ∈ f P, Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  refine ⟨_,run_partrec (nameH_computable hl hA),fun P x k _ r _ => ?_,fun _ _ m => let ⟨_,h⟩ := Nat.rfindOpt_spec m; Entry.nameH_sound nl ok h⟩
  obtain ⟨N,a⟩ := Entry.nameH_halts nl ok k
  obtain ⟨i,m,j,e⟩ := run_spec ⟨N,a N le_rfl⟩
  obtain ⟨_,y,s,d⟩ := Entry.nameH_sound nl ok e
  exact ⟨i,m,hasRankRaw_unique s r ▸ d⟩
theorem leafQN_computable : Computable₂ Entry.leafQN := by
  have h : ∀ V : Pat, Computable fun p : ℕ × Pat => (leafN p.1 p.2).orElse fun _ => if p.2 = Count.coreU then leafN p.1 V else none := fun V => by comp
  exact h _
/-- **The class with `farQ`** (`far_named`). -/
theorem namesH_right : ∃ f : Pat →. CutAddr, Partrec f ∧ NamesBy (Entry.NamedH Entry.LeafQ tabU) f ∧ ∀ P, ∀ i ∈ f P, Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  namesH_of leafQN_computable tabU_spec.1 Entry.queNamer tabU_ok
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.nameH_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.nameH_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.far_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.namesH_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.ordE_test
