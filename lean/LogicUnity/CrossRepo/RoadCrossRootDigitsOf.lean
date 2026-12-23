import LogicUnity.CrossRepo.RoadCrossRootWalkEnd
import LogicUnity.CrossRepo.RoadCrossRootAddition
import LogicUnity.CrossRepo.RoadCrossRootCantor

/-!
# CROSS-ROOT: the digits of a named ordinal, computed by one descent

`digits_exist` is classical and Codex's `findTerms` finds the digits by a scan over codes.
Here one tape of the cone of a chain root descends by calls and cuts. It always has the form
`base ++ stack (sumRows pre) (leaf ++ U)`: the digits found so far and a working block `U`.
The only information used about the ordinal `x` is an oracle: is `x` below the rank of the
tape at the end of a given walk.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q U V W X D B : Pat} {a b c v x y : O}
variable {n : ℕ} {ss : List Step} {pre ds : Digits} {lt : List Step → Bool}

/-! ## The least index passing a test -/

def firstOk (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | f+1,m => if p m then some m else firstOk p f (m+1)

theorem firstOk_some {p : ℕ → Bool} : ∀ {f m r : ℕ}, firstOk p f m = some r →
    m ≤ r ∧ p r = true ∧ ∀ j, m ≤ j → j < r → p j = false
  | 0,_,_,h => by cases h
  | f+1,m,r,h => by
    rw [firstOk] at h
    by_cases c : p m = true
    · rw [if_pos c] at h
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl,c,fun j a b => absurd b (by omega)⟩
    · rw [if_neg c] at h
      obtain ⟨l,q,z⟩ := firstOk_some h
      refine ⟨by omega,q,fun j a b => ?_⟩
      rcases a.eq_or_lt with rfl|a
      · simpa using c
      · exact z j a b

theorem firstOk_lt {p : ℕ → Bool} : ∀ {f m r : ℕ}, firstOk p f m = some r → r < m+f
  | 0,_,_,h => by cases h
  | f+1,m,r,h => by
    rw [firstOk] at h
    by_cases c : p m = true
    · rw [if_pos c] at h
      obtain rfl := Option.some.inj h
      omega
    · rw [if_neg c] at h
      have := firstOk_lt h
      omega

theorem firstOk_none {p : ℕ → Bool} : ∀ {f m j : ℕ}, firstOk p f m = none → m ≤ j → j < m+f →
    p j = false
  | 0,_,_,_,a,b => absurd b (by omega)
  | f+1,m,j,h,a,b => by
    rw [firstOk] at h
    by_cases c : p m = true
    · rw [if_pos c] at h; cases h
    · rw [if_neg c] at h
      rcases a.eq_or_lt with rfl|a
      · simpa using c
      · exact firstOk_none h a (by omega)

theorem firstOk_total {p : ℕ → Bool} : ∀ {k m : ℕ}, p (m+k) = true →
    ∃ r, ∀ f, k < f → firstOk p f m = some r
  | 0,m,h => ⟨m,fun f l => by
      obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      rw [firstOk,if_pos (by simpa using h)]⟩
  | k+1,m,h => by
    by_cases c : p m = true
    · refine ⟨m,fun f l => ?_⟩
      obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      rw [firstOk,if_pos c]
    · obtain ⟨r,z⟩ := firstOk_total (p:=p) (k:=k) (m:=m+1) (by rwa [show m+1+k=m+(k+1) by omega])
      refine ⟨r,fun f l => ?_⟩
      obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      rw [firstOk,if_neg c]
      exact z g (by omega)

/-! ## The program -/

/-- The state: the walk so far, the digits found, the working block. -/
structure DState where
  walk : List Step
  pre : Digits
  block : Pat

/-- The rows of the block after child `i`. -/
def childRows (U : Pat) (i : ℕ) : Pat := ((rawStep (stem++U) i).getD []).drop 3

/-- The walk to the tape of `pre ++ [(D,j+1)]` with one more copy of `D` as working block. -/
def copyWalk (s : DState) (D : Pat) (j : ℕ) : List Step :=
  s.walk ++ [.call (Nat.log2 (j+2)),
    .cut (2+(sumRows s.pre).length+(D.length+1)*(j+2))]

/-- The walk to the tape whose working block is the first `m` rows of the present one. -/
def cutWalk (s : DState) (m : ℕ) : List Step := s.walk ++ [.cut (3+(sumRows s.pre).length+m)]

/-- One step. Empty block: stop. Otherwise cut to the shortest proper prefix of the block that is
still above `x`; if there is none, make the transient call, or take the digit at an initial
node, or call the least child above `x`. The left result is the next state, the right result
the digits with the walk to their tape. -/
def dstep (lt : List Step → Bool) (f : ℕ) (s : DState) : Option (DState ⊕ (Digits × List Step)) :=
  if s.block = [] then
    some (.inr (s.pre,s.walk ++ [.cut (2+(sumRows s.pre).length)]))
  else match firstOk (fun m => lt (cutWalk s m)) s.block.length 0 with
  | some m => some (.inl ⟨cutWalk s m,s.pre,s.block.take m⟩)
  | none =>
    if Raw.case (stem++s.block) = .M then
      some (.inl ⟨s.walk ++ [.call 0],s.pre,childRows s.block 0⟩)
    else if s.block = initial s.block.dropLast then
      (firstOk (fun j => lt (copyWalk s s.block.dropLast j)) f 0).map fun j =>
        .inl ⟨copyWalk s s.block.dropLast j,s.pre ++ [(s.block.dropLast,j+1)],s.block.dropLast⟩
    else (firstOk (fun i => lt (s.walk ++ [.call i])) f 0).map fun i =>
      .inl ⟨s.walk ++ [.call i],s.pre,childRows s.block i⟩

def dloop (lt : List Step → Bool) (b : ℕ) : ℕ → DState → Option (Digits × List Step)
  | 0,_ => none
  | f+1,s => (dstep lt b s).bind fun
    | .inl t => dloop lt b f t
    | .inr r => some r

/-! ## Rows of sums -/

theorem lift_lift (p q : ℕ) (X : Pat) : Lift p (Lift q X) = Lift (q+p) X := by
  simp only [Lift,List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp,mapRow,List.map_map]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp,sh]
  split_ifs <;> omega

theorem lift_zero (X : Pat) : Lift 0 X = X := by
  exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 3 r).trans (List.map_id X)

theorem stack_nil (X : Pat) : Above.stack [] X = X := by
  simp only [Above.stack,List.length_nil,lift_zero,List.nil_append]

theorem stack_empty (X : Pat) : Above.stack X [] = X := by simp [Above.stack,Lift]

theorem lift_len (p : ℕ) (X : Pat) : (Lift p X).length = X.length := by simp [Lift]

theorem stack_len (X Y : Pat) : (Above.stack X Y).length = X.length+Y.length := by
  simp [Above.stack,Lift]

theorem lift_stack (p : ℕ) (X Y : Pat) :
    Lift p (Above.stack X Y) = Lift p X ++ Lift (X.length+p) Y := by
  rw [Above.stack,show Lift p (X++Lift X.length Y) = Lift p X ++ Lift p (Lift X.length Y) by
    simp [Lift],lift_lift]

theorem stack_assoc (X Y Z : Pat) :
    Above.stack (Above.stack X Y) Z = Above.stack X (Above.stack Y Z) := by
  rw [show Above.stack X (Above.stack Y Z) = X ++ Lift X.length (Above.stack Y Z) from rfl,
    lift_stack,Above.stack,stack_len,Above.stack,List.append_assoc,Nat.add_comm Y.length]

theorem sumRows_append (p q : Digits) :
    sumRows (p++q) = Above.stack (sumRows p) (sumRows q) := by
  induction p with
  | nil => rw [List.nil_append,sumRows,stack_nil]
  | cons h t ih =>
    obtain ⟨X,k⟩ := h
    rw [List.cons_append,sumRows,sumRows,ih,stack_assoc]

theorem sumRows_one (X : Pat) (k : ℕ) : sumRows [(X,k)] = reps (Above.leaf++X) k := by
  rw [sumRows,sumRows,stack_empty]

/-- The tape of a state. -/
def tapeOf (pre : Digits) (U : Pat) : Pat := base ++ Above.stack (sumRows pre) (Above.leaf++U)

theorem tape_copy (pre : Digits) (D : Pat) (k : ℕ) :
    tapeOf (pre++[(D,k)]) D =
      base ++ Above.stack (sumRows pre) (reps (Above.leaf++D) (k+1)) := by
  rw [tapeOf,sumRows_append,sumRows_one,stack_assoc,reps_next]

theorem tape_copy_two (pre : Digits) (D : Pat) (j : ℕ) :
    tapeOf (pre++[(D,j+1)]) D =
      base ++ Above.stack (sumRows pre) (reps (Above.leaf++D) (j+2)) := tape_copy pre D (j+1)

theorem tape_len (pre : Digits) (U : Pat) :
    (tapeOf pre U).length = 3+(sumRows pre).length+U.length := by
  rw [tapeOf,List.length_append,stack_len,List.length_append,
    show base.length=2 from rfl,show Above.leaf.length=1 from rfl]
  omega

theorem tape_prefix (pre : Digits) (h : D <+: U) : tapeOf pre D <+: tapeOf pre U := by
  obtain ⟨Y,rfl⟩ := h
  refine (List.prefix_append_right_inj base).mpr ?_
  simp only [Above.stack,Lift,List.map_append,←List.append_assoc]
  exact List.prefix_append ..

theorem tape_start (pre : Digits) (U : Pat) : base ++ sumRows pre <+: tapeOf pre U :=
  (List.prefix_append_right_inj base).mpr (List.prefix_append ..)

/-! ## The invariant -/

structure DGood (T : ℕ → Pat) (n : ℕ) (x : O) (s : DState) (v b y : O) : Prop where
  walk : cwalk (family T n) s.walk = some (tapeOf s.pre s.block)
  block : Block s.block b
  value : x = v+y
  room : y < b
  chain : ∀ ds z, Fits s.block ds z → Fits (ceilingRows T n) (s.pre++ds) (v+z)
  pos : NonemptyDigits s.pre

variable {s t : DState}

theorem DGood.fits (h : DGood T n x s v b y) : Fits (ceilingRows T n) s.pre v := by
  simpa using h.chain [] 0 (.nil _)

theorem DGood.rank (h : DGood T n x s v b y) : HasRankRaw (tapeOf s.pre s.block) (v+b) :=
  (h.fits.body.sum (Body.ofBlock h.block)).rank

theorem DGood.root (g : Jumps T F) (h : DGood T n x s v b y) : Root (tapeOf s.pre s.block) :=
  (rootAt g n).1.reached (cwalk_reach (rootAt g n).1 h.walk)

theorem walk_snoc {A R : Pat} {s : Step} (h : cwalk A ss = some P) (e : cstep P s = some R) :
    cwalk A (ss++[s]) = some R := by
  rw [cwalk_append,h]
  simp [cwalk,e]

theorem cut_prefix {k : ℕ} (h : Q <+: P) (e : Q.length = k) (two : 2 ≤ k) (l : k < P.length) :
    cstep P (.cut k) = some Q :=
  cut_iff.mpr ⟨two,l,by rw [←e]; exact (List.prefix_iff_eq_take.mp h).symm⟩

theorem rows_eq {i : ℕ} (e : rawStep (stem++U) i = some (stem++W)) : childRows U i = W := by
  rw [childRows,e,Option.getD_some]
  exact List.drop_left' rfl

/-- A call of the block is a call of the tape with the same index. -/
theorem DGood.call (h : DGood T n x s v b y) {i : ℕ}
    (e : rawStep (stem++s.block) i = some (stem++W)) :
    cwalk (family T n) (s.walk++[.call i]) = some (tapeOf s.pre W) := by
  have B := h.fits.body
  have L := Body.ofBlock h.block
  have e' : rawStep (base++(Above.leaf++s.block)) i = some (base++(Above.leaf++W)) := by
    simpa only [stem,List.append_assoc] using e
  obtain ⟨Z,z,q,_⟩ := lift_call B.valid B.stable L.valid L.isolated e'
  obtain rfl := List.append_cancel_left z
  refine walk_snoc h.walk ?_
  rw [cstep,tapeOf,tapeOf,stack_eq,stack_eq]
  exact q

theorem DGood.descend (h : DGood T n x s v b y) (d : InPlace s.block W) (k : Block W c)
    (l : y < c) (w : cwalk (family T n) ss = some (tapeOf s.pre W)) :
    DGood T n x ⟨ss,s.pre,W⟩ v c y :=
  ⟨w,k,h.value,l,fun ds z f => h.chain ds z (f.liftTo d),h.pos⟩

/-- The oracle answers whether `x` is below the rank at the end of a walk. -/
def Oracle (T : ℕ → Pat) (n : ℕ) (x : O) (lt : List Step → Bool) : Prop :=
  ∀ ss c, denotesE T (n,ss) c → (lt ss = true ↔ x < c)

theorem DGood.ask (h : DGood T n x s v b y) (o : Oracle T n x lt) (k : Block W c)
    (w : cwalk (family T n) ss = some (tapeOf s.pre W)) : lt ss = true ↔ y < c := by
  have r : HasRankRaw (tapeOf s.pre W) (v+c) := (h.fits.body.sum (Body.ofBlock k)).rank
  rw [o ss (v+c) ⟨_,w,r⟩,h.value]
  exact add_lt_add_iff_left v

/-! ## The copies at an initial node -/

theorem DGood.copy (h : DGood T n x s v b y) (e : s.block = initial D) (k : Block D c) (j : ℕ) :
    cwalk (family T n) (copyWalk s D j) = some (tapeOf (s.pre++[(D,j+1)]) D) := by
  let L := Above.leaf++D
  have pos : 0 < L.length := by simp [L,Above.leaf]
  have bd := valid_suffix_bounds k.powered.ok rfl (show base.length+1=3 by decide)
  have eqN : stem ++ initial D = (base++L)++[nodeRow 3 (slot D)] := by
    simp only [stem,initial,L,List.append_assoc]
  have tag : Raw.case (stem++initial D) = .limit := by rw [eqN]; exact case_node L 3 _
  have q : ∀ m, rawStep (stem++initial D) m = some (base++reps L (2^(m+1))) := by
    intro m
    rw [rawStep,tag,eqN]
    simpa only [reps,RawTransientClosure.layout_copies 3 L pos bd] using
      (E_suffix (U:=base) (B:=L) (h:=3) rfl le_rfl pos bd (slot D) (m+1))
  have B := h.fits.body
  have K := Body.ofBlock h.block
  have q' : rawStep (base++(Above.leaf++s.block)) (Nat.log2 (j+2)) =
      some (base++reps L (2^(Nat.log2 (j+2)+1))) := by
    rw [e]
    simpa only [stem,List.append_assoc] using q (Nat.log2 (j+2))
  obtain ⟨Z,z,r,_⟩ := lift_call B.valid B.stable K.valid K.isolated q'
  obtain rfl := List.append_cancel_left z
  have w : cwalk (family T n) (s.walk++[.call (Nat.log2 (j+2))]) =
      some (base++Above.stack (sumRows s.pre) (reps L (2^(Nat.log2 (j+2)+1)))) := by
    refine walk_snoc h.walk ?_
    rw [cstep,tapeOf,stack_eq,stack_eq]
    exact r
  have big : j+2 < 2^(Nat.log2 (j+2)+1) := Nat.lt_log2_self
  have len : ∀ m, (reps L m).length = (D.length+1)*m := by
    intro m
    rw [RawTransientClosure.copies_len]
    simp [L,Above.leaf]
  have cutn : (tapeOf (s.pre++[(D,j+1)]) D).length =
      2+(sumRows s.pre).length+(D.length+1)*(j+2) := by
    rw [tape_copy_two,List.length_append,stack_len,len,show base.length=2 from rfl]
    omega
  have step := cut_prefix (P:=base++Above.stack (sumRows s.pre) (reps L (2^(Nat.log2 (j+2)+1))))
    (Q:=tapeOf (s.pre++[(D,j+1)]) D) (k:=2+(sumRows s.pre).length+(D.length+1)*(j+2)) (by
      rw [tape_copy_two]
      refine (List.prefix_append_right_inj base).mpr ?_
      obtain ⟨Y,y⟩ := copies_mono big.le 3 L
      refine ⟨Lift (sumRows s.pre).length Y,?_⟩
      rw [show reps L (2^(Nat.log2 (j+2)+1)) = reps L (j+2)++Y from y.symm]
      simp [Above.stack,Lift,L]) cutn (by omega) (by
      rw [List.length_append,stack_len,len,show base.length=2 from rfl]
      have := (Nat.mul_lt_mul_left (Nat.succ_pos D.length)).mpr big
      simp only [Nat.succ_eq_add_one] at this
      omega)
  have := walk_snoc w step
  rwa [List.append_assoc] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Walk
