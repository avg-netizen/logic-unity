import LogicUnity.CrossRepo.RoadCrossRootWqoEcut

/-!
# CROSS-ROOT: the calls of the canonical tapes of expressions and descriptions

`seqE w n` changes the expression `w` (a point `S_i(p,q,s)`, or the seed `C`) along its last digit. **`seqE_call`**: if `seqE w n = some v`, call `n` of the canonical tape of `w` has the rank `v.val`.
* last digit `ω^(o+c+1)`: it becomes `2^(n+1)` digits `ω^(o+c)`;
* last digit `ω^(o+e)`, `e` a limit: `e` becomes `e[2^(n+1)-1]` of mathlib;
* last digit a point `w`: `w` becomes `w[n]`;
* no digit, `S_i(p,q,0)`: `q` becomes `q[n]`; last digit 1, `S_i(p,q,s+1)`: the call is `S_i(p,q[n],S_i(p,q,s)+1)`.
**`seqE_none`**: there is no answer exactly if this path ends at the seed (`toSeed`). No normal form is assumed.
**`idx_new`, `idx_succ`, `idx_zero`**: the same for the canonical tape of a description (rank `ε_x`); at a successor `ε_(a+1)` call `n` is the tower of `2^(n+1)+1` powers of ω with top `ε_a·2`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
variable {U V W X : Pat} {a b c d x y z : O} {n m k i : ℕ} {f g : ℕ → O} {φ G : O → O} {T : ℕ → Pat} {w v u : Expr} {s s' t : Cnf}

/-! ## One call -/

/-- After the copy steps, call `n` of `stem++V` is a block of rank `x`. -/
def Call (V : Pat) (n : ℕ) (x : O) : Prop := ∃ g, Later V g ∧ g n = x

theorem Later.call (l : Later V g) (n : ℕ) : Call V n (g n) := ⟨g,l,rfl⟩
theorem Call.cast (h : Call V n x) (e : x = y) : Call V n y := e ▸ h

/-- The rank of a call is determined by the tape. -/
theorem Call.seq (h : Call V n x) (r : Ranked (stem++V)) : HasRankRaw (seqT (stem++V) r n) x := by
  obtain ⟨g,l,rfl⟩ := h; exact l.seq r n
theorem Call.unique (h : Call V n x) (k : Call V n y) (r : Ranked (stem++V)) : x = y := hasRankRaw_unique (h.seq r) (k.seq r)

theorem Call.letter (h : Call X n x) (s : Advances T G) (hU : Block U (G a)) (pos : 0 < U.length) (k : Block X b) :
    Call (U++placed T X (slot U)) n (G (a+x)) := by
  obtain ⟨g,l,rfl⟩ := h; exact (l.letter s hU pos k).call n
theorem Call.mul (h : Call V n x) (u : Block U a) (k : Block V b) : Call (product U V) n (a*x) := by
  obtain ⟨g,l,rfl⟩ := h; exact (l.mul u k).call n

/-- Calls go down. -/
theorem Call.lt (h : Call V n x) (k : Block V b) : x < b := by
  obtain ⟨g,⟨D,p,m,lo,fit,calls⟩,rfl⟩ := h
  obtain ⟨X,e,bX⟩ := calls n
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=(stem++D).length+1) (by omega) (by simp)).1
  change Raw.case (stem++(D++[nodeRow p ((stem++D).length+1)])) = .limit at c
  have r := (m.block k).rank
  have st : rawStep (stem++(D++[nodeRow p ((stem++D).length+1)])) n = some (stem++X) := by simp only [rawStep,c]; exact e
  refine limit_below (m.block k).root c r (Reaches.trans (.refl _) (Relation.ReflTransGen.single ⟨n,st⟩)) bX.rank fun q => ?_
  have acc := raw_calls_accessible r
  rw [← q] at st
  exact (acc.rec (motive := fun P _ => ¬ rawStep P n = some P) fun P _ ih h => ih P ⟨n,h⟩ h) st

/-! ## The coefficient of a step -/


/-- **The call of a step** `S_i(p,q,·)` that follows a block of rank `z`: call `n` of the block of `q` replaces `q`. -/
theorem Call.head {P Q : Pat} {p q z : O} (h : Call Q n x) (hP : Block P p) (hQ : Block Q q) (i : ℕ)
    (hU : Block U z) (e : (ω:O)^z = z) (pos : 0 < U.length) :
    Call (U ++ stp i P Q (slot U)) n (nextOf (level p (stage εF i) x) z) := by
  have L := support epsilon_jump i
  obtain ⟨g,l,rfl⟩ := h
  set L0 := lifted epsStep i (slot U) with hL0
  have sl : slot U + L0.length = slot (U++L0) := by rw [slot_add]
  have split : ∀ X, U ++ stp i P X (slot U) =
      layer (slot (U++L0)-3) ((U++L0) ++ atBlock P (slot U) (slot (U++L0))) X := by
    intro X
    rw [← place_at,List.append_assoc]
    congr 1
    show L0 ++ placed (atBlock P (slot U)) X (slot U + L0.length) = _
    rw [sl]
  have law : ∀ ⦃X x⦄, Block X x → Block (layer (slot (U++L0)-3) ((U++L0) ++ atBlock P (slot U) (slot (U++L0))) X)
      (nextOf (level p (stage εF i) x) z) := by
    intro X x b
    rw [← split]
    exact (linked_level hP b L).step hU e pos
  have u := law unit
  rw [show ∀ (j : ℕ) (V : Pat), layer j V [] = V from fun j V => by simp [Product.layer,relabel]] at u
  rw [split]
  exact (l.layer (φ := fun x => nextOf (level p (stage εF i) x) z) u hQ law).call n

/-- The next point above `p`. -/
theorem next_first (F : O → O) (hF : IsNormal F) (eF : EpsilonRange F) (p q : O) : nextOf (level p F q) p = sectionAfter F p q 0 := by
  rw [next_offset (level_normal hF eF p q)]; unfold sectionAfter; rw [add_zero]

/-- The next point of a smaller coefficient after a point of `q`. -/
theorem next_lower (F : O → O) (hF : IsNormal F) (eF : EpsilonRange F) {p q x z : O} (l : x < q) (pz : p < z) (m : z ∈ Set.range (level p F q)) :
    nextOf (level p F x) z = sectionAfter F p x (z+1) := by
  have fx := sectionAfter_eq_self_of_sec_fix hF eF pz (sec_fix p hF (eF.pos 0) l m).1
  have n := level_normal hF eF p x
  unfold sectionAfter at fx ⊢
  rw [← add_assoc,← next_at n,fx]

/-! ## The program -/

def mkN (e : ONote) : NONote := if h : e.NF then ⟨e,h⟩ else 0
theorem mkN_repr {e : ONote} (h : e.NF) : (mkN e).repr = e.repr := by unfold mkN; rw [dif_pos h]; rfl

/-- What a call does with a sum of digits. -/
inductive Act
  | head
  | succ (s : Cnf)
  | new (s : Cnf)
  | no

/-- One more digit in front. -/
def Act.cons (d : Option Expr × NONote) : Act → Act
  | .head => .head
  | .succ s => .succ (d::s)
  | .new s => .new (d::s)
  | .no => .no

/-- The last digit `ω^(o+e)`; `r`: the answer if `e = 0`. -/
def lastA (o : Option Expr) (e : NONote) (n : ℕ) (r : Act) : Act := match e.1.fundamentalSequence with
  | .inl none => r
  | .inl (some c) => .new (List.replicate (2^(n+1)) (o,mkN c))
  | .inr f => .new [(o,mkN (f (ix n)))]

/-- The answer for the last digit `ω^w = w`. -/
def ptA : Option Expr → Act
  | none => .no
  | some v => .new [(some v,0)]

/-- The answer for a point from the answers for its sum and its coefficient. -/
def mvA (i : ℕ) (u v : Expr) (q : Option Expr) : Act → Option Expr
  | .no => none
  | .new s => some (.move i u v s)
  | .head => q.map fun q => .move i u q []
  | .succ s => q.map fun q => .move i u q [(some (.move i u v s),0),(none,0)]

mutual
/-- **Call `n` of the canonical tape of an expression, as an expression.** -/
def seqE : Expr → ℕ → Option Expr
  | .seed, _ => none
  | .move i u v s, n => mvA i u v (seqE v n) (seqS s n)
/-- The same for a sum. -/
def seqS : Cnf → ℕ → Act
  | [], _ => .head
  | (none,e)::t, n => if t.isEmpty then lastA none e n (.succ []) else (seqS t n).cons (none,e)
  | (some w,e)::t, n => if t.isEmpty then lastA (some w) e n (ptA (seqE w n)) else (seqS t n).cons (some w,e)
end

mutual
/-- The path of the last letters ends at the seed. -/
def toSeed : Expr → Bool
  | .seed => true
  | .move _ _ v s => match lastS s with
    | some b => b
    | none => toSeed v
/-- `none`: the path goes on in the coefficient. -/
def lastS : Cnf → Option Bool
  | [] => none
  | (none,e)::t => if t.isEmpty then (if e.1 = 0 then none else some false) else lastS t
  | (some w,e)::t => if t.isEmpty then some (if e.1 = 0 then toSeed w else false) else lastS t
end

/-! ## Values of sums -/

theorem sum_append (F : O → O) : ∀ s t : Cnf, cnfVal F (s++t) = cnfVal F s + cnfVal F t
  | [], t => by rw [List.nil_append,cnfVal,zero_add]
  | (o,e)::s, t => by rw [List.cons_append,cnfVal_cons,cnfVal_cons,sum_append F s t,add_assoc]

theorem sum_copies (F : O → O) (o : Option Expr) (e : NONote) : ∀ k : ℕ, cnfVal F (List.replicate k (o,e)) = ω^optExp F o e*(k:O)
  | 0 => by simp [cnfVal]
  | k+1 => by
    rw [List.replicate_succ',sum_append,sum_copies F o e k,cnfVal_cons,cnfVal,add_zero,Nat.cast_succ,mul_add_one]

theorem sum_single (F : O → O) (o : Option Expr) (e : NONote) : cnfVal F [(o,e)] = ω^optExp F o e := by rw [cnfVal_cons,cnfVal,add_zero]

theorem blkWS_append (T : ℕ → Pat) : ∀ (s t : Cnf) (U : Pat), blkWS T U (s++t) = blkWS T (blkWS T U s) t
  | [], _, _ => by rw [List.nil_append]; rw [blkWS]
  | (none,_)::s, t, U => by rw [List.cons_append,blkWS,blkWS,blkWS_append T s t]
  | (some _,_)::s, t, U => by rw [List.cons_append,blkWS,blkWS,blkWS_append T s t]

theorem fs_zero {e : ONote} (h : e.fundamentalSequence = .inl none) : e = 0 := by
  have := e.fundamentalSequence_has_prop; rwa [h] at this
theorem fs_succ {e c : ONote} (N : e.NF) (h : e.fundamentalSequence = .inl (some c)) : c.NF := by
  have := e.fundamentalSequence_has_prop; rw [h] at this; exact this.2 N
theorem fs_lim {e : ONote} {f : ℕ → ONote} (N : e.NF) (h : e.fundamentalSequence = .inr f) (i : ℕ) : (f i).NF := by
  have := e.fundamentalSequence_has_prop; rw [h] at this; exact (this.2.1 i).2.2 N

/-! ## The letters of a digit -/

/-- The block of a digit. -/
def dig : Option Expr → NONote → Pat
  | none, e => cutW e.1
  | some w, e => product (blkW w) (cutW e.1)

theorem dig_block : ∀ (o : Option Expr) (e : NONote), Block (dig o e) (ω^optExp εF o e)
  | none, e => cutW_block e.1 e.2
  | some w, e => by
    have p := (blkW_block w).1.mul (cutW_block e.1 e.2)
    rw [optExp,opow_add,w.val_eps epsilon_jump]; exact p

theorem blkWS_cons (T : ℕ → Pat) (U : Pat) (o : Option Expr) (e : NONote) (t : Cnf) :
    blkWS T U ((o,e)::t) = blkWS T (U++placed T (dig o e) (slot U)) t := by cases o <;> rw [blkWS] <;> rfl

theorem dig_first (o : Option Expr) {e : NONote} {c : ONote} (h : e.1.fundamentalSequence = .inl (some c)) :
    First (dig o e) (ω^optExp εF o (mkN c)) := by
  have q := cutW_first e.2 h
  cases o with
  | none => rw [optExp,mkN_repr (fs_succ e.2 h)]; exact q
  | some w =>
    rw [optExp,opow_add,w.val_eps epsilon_jump,mkN_repr (fs_succ e.2 h)]
    exact q.mul (blkW_block w).1 (cutW_block e.1 e.2)

theorem dig_later (o : Option Expr) {e : NONote} {f : ℕ → ONote} (h : e.1.fundamentalSequence = .inr f) (n : ℕ) :
    Call (dig o e) n (ω^optExp εF o (mkN (f (ix n)))) := by
  have q := (cutW_later e.2 h).call n
  cases o with
  | none => rw [optExp,mkN_repr (fs_lim e.2 h _)]; exact q
  | some w =>
    rw [optExp,opow_add,w.val_eps epsilon_jump,mkN_repr (fs_lim e.2 h _)]
    exact q.mul (blkW_block w).1 (cutW_block e.1 e.2)

/-! ## The law -/

/-- What an answer for a sum says of the tape. -/
def SumOk (s : Cnf) (n : ℕ) : Act → Prop
  | .new s' => ∀ {T : ℕ → Pat} {G : O → O} {U : Pat} {a : O}, Jumps T G → Block U (G a) → 0 < U.length →
      Call (blkWS T U s) n (G (a + cnfVal εF s'))
  | .succ s' => s = s'++[(none,0)]
  | .head => s = []
  | .no => True

theorem SumOk.cons {A : Act} (o : Option Expr) (e : NONote) (h : SumOk t n A) (ne : t ≠ []) : SumOk ((o,e)::t) n (A.cons (o,e)) := by
  cases A with
  | head => exact absurd h ne
  | no => trivial
  | succ s' => rw [Act.cons]; show _ = _; rw [show t = _ from h]; rfl
  | new s' =>
    intro T G U a j b l
    rw [blkWS_cons]
    have := h j (j.advances.index (dig_block o e) b l) (by rw [List.length_append]; omega)
    rwa [add_assoc,← cnfVal_cons] at this

theorem lastA_ok (o : Option Expr) (e : NONote) (n : ℕ) {r : Act} (h : e = 0 → SumOk [(o,e)] n r) : SumOk [(o,e)] n (lastA o e n r) := by
  unfold lastA
  split
  next q => exact h (Subtype.ext (fs_zero q))
  next c q =>
    intro T G U a j b l
    rw [blkWS_cons,blkWS,sum_copies]
    exact ((dig_first o q).letter j.advances b l (dig_block o e)).call n
  next f q =>
    intro T G U a j b l
    rw [blkWS_cons,blkWS,sum_single]
    exact (dig_later o q n).letter j.advances b l (dig_block o e)

mutual
/-- **The calls of the canonical tape of an expression.** -/
theorem seqE_call : ∀ (w : Expr) (n : ℕ) {v : Expr}, seqE w n = some v → Call (blkW w) n (v.val εF)
  | .seed, _, _, h => by rw [seqE] at h; cases h
  | .move i u v s, n, w', h => by
    have L := support epsilon_jump i
    obtain ⟨bu,lu⟩ := blkW_block u
    obtain ⟨bv,_⟩ := blkW_block v
    have eu := u.val_eps epsilon_jump
    have j := linked_level bu bv L
    have b := j.step bu eu lu
    have b0 := b
    rw [next_offset j.normal] at b
    have pos : 0 < (blkW u ++ stp i (blkW u) (blkW v) (slot (blkW u))).length := by rw [List.length_append]; omega
    have k := seqS_call s n
    rw [seqE] at h
    rw [blkW]
    generalize seqS s n = A at h k
    cases A with
    | no => cases h
    | new s' =>
      obtain rfl := Option.some.inj h
      rw [Expr.val]
      exact k j b pos
    | head =>
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain rfl : s = [] := k
      rw [blkWS,Expr.val,cnfVal,← next_first _ L.normal L.eps]
      exact (seqE_call v n hq).head bu bv i bu eu lu
    | succ s' =>
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain rfl : s = s'++[(none,0)] := k
      have c := seqE_call v n hq
      have bs := blkWS_block s' j b pos
      have ez : (ω:O)^((Expr.move i u v s').val εF) = (Expr.move i u v s').val εF := Expr.val_eps epsilon_jump _
      have ev : (Expr.move i u v s').val εF = level (u.val εF) (stage εF i) (v.val εF) (offset (level (u.val εF) (stage εF i) (v.val εF)) (u.val εF) + cnfVal εF s') := by
        rw [Expr.val]; rfl
      rw [blkWS_append,blkWS_cons,blkWS,show dig none 0 = [] from rfl,placed_nil]
      rw [← ev] at bs
      refine (c.head bu bv i bs.1 ez bs.2).cast ?_
      have lt : q.val εF < v.val εF := by
        exact c.lt bv
      have sv : cnfVal εF [(some (Expr.move i u v s'),0),(none,0)] = (Expr.move i u v s').val εF + 1 := by
        rw [cnfVal_cons,sum_single,optExp,optExp,show (0:NONote).repr = 0 from rfl,add_zero,ez,opow_zero]
      rw [next_lower _ L.normal L.eps lt ((section_tail L.normal L.eps _ _ _).mp ⟨cnfVal εF s',by rw [Expr.val]⟩).1 ⟨_,ev.symm⟩]
      conv_rhs => rw [Expr.val,sv]
theorem seqS_call : ∀ (s : Cnf) (n : ℕ), SumOk s n (seqS s n)
  | [], _ => by rw [seqS]; rfl
  | (none,e)::t, n => by
    rw [seqS]
    split_ifs with h
    · obtain rfl := List.isEmpty_iff.mp h
      exact lastA_ok none e n fun z => by subst z; rfl
    · exact (seqS_call t n).cons none e (fun q => h (List.isEmpty_iff.mpr q))
  | (some w,e)::t, n => by
    rw [seqS]
    split_ifs with h
    · obtain rfl := List.isEmpty_iff.mp h
      refine lastA_ok (some w) e n fun z => ?_
      subst z
      cases q : seqE w n with
      | none => trivial
      | some v =>
        intro T G U a j b l
        rw [blkWS_cons,blkWS,sum_single,optExp,show (0:NONote).repr = 0 from rfl,add_zero,v.val_eps epsilon_jump]
        have := (seqE_call w n q).letter j.advances b l (blkW_block w).1
        rwa [show dig (some w) 0 = blkW w from product_empty _]
    · exact (seqS_call t n).cons (some w) e (fun q => h (List.isEmpty_iff.mpr q))
end

/-! ## When there is an answer -/

/-- The path ends in the same way. -/
def SameEnd : Option Bool → Act → Prop
  | none, .head => True
  | none, .succ _ => True
  | some true, .no => True
  | some false, .new _ => True
  | _, _ => False

theorem SameEnd.cons {r : Option Bool} {A : Act} (d : Option Expr × NONote) (h : SameEnd r A) : SameEnd r (A.cons d) := by
  cases A <;> rcases r with _|_|_ <;> first | exact h

theorem lastA_end (o : Option Expr) (e : NONote) (n : ℕ) {r : Act} {b : Option Bool} (h : e.1 = 0 → SameEnd b r) :
    SameEnd (if e.1 = 0 then b else some false) (lastA o e n r) := by
  have p := e.1.fundamentalSequence_has_prop
  rcases q : e.1.fundamentalSequence with (_|c)|f <;> rw [q] at p <;> simp only [lastA,q]
  · rw [if_pos (fs_zero q)]; exact h (fs_zero q)
  · rw [if_neg]; · trivial
    intro z
    have := p.1
    rw [z] at this
    exact absurd this.symm (Order.succ_ne_bot _)
  · rw [if_neg]; · trivial
    intro z
    have := p.1
    rw [z] at this
    exact this.1 isMin_bot

mutual
theorem seqE_end : ∀ (w : Expr) (n : ℕ), seqE w n = none ↔ toSeed w = true
  | .seed, _ => by rw [seqE,toSeed]; simp
  | .move i u v s, n => by
    have k := seqS_end s n
    have h := seqE_end v n
    rw [seqE,toSeed]
    generalize seqS s n = A at k ⊢
    generalize lastS s = r at k ⊢
    cases A <;> rcases r with _|_|_ <;> first | exact absurd k id | (cases c : seqE v n <;> simp_all [mvA])
theorem seqS_end : ∀ (s : Cnf) (n : ℕ), SameEnd (lastS s) (seqS s n)
  | [], _ => by rw [lastS,seqS]; trivial
  | (none,e)::t, n => by
    rw [lastS,seqS]
    by_cases h : t.isEmpty = true
    · rw [if_pos h,if_pos h]
      exact lastA_end none e n (b:=none) fun _ => trivial
    · rw [if_neg h,if_neg h]; exact (seqS_end t n).cons _
  | (some w,e)::t, n => by
    rw [lastS,seqS]
    by_cases h : t.isEmpty = true
    · rw [if_pos h,if_pos h]
      have q := seqE_end w n
      have := lastA_end (some w) e n (b:=some (toSeed w)) (r:=ptA (seqE w n)) fun _ => by
        cases c : seqE w n with
        | none => rw [q.mp c]; trivial
        | some v => rw [show toSeed w = false by rw [← Bool.not_eq_true,← q,c]; simp]; trivial
      split_ifs at this ⊢ <;> exact this
    · rw [if_neg h,if_neg h]; exact (seqS_end t n).cons _
end

/-- **There is no answer exactly if the path of the last letters ends at the seed**, for one `n` or for all. -/
theorem seqE_none (w : Expr) (n : ℕ) : seqE w n = none ↔ toSeed w = true := seqE_end w n

/-! ## Epsilon numbers -/

/-- The canonical tape of `ε_x`, `x` the value of the sum. -/
def idxT (s : Cnf) : Pat := blkWS epsStep (Product.advance atomRows) s

theorem idxT_desc (D : Desc) : tapeW D = idxT D.sum := rfl

theorem idxT_block (s : Cnf) : Block (idxT s) (ε_ (cnfVal εF s)) ∧ 0 < (idxT s).length := by
  have := blkWS_block s epsilon_jump firstEpsilon_block (by decide)
  rwa [zero_add] at this

/-- **`ε_x[n] = ε_(x[n])` at limits `x`.** -/
theorem idx_new (h : seqS s n = .new s') : Call (idxT s) n (ε_ (cnfVal εF s')) := by
  have k := seqS_call s n
  rw [h] at k
  have := k epsilon_jump firstEpsilon_block (by decide)
  rwa [zero_add] at this

/-- **At a successor**: a tower with top `ε_a·2`. -/
theorem idx_succ (h : seqS s n = .succ s') : Call (idxT s) n (tw (2^(n+1)+1) (ε_ (cnfVal εF s')*2)) := by
  have k := seqS_call s n
  rw [h] at k
  obtain rfl : s = s'++[(none,0)] := k
  obtain ⟨b,l⟩ := idxT_block s'
  unfold idxT at b l ⊢
  rw [blkWS_append,blkWS_cons,blkWS,show dig none 0 = [] from rfl,placed_nil]
  exact (eps_calls b l).call n

/-- **At `ε₀`**: a tower of ω. -/
theorem idx_zero (n : ℕ) : Call (idxT []) n (tw (2^(n+1)+1) 1) := by
  rw [idxT,blkWS]; exact eps0_calls.call n

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seqE_call
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seqE_none
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.idx_new
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.idx_succ
