import LogicUnity.CrossRepo.RoadCrossRootWqoWix
/-!
# CROSS-ROOT: trees with blocks as letters, the syntax

`Bl`: blocks of any rank `ω^e`. Leaves are the tapes of `BlkM` (so also every described tree); `mul`, `pow`, `slf` are product, `layer 1` and `ready`;
a row stands over a block of epsilon rank. `St`: the ε-step or an inscribed step whose parts are blocks of epsilon rank from the seed on.
`Ww`: words; a letter is any block. The amount of a letter of rank `ω^e` over a word of amount `c` is `c·ω^e`; its exponent `e` is below `ε₀` or from the seed on.
A closing needs no marker: its step is the largest step of its word.
* `Bl.ex`: the exponent `e`, a normal term.
* `ofD_spec`: every description of the recursive class is an atom of the same rank.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x y a b s r z m ρ β : O} {i j n : ℕ} {U V X : Pat} {G : O → O} {L M S : ℕ → Pat} {f g : O → O}

/-! ## From descriptions to atoms -/

/-- `n` times `ω^e` before `r`. -/
def rp (e : Tm) : ℕ → Tm → Tm
  | 0, r => r
  | n+1, r => place e (rp e n r)

theorem rp_spec {e r : Tm} (h : e.Nf) (k : r.Nf) : ∀ n : ℕ, (rp e n r).Nf ∧ (rp e n r).val = ω^e.val*(n:O) + r.val
  | 0 => ⟨k,by rw [rp,Nat.cast_zero,mul_zero,zero_add]⟩
  | n+1 => by
    obtain ⟨u,v⟩ := rp_spec h k n
    obtain ⟨u',v'⟩ := place_spec h u
    refine ⟨u',?_⟩
    rw [rp,v',v,← add_assoc]
    congr 1
    rw [Nat.cast_succ,← Nat.cast_one,← Nat.cast_add,Nat.add_comm n 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

def noteO : ONote → Tm
  | .zero => .z
  | .oadd e n a => rp (noteO e) n (noteO a)

theorem noteO_spec : ∀ {o : ONote}, o.NF → (noteO o).Nf ∧ (noteO o).val = o.repr
  | .zero,_ => ⟨nz_z,vz⟩
  | .oadd e n a,h => by
    obtain ⟨p,q⟩ := noteO_spec h.fst
    obtain ⟨u,v⟩ := noteO_spec h.snd
    obtain ⟨i,j⟩ := rp_spec p u n
    exact ⟨i,by rw [noteO,j,q,v]; rfl⟩

/-- A notation below `ε₀`. -/
def noteT (f : NONote) : Tm := noteO f.1
theorem noteT_spec (f : NONote) : (noteT f).Nf ∧ (noteT f).val = f.repr := noteO_spec f.2

mutual
def ofEx : Expr → At
  | .seed => .sd
  | .move i p q c => .mv i (ofEx p) (ofEx q) (ofCnf c)
def ofCnf : Cnf → Tm
  | [] => .z
  | (none,e)::t => place (noteT e) (ofCnf t)
  | (some u,e)::t => place (add (.at (ofEx u) .z) (noteT e)) (ofCnf t)
end

mutual
theorem ofEx_spec : ∀ (u : Expr), Clean εF u → (ofEx u).Nf ∧ (ofEx u).val = u.val εF
  | .seed,_ => ⟨by rw [ofEx]; exact sd_nf,by rw [ofEx,At.val,Expr.val]⟩
  | .move i p q c,h => by
    obtain ⟨pr,cp,cq,cs,_⟩ := h
    obtain ⟨a,a'⟩ := ofEx_spec p cp
    obtain ⟨b,b'⟩ := ofEx_spec q cq
    obtain ⟨d,d'⟩ := ofCnf_spec c cs
    rw [ofEx]
    refine ⟨⟨a,b,d,?_,?_,?_⟩,by rw [At.val,a',b',d',Expr.val]⟩
    · rw [a']; exact p.val_ge_coreBound epsilon_jump
    · rw [a',b',d']; exact pr.1
    · rw [a',b',d']; exact pr.2
theorem ofCnf_spec : ∀ (c : Cnf), CleanSum εF c → (ofCnf c).Nf ∧ (ofCnf c).val = cnfVal εF c
  | [],_ => ⟨by rw [ofCnf]; exact nz_z,by rw [ofCnf,vz,cnfVal]⟩
  | (none,e)::t,h => by
    obtain ⟨a,b⟩ := ofCnf_spec t h
    obtain ⟨u,v⟩ := noteT_spec e
    obtain ⟨p,q⟩ := place_spec u a
    rw [ofCnf]
    exact ⟨p,by rw [q,v,b,cnfVal]⟩
  | (some w,e)::t,h => by
    obtain ⟨a,b⟩ := ofCnf_spec t h.2
    obtain ⟨c,d⟩ := ofEx_spec w h.1
    obtain ⟨u,v⟩ := noteT_spec e
    obtain ⟨u',v'⟩ := add_spec (nf_atom c) u
    obtain ⟨p,q⟩ := place_spec u' a
    rw [ofCnf]
    exact ⟨p,by rw [q,v',vat,v,b,d,cnfVal]⟩
end

/-- **Every description is an atom.** -/
def ofD : Desc → At
  | .low f => mkI (noteT f)
  | .idx c => mkI (ofCnf c)

theorem ofD_spec : ∀ {D : Desc}, D.Ok → (ofD D).Nf ∧ (ofD D).val = D.rank
  | .low f,_ => by
    obtain ⟨a,b⟩ := noteT_spec f
    obtain ⟨p,q⟩ := mkI_spec a
    exact ⟨p,by rw [ofD,q,b]; rfl⟩
  | .idx c,h => by
    obtain ⟨a,b⟩ := ofCnf_spec c h.1.clean
    obtain ⟨p,q⟩ := mkI_spec a
    exact ⟨p,by rw [ofD,q,b]; rfl⟩

/-- The exponent terms of `BlkM` as terms of the wider class. -/
def ofT (t : Te Ix) : Tm := ofTe (fun D : Ix => ofD D.d) t
theorem ofT_spec {t : Te Ix} (h : Nz t) : (ofT t).Nf ∧ (ofT t).val = vl t :=
  ofTe_spec (fun D => (ofD_spec D.ok).1) (fun D => (ofD_spec D.ok).2.trans D.rank_eq.symm) h

/-! ## Syntax -/

mutual
/-- Blocks. -/
inductive Bl
  | leaf (U : Pat)
  | mul (A B : Bl)
  | pow (A B : Bl)
  | slf (A : Bl)
  | stub (B : Bl)
  | row (B : Bl) (w : Ww)
  | big (B X : Bl) (w : Ww)
/-- Steps. -/
inductive St
  | eps
  | ins (i : ℕ) (p q : Bl)
/-- Words. -/
inductive Ww
  | st (s : St)
  | cat (a b : Ww)
  | cp (a : Ww)
  | ov (a : Ww) (X : Bl)
  | mk (a : Ww) (p : List Dir) (v : ℕ)
end

def Ww.dep : Ww → List Dir → Bool → Option ℕ
  | .cat _ _, [], _ => some 0
  | .cat a _, .l::p, o => a.dep p o
  | .cat _ b, .r::p, _ => b.dep p false
  | .cp a, .c::p, o => (a.dep p true).map fun d => if o = true then d else d+1
  | _, _, _ => none
def Ww.dS : Ww → List Dir → Option (ℕ × ℕ)
  | .cat a _, .l::p => a.dS p
  | .cp a, .c::p => match a.dep p true with
    | some m => some (m,0)
    | none => a.dS p
  | .mk w p v, [.s] => (w.dS p).map fun t => (t.1,t.2+v+1)
  | _, _ => none

mutual
def Bl.rows : Bl → Pat
  | .leaf U => U
  | .mul A B => product A.rows B.rows
  | .pow A B => layer 1 A.rows B.rows
  | .slf A => Calc.ready A.rows
  | .stub B => innRows B.rows
  | .row B w => B.rows ++ w.den (slot B.rows)
  | .big B _ w => B.rows ++ w.den (slot B.rows)
def St.step : St → ℕ → Pat
  | .eps => epsStep
  | .ins i p q => stp i p.rows q.rows
def Ww.den : Ww → ℕ → Pat
  | .st s => s.step
  | .cat a b => two a.den b.den
  | .cp a => capStep a.den
  | .ov a X => Product.placed a.den X.rows
  | .mk w p v => if (w.dS p).isSome = true then
      fun j => w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) else w.den
/-- The slot of the cut. -/
def Ww.mkpos : Ww → List Dir → ℕ → ℕ
  | .cat a _, [], j => j+(a.den j).length
  | .cat a _, .l::p, j => a.mkpos p j
  | .cat a b, .r::p, j => b.mkpos p (j+(a.den j).length)
  | .cp a, .c::p, j => a.mkpos p j
  | .mk w p _, .s::_, j => w.mkpos p j
  | _, _, j => j
end

/-- `X` is the block, or a factor, a base or an exponent in it. -/
def Bl.has (X : Pat) : Bl → Bool
  | .mul A B => decide ((Bl.mul A B).rows = X) || (A.has X || B.has X)
  | .pow A B => decide ((Bl.pow A B).rows = X) || (A.has X || B.has X)
  | .slf A => decide ((Bl.slf A).rows = X) || A.has X
  | A => decide (A.rows = X)
def St.has (X : Pat) : St → Bool
  | .eps => false
  | .ins _ p q => decide (p.rows = X) || decide (q.rows = X)
/-- `X` is a part of a step, a letter, or a factor of a letter. -/
def Ww.has (X : Pat) : Ww → Bool
  | .st s => s.has X
  | .cat a b => a.has X || b.has X
  | .cp a => a.has X
  | .ov a Y => a.has X || Y.has X
  | .mk a _ _ => a.has X

/-! ## The exponent and the amount -/

def atm : Option Tm → Option At
  | some (.at a .z) => some a
  | _ => none
/-- An atom from the seed on. -/
def atL (t : Option Tm) : Option At := (atm t).bind fun a => if large (.at a .z) = true then some a else none
/-- A letter that may be used: not empty, its exponent below `ε₀` or from the seed on. -/
def letB : Option Tm → Bool
  | some e => decide (e ≠ .z) && (small e || large e)
  | none => false

def oneT : Tm := .pw .z .z
def omT : Tm := pow oneT
def towT : Tm := pow omT
def natT (n : ℕ) : Tm := rp .z n .z
/-- The exponent of `v+1` rows to a cut at depth `n`. -/
def rpT (v : ℕ) : ℕ → Tm
  | 0 => pow (natT (v+1))
  | n+1 => pow (rpT v n)

/-- `w` is below every point of the step above the base. -/
def und (a p q w : At) : Bool := cmpA w a != .gt || (cmpA w p == .lt || cmpA w q == .lt)
def undO (a p q : At) : Option At → Bool
  | none => true
  | some w => und a p q w
/-- The step `k'` with the amount `c` disappears in the step `k` over the base `a`. -/
def lowB (a : At) : SK → SK → Tm → Bool
  | none, _, _ => false
  | some (_,p,q), none, c => undO a p q (tp c)
  | some (i,p,q), some (j,p',q'), c => kltB j p' q' i p q && ((und a p q p' && und a p q q') && undO a p q (tp c))
def absS (a : At) (k k' : SK) (c : Tm) : Option Tm :=
  if k = k' then some c else if lowB a k k' c = true then some .z else none
/-- The larger step. -/
def maxS : SK → SK → SK
  | none, k => k
  | k, none => k
  | some (i,p,q), some (j,p',q') => if kltB i p q j p' q' = true then some (j,p',q') else some (i,p,q)
/-- The exponent of a row over the base `a` with the amount `c` in the step `k`. -/
def finT (k : SK) (a : At) (c : Tm) : Option Tm := if cmpT c omT != .lt then some (.at (outA k a c) .z) else none
/-- `t`, unless it is zero. -/
def nzT (t : Option Tm) : Option Tm := t.bind fun c => if c = .z then none else some c

mutual
/-- **The exponent of a block**: the rank is `ω^e`. -/
def Bl.ex : Bl → Option Tm
  | .leaf U => (expQ U).map ofT
  | .mul A B => A.ex.bind fun a => B.ex.map fun b => add a b
  | .pow A B => (nzT A.ex).bind fun a => B.ex.map fun b => mulPow a b
  | .slf A => (nzT A.ex).map fun a => mulPow a a
  | .stub B => (atm B.ex).map fun a => .at (outA none a towT) .z
  | .row B w => (atm B.ex).bind fun a => w.top.bind fun k => if w.wf && w.fin k then
      (w.inc a k).bind (finT k a) else none
  | .big B X w => (atm B.ex).bind fun a => (atm X.ex).bind fun x => w.top.bind fun k =>
      if ((w.wf && w.fin k) && w.hit X.rows) && cmpA a x != .gt then (w.inc x k).bind (finT k x) else none
/-- The word is one closed row, and its rank is the same over every base up to the part or letter `X`. A letter whose own exponent is an epsilon
number does not count for its own closing. -/
def Ww.hit (X : Pat) : Ww → Bool
  | .cp a => a.has X
  | .ov a Y => a.has X || ((atm Y.ex).isNone && Y.has X)
  | .mk a _ _ => a.has X
  | _ => false
def St.key : St → Option SK
  | .eps => some none
  | .ins i p q => (atL p.ex).bind fun u => (atL q.ex).map fun v => some (i,u,v)
/-- The largest step of a word. -/
def Ww.top : Ww → Option SK
  | .st s => s.key
  | .cat a b => a.top.bind fun k => b.top.map fun k' => maxS k k'
  | .cp a => a.top
  | .ov a _ => a.top
  | .mk a _ _ => a.top
/-- All parts and letters have exponents, and rows go to cuts that may be used. -/
def Ww.wf : Ww → Bool
  | .st s => s.key.isSome
  | .cat a b => a.wf && b.wf
  | .cp a => a.wf
  | .ov a X => a.wf && letB X.ex
  | .mk a p _ => a.wf && (a.dS p).isSome
/-- The amount of a word in the step `k`, over the base `a`. -/
def Ww.inc : Ww → At → SK → Option Tm
  | .st s, a, k => s.key.bind fun k' => absS a k k' oneT
  | .cat u v, a, k => (u.inc a k).bind fun c => (v.inc a k).map fun d => add c d
  | .cp u, a, k => u.top.bind fun k' => (nzT (u.inc a k')).bind fun c => absS a k k' (mulPow c oneT)
  | .ov u X, a, k => u.top.bind fun k' => (nzT (u.inc a k')).bind fun c => X.ex.bind fun e => absS a k k' (mulPow c e)
  | .mk u p v, a, k => (u.dS p).bind fun m => u.top.bind fun k' => (nzT (u.inc a k')).bind fun c =>
      absS a k k' (mulPow c (rpT (m.2+v) m.1))
/-- The last piece of the word is in the step `k`. -/
def Ww.fin : Ww → SK → Bool
  | .st s, k => decide (s.key = some k)
  | .cat _ b, k => b.fin k
  | .cp a, k => decide (a.top = some k)
  | .ov a _, k => decide (a.top = some k)
  | .mk a _ _, k => decide (a.top = some k)
end

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
