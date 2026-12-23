import LogicUnity.CrossRepo.RoadCrossRootOpsClosed

/-!
# CROSS-ROOT: typed terms for ranks

For the option `--write` of the tape tool, and for its canonical tapes, sums, products and powers.

* `okD D`: a program that decides whether a description is well formed (`okD_iff`), so whether it can stand as a letter in a term.
* `NT`: a normal term over the well-formed descriptions, with its proof. `NT.add`, `NT.mul`, `NT.pow`: `Te.add`, `Te.mulT`, `Te.opowT`.
* `ntOf`: the normal term of a term `Ot`, with the same value (`ntOf_val`); it answers on every normal term (`ntOf_some`).
* `Tx`: what can be typed: numbers, `ω`, epsilon numbers, sum, product, power. `Tx.nt`: its normal term (`Tx.nt_val`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)

namespace Tool

/-! ## Well-formed descriptions, decided -/

def chainB : Cnf → Bool
  | (o₁,e₁)::(o₂,e₂)::t => cmpOptExp o₁ e₁ o₂ e₂ != .lt && chainB ((o₂,e₂)::t)
  | _ => true

mutual
def okE : Expr → Bool
  | .seed => true
  | .move i a b s => ((okE a && okE b) && (okS s && chainB s)) &&
      (cmpExpr (.move i a b s) b != .eq && cmpExpr (.move i a b s) (leading s) != .eq)
def okS : Cnf → Bool
  | [] => true
  | (none,_)::t => okS t
  | (some u,_)::t => okE u && okS t
end

mutual
def fineB : ℕ → Expr → Bool
  | _, .seed => true
  | i, .move j a b s => (decide (i ≤ j) && fineB j a) && (fineB j b && fineS j s)
def fineS : ℕ → Cnf → Bool
  | _, [] => true
  | i, (none,f)::t => decide (0 < f) && fineS i t
  | i, (some u,_)::t => fineB i u && fineS i t
end

theorem optWF_head {o : Option Expr} {e : NONote} {t : Cnf} (h : cnfAllWF εF ((o,e)::t)) : optWF εF o ∧ cnfAllWF εF t := by
  cases o with
  | none => exact ⟨trivial,h⟩
  | some u => exact h

theorem chainB_iff : ∀ {c : Cnf}, cnfAllWF εF c → (chainB c = true ↔ cnfChain εF c)
  | [], _ => iff_of_true rfl trivial
  | [_], _ => iff_of_true rfl trivial
  | (o₁,e₁)::(o₂,e₂)::t, h => by
    obtain ⟨a,h⟩ := optWF_head h
    have b := (optWF_head h).1
    have m := cmpOptExp_spec epsilon_jump (e₁:=e₁) (e₂:=e₂) a b
    rw [chainB,Bool.and_eq_true,chainB_iff h,cnfChain]
    refine and_congr_left fun _ => ?_
    rw [bne_iff_ne,Ne,m.eq_lt,not_lt]

theorem ne_iff {u v : Expr} (hu : u.WF εF) (hv : v.WF εF) : (cmpExpr u v != .eq) = true ↔ u.val εF ≠ v.val εF := by
  rw [bne_iff_ne,Ne,cmp_iff epsilon_jump hu hv]

theorem proper_iff {i : ℕ} {a b : Expr} {s : Cnf} (m : (Expr.move i a b s).WF εF) : Proper εF i a b s ↔
    (cmpExpr (.move i a b s) b != .eq && cmpExpr (.move i a b s) (leading s) != .eq) = true := by
  have y : cnfSorted εF s := m.2.2
  rw [Bool.and_eq_true,ne_iff m m.2.1,ne_iff m (leading_wf y)]
  constructor
  · intro p
    refine ⟨p.coeff.ne',fun e => ?_⟩
    have l := p.last
    cases s with
    | nil => exact absurd e ((seed_lt epsilon_jump i a b []).ne')
    | cons hd t =>
      obtain ⟨o,f⟩ := hd
      cases o with
      | none => exact absurd e ((seed_lt epsilon_jump i a b _).ne')
      | some u =>
        refine absurd l (not_lt.mpr ?_)
        change headVal εF i a b _ = u.val εF at e
        rw [e,cnfVal_cons]
        exact (le_self_add.trans (right_le_opow _ one_lt_omega0)).trans le_self_add
  · rintro ⟨v,w⟩
    exact proper_of_ne epsilon_jump m v w

mutual
theorem okE_iff : ∀ w : Expr, okE w = true ↔ w.WF εF ∧ Clean εF w
  | .seed => iff_of_true rfl ⟨trivial,trivial⟩
  | .move i a b s => by
    rw [okE,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true (okS s),okE_iff a,okE_iff b,okS_iff s]
    constructor
    · rintro ⟨⟨⟨⟨wa,ca⟩,wb,cb⟩,⟨ws,cs⟩,ch⟩,p⟩
      have ch := (chainB_iff ws).mp ch
      have m : (Expr.move i a b s).WF εF := ⟨wa,wb,ws,ch⟩
      exact ⟨m,(proper_iff m).mpr p,ca,cb,cs,ws,ch⟩
    · rintro ⟨m,p,ca,cb,cs,ws,ch⟩
      exact ⟨⟨⟨⟨m.1,ca⟩,m.2.1,cb⟩,⟨ws,cs⟩,(chainB_iff ws).mpr ch⟩,(proper_iff m).mp p⟩
theorem okS_iff : ∀ c : Cnf, okS c = true ↔ cnfAllWF εF c ∧ CleanSum εF c
  | [] => iff_of_true rfl ⟨trivial,trivial⟩
  | (none,_)::t => by rw [okS,okS_iff t]; rfl
  | (some u,_)::t => by
    rw [okS,Bool.and_eq_true,okE_iff u,okS_iff t]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
end

mutual
theorem fineB_iff : ∀ (w : Expr) (i : ℕ), fineB i w = true ↔ Fine i w
  | .seed, _ => iff_of_true rfl trivial
  | .move j a b s, i => by
    simp only [fineB,Fine,Bool.and_eq_true,decide_eq_true_eq,fineB_iff a,fineB_iff b,fineS_iff s,and_assoc]
theorem fineS_iff : ∀ (c : Cnf) (i : ℕ), fineS i c = true ↔ FineSum i c
  | [], _ => iff_of_true rfl trivial
  | (none,f)::t, i => by
    rw [fineS,FineSum,Bool.and_eq_true,decide_eq_true_eq,fineS_iff t]
    refine and_congr_left fun _ => ?_
    change (0:NONote).repr < f.repr ↔ _
    rw [show (0:NONote).repr = 0 from rfl]
  | (some u,_)::t, i => by simp only [fineS,FineSum,Bool.and_eq_true,fineB_iff u,fineS_iff t]
end

theorem fineSum_parts : ∀ {c : Cnf}, FineSum 0 c → Digs (Fine 0) c ∧ Pos c
  | [], _ => ⟨fun _ _ h => (by cases h),fun _ h => (by cases h)⟩
  | (none,f)::t, h => by
    obtain ⟨a,b⟩ := fineSum_parts h.2
    refine ⟨fun o e m w q => ?_,fun e m => ?_⟩
    · rcases List.mem_cons.mp m with m|m
      · cases m; cases q
      · exact a o e m w q
    · rcases List.mem_cons.mp m with m|m
      · cases m; exact h.1
      · exact b e m
  | (some u,f)::t, h => by
    obtain ⟨a,b⟩ := fineSum_parts h.2
    refine ⟨fun o e m w q => ?_,fun e m => ?_⟩
    · rcases List.mem_cons.mp m with m|m
      · cases m; cases q; exact h.1
      · exact a o e m w q
    · rcases List.mem_cons.mp m with m|m
      · cases m
      · exact b e m

def leadB : Cnf → Bool
  | (some _,_)::_ => true
  | _ => false

/-- Is the description well formed? -/
def okD : Desc → Bool
  | .low _ => true
  | .idx c => ((okS c && chainB c) && fineS 0 c) && leadB c

/-- **`okD` decides `Desc.Ok`.** -/
theorem okD_iff (D : Desc) : okD D = true ↔ D.Ok := by
  cases D with
  | low f => exact iff_of_true rfl trivial
  | idx c =>
    have l : leadB c = true ↔ Lead c := by
      constructor
      · intro h
        unfold leadB at h
        split at h
        next w f t => exact ⟨w,f,t,rfl⟩
        next => cases h
      · rintro ⟨w,f,t,rfl⟩; rfl
    rw [okD,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,l,okS_iff,fineS_iff]
    constructor
    · rintro ⟨⟨⟨⟨a,b⟩,ch⟩,f⟩,l⟩
      exact ⟨⟨⟨a,(chainB_iff a).mp ch⟩,b,(fineSum_parts f).1⟩,(fineSum_parts f).2,l⟩
    · rintro ⟨g,p,l⟩
      exact ⟨⟨⟨⟨g.sorted.1,g.clean⟩,(chainB_iff g.sorted.1).mpr g.sorted.2⟩,g.fineSum p⟩,l⟩

/-! ## Normal terms with their proof -/

/-- A normal term over the well-formed descriptions. -/
structure NT where
  t : Te Ix
  nf : Nz t

/-- Its value. -/
noncomputable def NT.val (s : NT) : O := vl s.t

def NT.add (s u : NT) : NT := ⟨Te.add s.t u.t,(Te.add_spec s.nf u.nf).1⟩
def NT.mul (s u : NT) : NT := ⟨Te.mulT s.t u.t,(Te.mulT_spec s.nf u.nf).1⟩
def NT.pow (s u : NT) : NT := ⟨Te.opowT s.t u.t,(Te.opowT_spec s.nf u.nf).1⟩
def NT.atom (D : Ix) : NT := ⟨.ep D .z,atom_nz D⟩
def NT.num (n : ℕ) : NT := ⟨numT n,(numT_spec n).1⟩
/-- `ω^s`. -/
def NT.exp (s : NT) : NT := ⟨Te.pow s.t,(Te.pow_spec s.nf).1⟩

theorem NT.add_val (s u : NT) : (s.add u).val = s.val + u.val := (Te.add_spec s.nf u.nf).2
theorem NT.mul_val (s u : NT) : (s.mul u).val = s.val * u.val := (Te.mulT_spec s.nf u.nf).2
theorem NT.pow_val (s u : NT) : (s.pow u).val = s.val ^ u.val := (Te.opowT_spec s.nf u.nf).2
theorem NT.atom_val (D : Ix) : (NT.atom D).val = D.d.rank := vl_atom D
theorem NT.num_val (n : ℕ) : (NT.num n).val = n := (numT_spec n).2
theorem NT.exp_val (s : NT) : s.exp.val = (ω:O)^s.val := (Te.pow_spec s.nf).2

/-- The normal term of a term. -/
def ntOf : Ot → Option NT
  | .z => some (.num 0)
  | .ep D r => if h : okD D = true then (ntOf r).map fun s => (NT.atom ⟨D,(okD_iff D).mp h⟩).add s else none
  | .pw e r => (ntOf e).bind fun a => (ntOf r).map fun s => a.exp.add s

/-- **It has the same value.** -/
theorem ntOf_val : ∀ {t : Ot} {s : NT}, ntOf t = some s → s.val = t.val
  | .z, s, h => by cases h; rw [NT.num_val]; exact Nat.cast_zero
  | .ep D r, s, h => by
    unfold ntOf at h
    split at h
    swap
    · cases h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [NT.add_val,NT.atom_val,ntOf_val hu]; rfl
  | .pw e r, s, h => by
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [NT.add_val,NT.exp_val,ntOf_val ha,ntOf_val hu]; rfl

/-- **It answers on every normal term.** -/
theorem ntOf_some : ∀ {t : Ot}, t.Nf → ∃ s, ntOf t = some s
  | .z, _ => ⟨_,rfl⟩
  | .ep D r, h => by
    obtain ⟨u,hu⟩ := ntOf_some h.2.1
    exact ⟨_,by rw [ntOf,dif_pos ((okD_iff D).mpr h.1),hu]; rfl⟩
  | .pw e r, h => by
    obtain ⟨a,ha⟩ := ntOf_some h.1
    obtain ⟨u,hu⟩ := ntOf_some h.2.1
    exact ⟨_,by rw [ntOf,ha,hu]; rfl⟩

/-! ## The tape of a normal term -/

/-- The tape. -/
def NT.tape (s : NT) : Pat := tapeZ s.t
/-- Does it lie in `OrdZ`? -/
def NT.inZ (s : NT) : Bool := inzB s.t
/-- Does it lie in `OrdP`? -/
def NT.inP (s : NT) : Bool := allB s.t

/-- What is said of a written tape: valid, its rank is `x`, which is the value of the term, and `b`, `c` say whether it lies in `OrdZ`, `OrdP`;
this is so exactly if some tape of the class has the rank `x`. -/
def Made (r : NT) (Q : Pat) (b c : Bool) (x : O) : Prop :=
  Valid Q ∧ HasRankRaw Q x ∧ r.val = x ∧ ((b = true ↔ OrdZ Q) ∧ (b = true ↔ RankIn x)) ∧ ((c = true ↔ OrdP Q) ∧ (c = true ↔ RankP x))

/-- **The tape of a term.** -/
theorem NT.made (s : NT) : Made s s.tape s.inZ s.inP s.val := by
  obtain ⟨v,r⟩ := tapeZ_rank s.t
  obtain ⟨a,b⟩ := tape_rankIn s.nf r
  exact ⟨v,r,rfl,⟨b.symm,b.symm.trans a⟩,(allB_iff _).trans (tapeZ_iffP s.nf).symm,(allB_iff _).trans (all_iff s.nf)⟩

/-- **It is the canonical tape of every tape of `OrdZ` or `OrdP` with this rank.** -/
theorem NT.tape_canon (s : NT) {P : Pat} (r : HasRankRaw P s.val) :
    (∀ p : OrdZ P, canonZ P p = s.tape) ∧ ∀ p : OrdP P, canonP P p = s.tape := by
  refine ⟨fun p => ?_,fun p => ?_⟩
  · rw [canonZ,termZ_unique p s.nf r]; rfl
  · rw [canonP,(termP_spec p).unique ⟨p.valid,s.nf,r⟩]; rfl

/-- The comparison of two terms. -/
def NT.cmp (s u : NT) : Ordering := Te.cmp s.t u.t
theorem NT.cmp_spec (s u : NT) : (s.cmp u).Compares s.val u.val := Te.cmp_spec s.nf u.nf

/-- On the recursive class this is the tape written by `tapeW`, so the value of `canonF`. -/
theorem tapeZ_atom (D : Ix) : tapeZ (.ep D .z) = stem ++ tapeW D.d := by
  rw [tapeZ,partsZ,partsZ,stack_opsNil]; rfl

/-! ## What can be typed -/

inductive Tx
  | num (n : ℕ)
  | om
  | eps (D : Ix)
  | add (a b : Tx)
  | mul (a b : Tx)
  | pow (a b : Tx)

noncomputable def Tx.val : Tx → O
  | .num n => n
  | .om => ω
  | .eps D => D.d.rank
  | .add a b => a.val + b.val
  | .mul a b => a.val * b.val
  | .pow a b => a.val ^ b.val

def Tx.nt : Tx → NT
  | .num n => .num n
  | .om => (NT.num 1).exp
  | .eps D => .atom D
  | .add a b => a.nt.add b.nt
  | .mul a b => a.nt.mul b.nt
  | .pow a b => a.nt.pow b.nt

/-- **The normal term has the value of what was typed.** -/
theorem Tx.nt_val : ∀ e : Tx, e.nt.val = e.val
  | .num n => NT.num_val n
  | .om => by rw [nt,NT.exp_val,NT.num_val,Nat.cast_one,opow_one]; rfl
  | .eps D => NT.atom_val D
  | .add a b => by rw [nt,NT.add_val,nt_val a,nt_val b]; rfl
  | .mul a b => by rw [nt,NT.mul_val,nt_val a,nt_val b]; rfl
  | .pow a b => by rw [nt,NT.pow_val,nt_val a,nt_val b]; rfl

/-! ## Descriptions from normal terms, for the reader of typed text -/

/-- The notation of a term below `ε₀`. -/
def noteT : Te Ix → Option ONote
  | .z => some 0
  | .pw e r => (noteT e).bind fun a => (noteT r).map fun b => .oadd a 1 0 + b
  | .ep _ _ => none

def nfNote (o : ONote) : Option NONote := if h : o.NF then some ⟨o,h⟩ else none

/-- A digit: a number below `ε₀`, or an expression and a number below `ε₀`. -/
def digT (e : Te Ix) : Option (Option Expr × NONote) :=
  match (noteT e).bind nfNote with
  | some f => some (none,f)
  | none => match e with
    | .ep D r => (asExpr D.d).bind fun u => ((noteT r).bind nfNote).map fun f => (some u,f)
    | _ => none

def cnfT : Te Ix → Option Cnf
  | .z => some []
  | .pw e r => (digT e).bind fun d => (cnfT r).map (d :: ·)
  | .ep D r => (digT (.ep D .z)).bind fun d => (cnfT r).map (d :: ·)

/-- A well-formed description, or nothing. -/
def mkIx (D : Desc) : Option Ix := if h : okD D = true then some ⟨D,(okD_iff D).mp h⟩ else none

/-- The epsilon number with the index `t`, if it can be written as a description. -/
def epsIx (t : Te Ix) : Option Ix := match (noteT t).bind nfNote with
  | some f => mkIx (.low f)
  | none => (cnfT t).bind fun c => mkIx (.idx c)

/-- The expression that a term stands for. -/
def exprT : Te Ix → Option Expr
  | .ep D .z => asExpr D.d
  | _ => none

def moveIx (n : ℕ) (p q c : Te Ix) : Option Ix :=
  (exprT p).bind fun u => (exprT q).bind fun v => (cnfT c).bind fun s => mkIx (pureD (.move n u v s))

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
