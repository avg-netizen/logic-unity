import UniqStay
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
def nN : ONote → ℕ
  | .zero => 0
  | .oadd g m r => m*(1+nN g)+nN r
def stL (i a b : ℕ) : ℕ := 6*i+a+b+6
def eC (o : Option Expr) (e : NONote) : ℕ := if o.isNone ∧ e = omegaNote then 3 else 2+nN e.1
mutual
partial def cE : Expr → ℕ
  | .seed => 5
  | .move i u v s => if s.isEmpty then (blkW (.move i u v s)).length else
     let K := stL i (cE u) (cE v)
     match s with
     | (some w,e)::t => if e = 0 ∧ ¬ t.isEmpty ∧ eqS (idxDS i u v (pureD w)) [(some w,0)] then cE w + cS K t else 3 + cS K s
     | _ => 3 + cS K s
partial def cS (K : ℕ) : Cnf → ℕ
  | [] => 0
  | (none,e)::t => K + nN e.1 + cS K t
  | (some w,e)::t => K + cE w + nN e.1 + cS K t
end
partial def cEp : Cnf → ℕ
  | [] => 0
  | (none,e)::t => eC none e + cEp t
  | (some w,e)::t => 2 + cE w + nN e.1 + cEp t
def cD : Desc → ℕ
  | .low f => 3 + cEp (noteC f.1)
  | .idx ((some w,e)::t) => if e = 0 then cE w + cEp t else 3 + cEp ((some w,e)::t)
  | .idx c => 3 + cEp c
#eval [(0,[0],[0]),(1,[0,1],[0]),(2,[0],[0,0,0]),(0,[1,2,3],[1])].map fun (i,a,b) => ((stp i (a.map fun _ => nodeRow 3 4) (b.map fun _ => nodeRow 3 4) 9).length, stL i a.length b.length)
#eval [[nodeRow 3 4],[nodeRow 3 4,nodeRow 4 5]].map fun P => (stp 1 P P 9).length
def L0 : Tr := .leaf (Product.advance atomRows) 0
def S0 : Tr := .src .seed
def M1 : Tr := .leaf (blkW (.move 0 .seed .seed [])) 0
def M0 : Tr := .row .opn L0 (.ins 0 S0 S0) (.sm (.ins 0 S0 S0) (cutW 1) 0)
#eval M1.desc.isSome
#eval M0.desc.isSome
def ss (i : ℕ) (p q : Tr) : Sp := .ins i p q
def cuts : List (Pat × ℕ) := [(cutW 1,0),(cutW (2:ONote),0),(cutW omegaNote.1,0)]
def wd1 (s : Sp) (Xs : List Tr) : List Wd := [.one s] ++ Xs.map (.put s) ++ cuts.map fun c => .sm s c.1 c.2
def wd2 (s : Sp) (a : List Wd) : List Wd :=
  a ++ a.flatMap (fun x => a.map fun y => .cat x y) ++ a.map (.cap s) ++ a.map (.inn s) ++ (a.take 3).flatMap (fun x => (a.take 3).map fun y => .ptr s x y) ++
  (a.take 3).flatMap (fun x => (a.take 3).flatMap fun y => (a.take 2).map fun z => .nst s x y z) ++ cuts.flatMap (fun c => a.map fun x => .ovr s x c.1 c.2)
  ++ (a.take 3).flatMap (fun x => (a.take 3).flatMap fun y => [Wd.hi s (.cat x (.cat y x)) 0, .hi s (.cat x (.cat y (.cat x x))) 1])
  ++ (a.take 3).flatMap (fun x => (a.take 3).flatMap fun y => [Wd.mk s (.cap s (.cat x y)) [.c,.r] 0,.mk s (.cap s (.cat x (.cap s (.cat y x)))) [.c,.r,.c,.r] 1,.mk s (.cap s (.cat x (.cap s (.cat y x)))) [.c,.r,.c,.r] 0])
def rowsOf (Us : List Tr) (s : Sp) (ws : List Wd) : List Tr :=
  Us.flatMap fun U => [Op.opn,.cls,.inn].flatMap fun o => ws.map fun w => .row o U s w
def test (nm : String) (l : List Tr) : IO (List Tr) := do
  let mut n := 0; let mut eq := 0; let mut keep := []
  for t in l do
    match t.desc with
    | none => pure ()
    | some D =>
      n := n+1
      let c := cD D
      if c = t.rows.length then
        eq := eq+1
        if keep.length < 40 ∧ (eq % 7 = 1) then keep := t::keep
      if t.rows.length < c then IO.println s!"BAD {nm} {c} > {t.rows.length}"
  IO.println s!"{nm}: {l.length} trees, {n} described, {eq} equal"
  return keep
def small (s : Sp) (Xs : List Tr) : List Wd :=
  let a := [Wd.one s,.sm s (cutW 1) 0] ++ Xs.map (Wd.put s)
  a ++ a.map (Wd.cap s) ++ a.map (Wd.inn s)
#eval show IO Unit from do
  let s0 := ss 0 S0 S0
  let k1 ← test "eps" (rowsOf [L0,S0] .eps (wd2 .eps (wd1 .eps [S0])) ++ [L0,S0].map Tr.stub)
  let k2 ← test "s0" (rowsOf [L0,S0] s0 (small s0 [S0]))
  let ks := k1.take 5 ++ k2.take 6 ++ [Tr.stub S0,Tr.stub (.stub L0)]
  let ps := [S0,M0,M1] ++ (k2.take 3).filter fun (t : Tr) => (t.desc.bind asExpr).isSome
  IO.println s!"{ks.length} {ps.length}"
  for s in [Sp.eps, s0, ss 0 M0 S0, ss 0 S0 M0, ss 1 S0 S0,ss 0 M1 S0] do
    let ws := small s (ps.take 4)
    let k ← test "L2" (rowsOf (ks ++ ps) s ws)
    let mix := (small s [S0,M0]).take 4
    let lo := (small s0 [S0]).take 3
    let _ ← test "mix" (rowsOf (ps.take 3 ++ ks.take 2 ++ k.take 2) s (mix.flatMap fun x => lo.flatMap fun y => [Wd.cat y x,.cap s (.cat y x),.cat x (.cap s (.cat y x))]))
    let _ ← test "big" ((ps.take 4).flatMap fun X => [L0,S0].flatMap fun U => [Op.opn,.cls,.inn].flatMap fun o => (ws ++ mix.flatMap fun x => lo.map fun y => Wd.cap s (.cat y x)).map fun w => Tr.big o U X s w)
