import LogicUnity.CrossRepo.StepwiseRelativeCode

/-! Wilken's stepwise T^1 reach calculator (Def. 4.1),
with the independently computed lambda and zeta spans
and explicit guards on the partial relativization.
Every recursive reach call decreases the source height.
This executable object makes no assertion that a literal
pattern realizes the output or that BO has the core horizon as its rank. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open Ordinal

def Code.head : Code → Code
  | .zero => .zero
  | .cons j a _ => .theta j a

def Code.tail : Code → Code
  | .zero => .zero
  | .cons _ _ r => r

def Code.argument : Code → Code
  | .zero => .zero
  | .cons _ a _ => a

def Code.ones : Code → Bool
  | .zero => true
  | .cons 0 .zero r => r.ones
  | _ => false

def Code.dropLast : Code → Code
  | .zero => .zero
  | .cons _ _ .zero => .zero
  | .cons i a r@(.cons ..) => .cons i a r.dropLast

def Code.last : Code → Code
  | .zero => .zero
  | .cons i a .zero => .theta i a
  | .cons _ _ r@(.cons ..) => r.last

def Code.residual : Code → Code → Code
  | .cons i a r,q@(.cons j b t) => if i=j ∧ a=b then r.residual t else q
  | _,q => q

def Code.epsilon : Code → Bool
  | .zero => false
  | .cons i a _ => (decide (0 < i) && a == .zero) || a.high i != .zero

def Code.exponent : Code → Code
  | .zero => .zero
  | .cons i a _ =>
    if (Code.theta i a).epsilon then .theta i a
    else if a.cmp (.theta i .zero)=.gt ∧ a.head.epsilon=true ∧ a.tail.ones=true then
      a.plus Code.one
    else (if i=0 then .zero else Code.theta i .zero).plus a

def Code.omegaPow : Code → Code
  | .zero => Code.one
  | x@(.cons i _ r) =>
    if r=.zero ∧ x.epsilon=true then x else
    if x.head.epsilon=true ∧ x.head.cmp (.theta i .zero)=.gt ∧ r ≠ .zero ∧ r.ones=true then
      Code.theta i x.dropLast
    else Code.theta i ((if i=0 then .zero else Code.theta i .zero).residual x)

/-- The maximum of the visible equal-level supports, evaluated
by the same comparator as the additive core. -/
def Code.greatest (xs : List Code) : Option Code :=
  xs.foldl (fun z y => some (match z with
    | none => y
    | some x => if x.cmp y=.lt then y else x)) none

def Code.support (i : ℕ) (x : Code) : Option Code :=
  Code.greatest ((x.visible i).map Subtype.val)

def Code.fixedAt (d : Code) (e : Code) : Bool :=
  match e with
  | .cons _ a .zero =>
    (a.high 0).cmp d == .gt &&
      (match d.support 0 with | none => true | some s => e.cmp s == .gt)
  | _ => false

def Code.zeta (d e : Code) : Code :=
  if e=.zero then .zero else
  let h := if e.last=Code.one then
    (Code.theta 0 (d.plus e.dropLast)).cmp e == .gt
    else ! d.fixedAt e
  if h then e.last.exponent else .zero

def Code.span (x : Code) : Option Code :=
  match x with
  | .cons 0 u .zero =>
    if u=.zero then some .zero else do
      let d := u.high 0
      let z := d.zeta (u.low 0)
      if d=.zero then return z
      else
        let rel ← Code.reflectAt x true d
        let t ← x.returnRelative d u rel
        return t.plus z
  | _ => none

def Code.zeroSubterms : Code → List Code
  | .zero => []
  | .cons i a r =>
    (if i=0 then [Code.theta i a] else []) ++ a.zeroSubterms ++ r.zeroSubterms

def Code.height : Code → ℕ
  | .zero => 0
  | .cons i a r =>
    max (if i=0 then 0 else max i a.height) r.height

def Code.reachHeight (x : Code) : ℕ := (x.argument.high 0).height

/-- A localization advance picks the largest *argument*,
not the largest collapsed value, among eligible subterms. -/
def Code.localStep (terms : List Code) (cur : Code) : Option Code :=
  terms.foldl (fun best x=>
    if cur.cmp x=.lt then
      some (match best with
      | none => x
      | some y => if y.argument.cmp x.argument=.lt then x else y)
    else best) none

def Code.critical (ts : List Code) (d : Code) : ℕ → Code → Option Code
  | 0,_ => none
  | m+1,cur => do
    let x ← Code.localStep ts cur
    if x=d then return d
    else
      let s ← x.span
      if s.cmp d ≠ .lt then return x else Code.critical ts d m x

def Code.reachCase (x : Code) : Option (Code × Code) := do
  let span ← x.span
  let d := span.head
  if d.cmp x ≠ .gt then return (.zero,x.plus span)
  else
    let ts := d.zeroSubterms
    let c ← Code.critical ts d ts.length x
    return (c,if c=d then span.tail else span)

/-- Nonrecursive data can fail a domain check; a recursion cannot
pass the height guard unless the well-founded call is licensed. -/
def Code.principalReach (x : Code) : Option Code := do
  let (c,tail) ← x.reachCase
  if c=.zero then return tail
  else if _h : c.reachHeight < x.reachHeight then
    return (←c.principalReach).plus tail
  else none
termination_by x.reachHeight

def Code.core (x : Code) : Bool := x.valid && x.belowBand 1

def Code.reach (x : Code) : Option Code :=
  if ! x.core then none else
  match x with
  | .cons 0 u .zero =>
    if u=.zero then some x else do
      let y ← x.principalReach
      if y.core then return y else none
  | _ => some x

def Code.rowOne (x y : Code) : Option Bool :=
  if ! y.core then none else do
    let cap ← x.reach
    return x.cmp y != .gt && y.cmp cap != .gt

#print axioms Code.critical
#print axioms Code.principalReach
#print axioms Code.rowOne
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
