import LogicUnity.CrossRepo.StepwiseCollapsingArithmetic

/-! Intermediate terms of the relative presentation T^a.
A parameter carries its absolute code and must not be read as
a visible theta subterm. The return to T^1 is partial: the
caller must stay below the translation threshold. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax

inductive Relative where
  | zero
  | parameter (absolute : Code) (rest : Relative)
  | cons (level : ℕ) (argument rest : Relative)
  deriving DecidableEq, Repr

def Relative.bulk : Relative → ℕ
  | .zero => 1
  | .parameter _ r => 1+r.bulk
  | .cons _ a r => a.bulk+r.bulk+1

theorem Relative.bulk_pos (r : Relative) : 0 < r.bulk := by
  cases r <;> simp [Relative.bulk]

abbrev Relative.Seen (r : Relative) := {q : Relative // q.bulk ≤ r.bulk}

def Relative.visible (i : ℕ) : (x : Relative) → List (Relative.Seen x)
  | .zero => []
  | .parameter _ r => (r.visible i).map fun t=>⟨t.1,by have := t.2;change _≤1+r.bulk;omega⟩
  | .cons j a b =>
    let head : List (Relative.Seen (.cons j a b)) :=
      if j=i then [⟨.cons j a .zero,by have := b.bulk_pos; simp [Relative.bulk];omega⟩]
      else if i<j then
        (a.visible i).map fun t=>⟨t.1,by have := t.2;change _≤a.bulk+b.bulk+1;omega⟩
      else []
    head++(b.visible i).map fun t=>⟨t.1,by have := t.2;change _≤a.bulk+b.bulk+1;omega⟩

def Relative.cmp (x y : Relative) : Ordering :=
  match x,y with
  | .zero,.zero => .eq
  | .zero,_ => .lt
  | _,.zero => .gt
  | .parameter a r,.parameter b s =>
    if a.cmp b=.eq then r.cmp s else a.cmp b
  | .parameter ..,.cons .. => .lt
  | .cons ..,.parameter .. => .gt
  | .cons i a r,.cons j b s =>
    match compare i j with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      let order := a.cmp b
      if order=.eq then r.cmp s
      else if
        (order=.lt ∧ (a.visible i).all (fun t=>t.1.cmp (.cons j b .zero)==.lt)=true) ∨
          (b.visible j).any (fun t=>(Relative.cons i a .zero).cmp t.1 != .gt)=true
        then .lt else .gt
termination_by x.bulk+y.bulk
decreasing_by
  all_goals simp only [Relative.bulk]
  all_goals
    try have pr := Relative.bulk_pos r
    try have ps := Relative.bulk_pos s
    first | (have := t.2;omega) | omega

def Relative.theta (i : ℕ) (a : Relative) : Relative := .cons i a .zero

def Relative.high (i : ℕ) : Relative → Relative
  | .cons j a r => if i<j then .cons j a (r.high i) else .zero
  | _ => .zero

def Relative.low (i : ℕ) : Relative → Relative
  | .cons j a r => if i<j then r.low i else .cons j a r
  | q => q

/-! Convert a term below the relevant absolute threshold into
the relative language. For iota, subtract one from each
unquoted collapsing index; for the restricted embedding,
leave those indices alone. -/
def Code.reflectAt (a : Code) (iota : Bool) : Code → Option Relative
  | .zero => some .zero
  | .cons j b r => do
    let tail ← Code.reflectAt a iota r
    if (Code.theta j b).cmp a=.lt then
      return .parameter (.theta j b) tail
    else if j=0 then none else
      return .cons (j-(if iota then 1 else 0)) (←Code.reflectAt a iota b) tail

def Code.one : Code := .theta 0 .zero

def Code.high (i : ℕ) : Code → Code
  | .cons j a r => if i<j then .cons j a (r.high i) else .zero
  | .zero => .zero

def Code.low (i : ℕ) : Code → Code
  | .cons j a r => if i<j then r.low i else .cons j a r
  | .zero => .zero

theorem Relative.bulk_low_le (x : Relative) (i : ℕ) : (x.low i).bulk ≤ x.bulk := by
  induction x with
  | zero => rfl
  | parameter => rfl
  | cons j a r _ ih =>
    rw [Relative.low]
    split
    · exact ih.trans (by simp [Relative.bulk];omega)
    · rfl

theorem Relative.bulk_high_le (x : Relative) (i : ℕ) : (x.high i).bulk ≤ x.bulk := by
  induction x with
  | zero => rfl
  | parameter _ r => simp [Relative.high,Relative.bulk]
  | cons j a r _ ih =>
    rw [Relative.high]
    split <;> simp [Relative.bulk] <;> omega

def Relative.dropParameterOne : Relative → Relative
  | .parameter a r => if a=Code.one then r else .parameter a r
  | q => q

theorem Relative.bulk_dropParameterOne_le (x : Relative) : x.dropParameterOne.bulk ≤ x.bulk := by
  cases x with
  | zero => rfl
  | cons => rfl
  | parameter a r => simp only [Relative.dropParameterOne];split <;> simp [Relative.bulk]

/-- Definition 6.2, in the domain used by the absolute reach
recursion. A failed checked collapse or out-of-scope
relative term cannot silently return a cap. -/
def Relative.returnTo (a eta : Code) (bound : Relative) (x : Relative) : Option Code :=
  match x with
  | .zero => some .zero
  | .parameter v r => do
    return v.plus (←Relative.returnTo a eta bound r)
  | .cons (j+1) b r => do
    let p := Code.theta (j+1) (←Relative.returnTo a eta bound b)
    if p.valid then return p.plus (←Relative.returnTo a eta bound r) else none
  | .cons 0 b r =>
    let piece := if b=.zero then some a else
      match (Relative.theta 0 b).cmp bound with
      | .gt => none
      | .eq => some (Code.theta 0 (eta.plus Code.one))
      | .lt =>
        let gamma := b.high 0
        let rho := b.low 0
        if gamma=.zero then
          (Relative.returnTo a eta bound rho.dropParameterOne).map fun tail=>
            Code.theta 0 (a.plus tail)
        else
          (Relative.returnTo a eta bound gamma).bind fun head=>
            (Relative.returnTo a eta bound rho).map fun rest=>
              let stem := if (gamma.visible 0).isEmpty then head.plus a else head
              Code.theta 0 (stem.plus rest)
    piece.bind fun p=>
      if p.valid then (Relative.returnTo a eta bound r).map (p.plus ·) else none
termination_by x.bulk
decreasing_by
  all_goals simp only [Relative.bulk]
  all_goals
    first
    | (have := Relative.bulk_high_le b 0; omega)
    | (have := Relative.bulk_low_le b 0; omega)
    | (have := (Relative.bulk_dropParameterOne_le (b.low 0)).trans (Relative.bulk_low_le b 0); omega)
    | omega

def Code.returnRelative (a : Code) (d eta : Code) (x : Relative) : Option Code := do
  let bound ← Code.reflectAt a false d
  Relative.returnTo a eta (Relative.theta 0 bound) x

#print axioms Relative.cmp
#print axioms Code.reflectAt
#print axioms Relative.returnTo
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
