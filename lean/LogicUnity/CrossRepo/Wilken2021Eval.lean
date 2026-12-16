import LogicUnity.CrossRepo.Wilken2021EvalHat
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
open scoped Classical

/-- Lexicographic descent even with unbounded entries, provided lengths are bounded. -/
def WidthLex (h : ℕ) (x y : List ℕ) := x.length ≤ h ∧ List.Lex (· < ·) x y

theorem widthLex_wf (h : ℕ) : WellFounded (WidthLex h) := by
  have small : ∀ l : List ℕ, l.length ≤ h → Acc (WidthLex h) l := by
    induction h with
    | zero =>
      intro l hl
      have : l = [] := by simpa using hl
      subst l
      exact .intro _ fun _ e => by cases e.2
    | succ h ih =>
      have nil : Acc (WidthLex (h+1)) [] := .intro _ fun _ e => by cases e.2
      intro l hl
      cases l with
      | nil => exact nil
      | cons n l =>
        clear hl
        induction n using Nat.strong_induction_on generalizing l with
        | h n hn =>
          induction l using (show WellFounded (WidthLex h) from
            ⟨fun x => .intro x fun y e => ih y e.1⟩).induction with
          | h l hl =>
            refine .intro _ ?_
            rintro y ⟨hy,e⟩
            cases e with
            | nil => exact nil
            | rel lt => exact hn _ lt _
            | cons e => exact hl _ ⟨Nat.le_of_succ_le_succ hy,e⟩
  exact ⟨fun x => .intro x fun y e => small y e.1⟩

abbrev EvalSeq := List TSOrd

def evalLast (s : EvalSeq) := s.getLast?.getD 1

def evalPrev (p : EvalSeq) (b : TSOrd) := p.getLast?.getD (evalBase (p.headD b))

def evalSecond (b : TSOrd) := (mnfFactors b).tail.headD 1

def EvalC2 (p : EvalSeq) (b : TSOrd) := p ≠ [] ∧ mnfHead b ≤ evalPrev p b

def EvalC3 (p : EvalSeq) (b : TSOrd) := evalPrev p b < mnfHead b ∧ IsEps (mnfHead b) ∧
  1 < (mnfFactors b).length ∧ evalSecond b ≤ muBase (evalBase (mnfHead b)) (mnfHead b)

def evalFinalBlock (p : EvalSeq) (b : TSOrd) : EvalSeq :=
  if b ≤ evalPrev p b then [b]
  else if EvalC3 p b then tsBase (evalPrev p b) (mnfHead b) ++ [evalSecond b]
  else tsBase (evalPrev p b) (mnfHead b)

/-- Store the original prefix alongside each local block so case 4 can recover it. -/
def evalBlocks (p : EvalSeq) (b : TSOrd) : List (EvalSeq × EvalSeq) :=
  let r := p.dropWhile fun a => decide (a = evalRoot a)
  let m := p.length - r.length
  (List.range r.length).map (fun i =>
    let q := p.take (m+i)
    let a := r[i]?.getD 1
    (q, tsBase (evalPrev q a) a)) ++ [(p, evalFinalBlock p b)]

def lSeq (s : EvalSeq) := (evalBlocks s.dropLast (evalLast s)).map fun z => z.2.length

def evalPivot (p : EvalSeq) (b : TSOrd) :=
  ((evalBlocks p b).filter fun z => decide (1 < z.2.length)).getLast?

def evalFourth (p : EvalSeq) (b : TSOrd) : Option EvalSeq :=
  (evalPivot p b).map fun z => hOp (mnfHead b) z.1 (evalLast z.2.dropLast)

def evalPlan (p : EvalSeq) (b : TSOrd) : Option EvalSeq × TSOrd :=
  if EvalC2 p b then (some p, b)
  else if EvalC3 p b then (some (hOp (evalSecond b) p (mnfHead b)), mnfTail b)
  else (evalFourth p b,b)

def evalStep (s : EvalSeq) := evalPlan s.dropLast (evalLast s)

def EvalCall (r s : EvalSeq) := (evalStep s).1 = some r

/-- The bounded lSeq argument, localized to the set of recursive calls. -/
theorem eval_accessible {D : Set EvalSeq} {h : ℕ}
    (step : ∀ s ∈ D, ∀ r, EvalCall r s → r ∈ D ∧ WidthLex h (lSeq r) (lSeq s))
    {s : EvalSeq} (hs : s ∈ D) : Acc EvalCall s := by
  induction s using (InvImage.wf lSeq (widthLex_wf h)).induction with
  | h s ih =>
    refine .intro s fun r e => ?_
    exact ih r (step s hs r e).2 (step s hs r e).1

private def principalPart (b : TSOrd) := if IsAddPrincipal b then b else 1

private theorem principalPart_ok (b : TSOrd) : IsAddPrincipal (principalPart b) := by
  unfold principalPart
  split
  · assumption
  exact ⟨isPrincipal_add_one,one_ne_zero⟩

/-- Recursion on finite call trees. No arbitrary fuel and no dependence on a chosen width. -/
private abbrev PrincipalValue := {b : TSOrd // IsAddPrincipal b}

private def evalBody (s : EvalSeq) (rec : ∀ r, EvalCall r s → PrincipalValue) : PrincipalValue :=
  let b := principalPart (evalStep s).2
  if e : ∃ r, EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val * b, eval_mul_principal v.property (principalPart_ok _)⟩
  else ⟨b,principalPart_ok _⟩

private def evalAcc (s : EvalSeq) (hs : Acc EvalCall s) : PrincipalValue :=
  Acc.rec (motive := fun _ _ => PrincipalValue) (fun x _ ih => evalBody x ih) hs

private theorem unfoldAcc (s : EvalSeq) (h : Acc EvalCall s) :
    evalAcc s h = evalBody s (fun r e => evalAcc r (h.inv e)) := by cases h; rfl

def evalO (s : EvalSeq) := if h : Acc EvalCall s then (evalAcc s h).val else 1

theorem evalO_isAddPrincipal (s : EvalSeq) : IsAddPrincipal (evalO s) := by
  unfold evalO
  split
  · exact (evalAcc _ _).property
  exact ⟨isPrincipal_add_one,one_ne_zero⟩

private theorem step_append (p : EvalSeq) (b : TSOrd) : evalStep (p ++ [b]) = evalPlan p b := by
  simp [evalStep,evalLast]

private theorem evalStop {s : EvalSeq} {b : TSOrd} (hp : IsAddPrincipal b)
    (e : evalStep s = (none,b)) : evalO s = b := by
  have hn : ¬ ∃ r, EvalCall r s := by simp [EvalCall,e]
  have h : Acc EvalCall s := .intro _ fun r hr => (hn ⟨r,hr⟩).elim
  rw [evalO, dif_pos h, unfoldAcc, evalBody, dif_neg hn]
  simp [e,principalPart,hp]

private theorem evalGo {s r : EvalSeq} {b : TSOrd} (hp : IsAddPrincipal b)
    (e : evalStep s = (some r,b)) (h : Acc EvalCall r) : evalO s = evalO r * b := by
  have he : ∃ q, EvalCall q s := ⟨r,by simp [EvalCall,e]⟩
  have unique : ∀ q, EvalCall q s → q = r := by simp [EvalCall,e,eq_comm]
  have hs : Acc EvalCall s := .intro _ fun q hq => (unique q hq).symm ▸ h
  rw [evalO, dif_pos hs, unfoldAcc, evalBody, dif_pos he, evalO, dif_pos h]
  have eq := unique _ he.choose_spec
  subst r
  simp [principalPart,e,hp]

variable {p : EvalSeq} {b : TSOrd}

theorem evalO_case2 (hp : IsAddPrincipal b) (hc : EvalC2 p b) (h : Acc EvalCall p) :
    evalO (p ++ [b]) = evalO p * b := by
  apply evalGo hp _ h
  rw [step_append,evalPlan,if_pos hc]

theorem evalO_case3 (hc : EvalC3 p b) (h : Acc EvalCall (hOp (evalSecond b) p (mnfHead b))) :
    evalO (p ++ [b]) = evalO (hOp (evalSecond b) p (mnfHead b)) * mnfTail b := by
  have hn : ¬ EvalC2 p b := fun q => hc.1.not_ge q.2
  have ht : InMNF (mnfFactors b).tail := by
    have sub := List.tail_sublist (mnfFactors b)
    exact ⟨(mnf_normal b).1.sublist sub, fun y hy => (mnf_normal b).2 y (sub.subset hy)⟩
  apply evalGo (mnf_prod_principal ht) _ h
  rw [step_append,evalPlan,if_neg hn,if_pos hc,mnfTail]



theorem evalO_case4 (hp : IsAddPrincipal b) (h2 : ¬ EvalC2 p b) (h3 : ¬ EvalC3 p b)
    (h : ∀ r, evalFourth p b = some r → Acc EvalCall r) :
    evalO (p ++ [b]) = (evalFourth p b).elim b (fun r => evalO r * b) := by
  have e : evalStep (p ++ [b]) = (evalFourth p b,b) := by rw [step_append,evalPlan,if_neg h2,if_neg h3]
  cases he : evalFourth p b with
  | none => rw [he] at e; exact evalStop hp e
  | some r => rw [he] at e; exact evalGo hp e (h r he)

theorem evalO_base (hp : IsAddPrincipal b) (hb : b ≤ evalBase b) : evalO [b] = b := by
  have hn : ¬ EvalC3 [] b := by
    intro h
    have ht : 1 ≤ mnfTail b := by
      have sub := List.tail_sublist (mnfFactors b)
      exact Order.one_le_iff_ne_zero.mpr (mnf_prod_principal (s := (mnfFactors b).tail)
        ⟨(mnf_normal b).1.sublist sub, fun y hy => (mnf_normal b).2 y (sub.subset hy)⟩).2
    have le := mul_le_mul_of_nonneg_left ht (show 0 ≤ mnfHead b from zero_le)
    rw [mul_one,mnf_split hp] at le
    exact h.1.not_ge (le.trans hb)
  apply evalStop hp
  have he : b ≤ evalPrev [] b := hb
  simp [evalStep,evalLast,evalPlan,EvalC2,hn,evalFourth,evalPivot,evalBlocks,evalFinalBlock,he]

#print axioms widthLex_wf
#print axioms eval_accessible
#print axioms evalO_isAddPrincipal
#print axioms evalO_base
#print axioms evalO_case2
#print axioms evalO_case3
#print axioms evalO_case4
end
end LogicUnity.CrossRepo.Wilken2021
