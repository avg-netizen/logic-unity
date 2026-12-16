import LogicUnity.CrossRepo.UnitForestNF
import Mathlib.Computability.Primrec.Basic

namespace LogicUnity.CrossRepo.UnitForestNumericComparator
open LogicUnity.CrossRepo.UnitForestNF

/-- First-order arithmetic expressions of one number. Evaluating a fixed
expression uses only pairing, projections, successor, predecessor and tests. -/
inductive Expr where
  | var | lit (n : ℕ)
  | left (e : Expr) | right (e : Expr)
  | pair (a b : Expr) | succ (e : Expr) | pred (e : Expr)
  | ifEq (a b yes no : Expr)

def Expr.run : Expr → ℕ → ℕ
  | .var, n => n
  | .lit k, _ => k
  | .left e, n => (e.run n).unpair.1
  | .right e, n => (e.run n).unpair.2
  | .pair a b, n => Nat.pair (a.run n) (b.run n)
  | .succ e, n => e.run n + 1
  | .pred e, n => e.run n - 1
  | .ifEq a b yes no, n => if a.run n = b.run n then yes.run n else no.run n

theorem Expr.primitive : ∀ e : Expr, Primrec e.run
  | .var => Primrec.id
  | .lit _ => Primrec.const _
  | .left e => Primrec.fst.comp (Primrec.unpair.comp (primitive e))
  | .right e => Primrec.snd.comp (Primrec.unpair.comp (primitive e))
  | .pair a b => Primrec₂.natPair.comp (primitive a) (primitive b)
  | .succ e => Primrec.succ.comp (primitive e)
  | .pred e => Primrec.pred.comp (primitive e)
  | .ifEq a b y n => Primrec.ite (Primrec.eq.comp (primitive a) (primitive b)) (primitive y) (primitive n)

def push (a t : ℕ) : ℕ := Nat.pair a t + 1

def job (k a b : ℕ) : ℕ := Nat.pair k (Nat.pair a b)

def tag (x : ℕ) : ℕ := (x-1).unpair.1
def arg₁ (x : ℕ) : ℕ := (x-1).unpair.2.unpair.1
def arg₂ (x : ℕ) : ℕ := (x-1).unpair.2.unpair.2

def reprNF : NF → ℕ
  | .nil => 0
  | .eps i r => push 1 (Nat.pair (reprNF i) (reprNF r))
  | .pow e r => push 2 (Nat.pair (reprNF e) (reprNF r))

theorem reprNF_injective : Function.Injective reprNF := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b <;> simp [reprNF,push] at h ⊢
  | eps i r ihI ihR =>
    intro b h
    cases b with
    | nil => simp [reprNF,push] at h
    | pow j s =>
      have hp := congrArg (fun k : ℕ => (k-1).unpair.1) h
      simp [reprNF,push] at hp
    | eps j s =>
      have hi := congrArg (fun k : ℕ => (k-1).unpair.2.unpair.1) h
      have hr := congrArg (fun k : ℕ => (k-1).unpair.2.unpair.2) h
      simp only [reprNF,push,Nat.add_sub_cancel,Nat.unpair_pair] at hi hr
      rw [ihI hi,ihR hr]
  | pow i r ihI ihR =>
    intro b h
    cases b with
    | nil => simp [reprNF,push] at h
    | eps j s =>
      have hp := congrArg (fun k : ℕ => (k-1).unpair.1) h
      simp [reprNF,push] at hp
    | pow j s =>
      have hi := congrArg (fun k : ℕ => (k-1).unpair.2.unpair.1) h
      have hr := congrArg (fun k : ℕ => (k-1).unpair.2.unpair.2) h
      simp only [reprNF,push,Nat.add_sub_cancel,Nat.unpair_pair] at hi hr
      rw [ihI hi,ihR hr]

def reprOrd : Ordering → ℕ
  | .eq => 0
  | .lt => 1
  | .gt => 2

def pushE (a t : Expr) : Expr := .succ (.pair a t)
def headE (x : Expr) : Expr := .left (.pred x)
def tailE (x : Expr) : Expr := .right (.pred x)
def jobE (k a b : Expr) : Expr := .pair k (.pair a b)

def stepExpr : Expr := Id.run do
  let todo := Expr.left .var
  let done := Expr.right .var
  let tag := Expr.left (headE todo)
  let args := Expr.right (headE todo)
  let x := Expr.left args
  let y := Expr.right args
  let rest := tailE todo
  let put (v : Expr) := Expr.pair rest (pushE v done)
  let moreJobs (js : Expr) := Expr.pair js done
  let decode := fun z => (headE z, Expr.left (tailE z), Expr.right (tailE z))
  let (tx, a, r) := decode x
  let (ty, b, s) := decode y
  let norm := jobE (.lit 3) (.lit 0) (.lit 0)
  let swap := jobE (.lit 4) (.lit 0) (.lit 0)
  let thenJ := jobE (.lit 2) (.lit 0) (.lit 0)
  let cmp := jobE (.lit 0)
  let cmpEP := jobE (.lit 1)
  let base :=
    Expr.ifEq x (.lit 0) (Expr.ifEq y (.lit 0) (put (.lit 0)) (put (.lit 1)))
    (Expr.ifEq y (.lit 0) (put (.lit 2))
      (Expr.ifEq tx ty
        (moreJobs (pushE (cmp a b) (pushE (cmp r s) (pushE thenJ rest))))
        (Expr.ifEq tx (.lit 1)
          (moreJobs (pushE (cmpEP a b) rest))
          (moreJobs (pushE (cmpEP b a) (pushE swap rest))))))
  let mixed :=
    Expr.ifEq y (.lit 0) (put (.lit 2))
    (Expr.ifEq ty (.lit 1)
      (moreJobs (pushE (cmp x b) (pushE norm rest)))
      (moreJobs (pushE (cmpEP x b) (pushE norm rest))))
  let z := headE done
  let prev := headE (tailE done)
  let more := tailE done
  let join := Expr.pair rest (pushE (Expr.ifEq prev (.lit 0) z prev) (tailE more))
  let normal := Expr.pair rest (pushE (Expr.ifEq z (.lit 2) (.lit 2) (.lit 1)) more)
  let swapped := Expr.pair rest
    (pushE (Expr.ifEq z (.lit 0) (.lit 0) (Expr.ifEq z (.lit 1) (.lit 2) (.lit 1))) more)
  let z4 := Expr.ifEq tag (.lit 3) normal swapped
  let z3 := Expr.ifEq tag (.lit 2) join z4
  let z2 := Expr.ifEq tag (.lit 1) mixed z3
  let z1 := Expr.ifEq tag (.lit 0) base z2
  pure (Expr.ifEq todo (.lit 0) .var z1)

def step : ℕ → ℕ := stepExpr.run

theorem step_primitive : Primrec step := stepExpr.primitive

def initial (a b : ℕ) : ℕ := Nat.pair (push (job 0 a b) 0) 0

def fuel (a b : ℕ) : ℕ := 3*(a+b+2)

/-- A single fixed arithmetic program iterated for an explicit primitive
recursive budget. Default behaviour outside well-formed codes is total. -/
def compareNat (a b : ℕ) : ℕ :=
  (((step^[fuel a b]) (initial a b)).unpair.2 - 1).unpair.1

theorem compareNat_primitive : Primrec₂ compareNat := by
  have p : Primrec (fun x : ℕ × ℕ => fuel x.1 x.2) := by
    unfold fuel
    exact Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_add.comp
      (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const _))
  have hinit : Primrec (fun x : ℕ × ℕ => initial x.1 x.2) := by
    unfold initial push job
    apply Primrec₂.natPair.comp _ (Primrec.const _)
    apply Primrec.succ.comp
    exact Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.const _)
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Primrec.const _)
  have hRun := Primrec.nat_iterate p hinit (step_primitive.comp₂ Primrec₂.right)
  exact Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp (Primrec.snd.comp (Primrec.unpair.comp hRun))))

def startCmp (a b : NF) (todo done : ℕ) : ℕ :=
  Nat.pair (push (job 0 (reprNF a) (reprNF b)) todo) done

def startEP (a b : NF) (todo done : ℕ) : ℕ :=
  Nat.pair (push (job 1 (reprNF a) (reprNF b)) todo) done

def doneWith (todo done : ℕ) (o : Ordering) : ℕ := Nat.pair todo (push (reprOrd o) done)

def join (todo : ℕ) : ℕ := push (job 2 0 0) todo
def normal (todo : ℕ) : ℕ := push (job 3 0 0) todo
def swap (todo : ℕ) : ℕ := push (job 4 0 0) todo

def reduceCmp (a b : NF) (todo done : ℕ) : ℕ :=
  match a, b with
  | .nil, .nil => doneWith todo done .eq
  | .nil, _ => doneWith todo done .lt
  | _, .nil => doneWith todo done .gt
  | .eps i r,.eps j s | .pow i r,.pow j s =>
    startCmp i j (push (job 0 (reprNF r) (reprNF s)) (join todo)) done
  | .eps i _,.pow j _ => startEP i j todo done
  | .pow i _,.eps j _ => startEP j i (swap todo) done

def reduceEP (a b : NF) (todo done : ℕ) : ℕ :=
  match b with
  | .nil => doneWith todo done .gt
  | .eps j _ => startCmp a j (normal todo) done
  | .pow j _ => startEP a j (normal todo) done

theorem step_compare (a b : NF) (todo done : ℕ) :
    step (startCmp a b todo done) = reduceCmp a b todo done := by
  cases a <;> cases b <;> simp [step,stepExpr,Expr.run,pushE,headE,tailE,jobE,
    startCmp,startEP,reduceCmp,doneWith,reprNF,reprOrd,push,job,swap,join]

theorem step_ep (a b : NF) (todo done : ℕ) :
    step (startEP a b todo done) = reduceEP a b todo done := by
  cases b <;> simp [step,stepExpr,Expr.run,pushE,headE,tailE,jobE,
    startCmp,startEP,reduceEP,doneWith,reprNF,reprOrd,push,job,normal]

theorem step_join (a b : Ordering) (todo done : ℕ) :
    step (doneWith (join todo) (push (reprOrd a) done) b) = doneWith todo done (a.then b) := by
  cases a <;> cases b <;> simp [step,stepExpr,Expr.run,pushE,headE,tailE,jobE,
    doneWith,reprOrd,push,job,join,Ordering.then]

theorem step_normal (a : Ordering) (todo done : ℕ) :
    step (doneWith (normal todo) done a) = doneWith todo done (if a = .gt then .gt else .lt) := by
  cases a <;> simp [step,stepExpr,Expr.run,pushE,headE,tailE,jobE,doneWith,reprOrd,push,job,normal]

theorem step_swap (a : Ordering) (todo done : ℕ) :
    step (doneWith (swap todo) done a) = doneWith todo done a.swap := by
  cases a <;> simp [step,stepExpr,Expr.run,pushE,headE,tailE,jobE,doneWith,reprOrd,push,job,swap,Ordering.swap]

theorem step_halt (done : ℕ) : step (Nat.pair 0 done) = Nat.pair 0 done := by
  simp [step,stepExpr,Expr.run]

def run (n s : ℕ) : ℕ := (step^[n]) s

theorem run_add (m n s : ℕ) : run (m+n) s = run n (run m s) := by
  simp [run,Nat.add_comm m n,Function.iterate_add_apply]

theorem run_one (s : ℕ) : run 1 s = step s := rfl

def nodes : NF → ℕ
  | .nil => 1
  | .eps i r | .pow i r => nodes i + nodes r + 1

theorem nodes_le_repr : ∀ a : NF, nodes a ≤ reprNF a + 1
  | .nil => le_rfl
  | .eps i r => by
    simp only [nodes,reprNF,push]
    have h₁ := nodes_le_repr i
    have h₂ := nodes_le_repr r
    have h₃ := Nat.add_le_pair (reprNF i) (reprNF r)
    have h₄ := Nat.add_le_pair 1 (Nat.pair (reprNF i) (reprNF r))
    omega
  | .pow i r => by
    simp only [nodes,reprNF,push]
    have h₁ := nodes_le_repr i
    have h₂ := nodes_le_repr r
    have h₃ := Nat.add_le_pair (reprNF i) (reprNF r)
    have h₄ := Nat.add_le_pair 2 (Nat.pair (reprNF i) (reprNF r))
    omega

mutual
def ticksCmp : NF → NF → ℕ
  | .nil,_ | _,.nil => 1
  | .eps i r,.eps j s | .pow i r,.pow j s =>
    1 + ticksCmp i j + ticksCmp r s + 1
  | .eps i _,.pow j _ => 1 + ticksEP i j
  | .pow i _,.eps j _ => 1 + ticksEP j i + 1
termination_by a b => sizeOf a + sizeOf b

def ticksEP : NF → NF → ℕ
  | _,.nil => 1
  | a,.eps b _ => 1 + ticksCmp a b + 1
  | a,.pow b _ => 1 + ticksEP a b + 1
termination_by a b => sizeOf a + sizeOf b
end

mutual
theorem run_cmp : ∀ (a b : NF) (todo done : ℕ),
    run (ticksCmp a b) (startCmp a b todo done) = doneWith todo done (a.cmp b)
  | .nil,.nil,todo,done => by simp [ticksCmp,run_one,step_compare,reduceCmp,NF.cmp]
  | .nil,.eps i r,todo,done => by simp [ticksCmp,run_one,step_compare,reduceCmp,NF.cmp]
  | .nil,.pow i r,todo,done => by simp [ticksCmp,run_one,step_compare,reduceCmp,NF.cmp]
  | .eps i r,.nil,todo,done => by simp [ticksCmp,run_one,step_compare,reduceCmp,NF.cmp]
  | .pow i r,.nil,todo,done => by simp [ticksCmp,run_one,step_compare,reduceCmp,NF.cmp]
  | .eps i r,.eps j s,todo,done => by
    rw [ticksCmp,run_add,run_add,run_add]
    simp only [run_one,step_compare,reduceCmp,run_cmp i j]
    rw [show doneWith (push (job 0 (reprNF r) (reprNF s)) (join todo)) done (i.cmp j)
      = startCmp r s (join todo) (push (reprOrd (i.cmp j)) done) from rfl]
    rw [run_cmp r s,step_join,NF.cmp]
  | .pow i r,.pow j s,todo,done => by
    rw [ticksCmp,run_add,run_add,run_add]
    simp only [run_one,step_compare,reduceCmp,run_cmp i j]
    rw [show doneWith (push (job 0 (reprNF r) (reprNF s)) (join todo)) done (i.cmp j)
      = startCmp r s (join todo) (push (reprOrd (i.cmp j)) done) from rfl]
    rw [run_cmp r s,step_join,NF.cmp]
  | .eps i r,.pow j s,todo,done => by
    rw [ticksCmp,run_add,run_one,step_compare,reduceCmp,run_ep i j,NF.cmp]
  | .pow i r,.eps j s,todo,done => by
    rw [ticksCmp,run_add,run_add]
    simp only [run_one,step_compare,reduceCmp,run_ep j i,step_swap,NF.cmp]
termination_by a b => sizeOf a + sizeOf b

theorem run_ep : ∀ (a b : NF) (todo done : ℕ),
    run (ticksEP a b) (startEP a b todo done) = doneWith todo done (a.cmpEP b)
  | a,.nil,todo,done => by simp [ticksEP,run_one,step_ep,reduceEP,NF.cmpEP]
  | a,.eps b r,todo,done => by
    rw [ticksEP,run_add,run_add]
    simp only [run_one,step_ep,reduceEP,run_cmp a b,step_normal,NF.cmpEP]
  | a,.pow b r,todo,done => by
    rw [ticksEP,run_add,run_add]
    simp only [run_one,step_ep,reduceEP,run_ep a b,step_normal,NF.cmpEP]
termination_by a b => sizeOf a + sizeOf b
end

mutual
theorem ticks_cmp_le : ∀ a b : NF, ticksCmp a b ≤ 3*(nodes a+nodes b)
  | .nil,.nil | .nil,.eps _ _ | .nil,.pow _ _ | .eps _ _,.nil | .pow _ _,.nil => by
    simp [ticksCmp,nodes] <;> omega
  | .eps i r,.eps j s | .pow i r,.pow j s => by
    simp only [ticksCmp,nodes]
    have := ticks_cmp_le i j
    have := ticks_cmp_le r s
    omega
  | .eps i r,.pow j s => by
    simp only [ticksCmp,nodes]
    have := ticks_ep_le i j
    omega
  | .pow i r,.eps j s => by
    simp only [ticksCmp,nodes]
    have := ticks_ep_le j i
    omega
termination_by a b => sizeOf a + sizeOf b

theorem ticks_ep_le : ∀ a b : NF, ticksEP a b ≤ 3*(nodes a+nodes b)
  | a,.nil => by simp [ticksEP,nodes]; omega
  | a,.eps b r => by
    simp only [ticksEP,nodes]
    have := ticks_cmp_le a b
    omega
  | a,.pow b r => by
    simp only [ticksEP,nodes]
    have := ticks_ep_le a b
    omega
termination_by a b => sizeOf a + sizeOf b
end

theorem run_halt (n done : ℕ) : run n (Nat.pair 0 done) = Nat.pair 0 done := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show n+1 = n+1 by rfl,run_add,ih,run_one,step_halt]

theorem compareNat_correct (a b : NF) :
    compareNat (reprNF a) (reprNF b) = reprOrd (a.cmp b) := by
  have hBound : ticksCmp a b ≤ fuel (reprNF a) (reprNF b) := by
    have := ticks_cmp_le a b
    have := nodes_le_repr a
    have := nodes_le_repr b
    unfold fuel
    omega
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le hBound
  show ((run (fuel (reprNF a) (reprNF b)) (startCmp a b 0 0)).unpair.2 - 1).unpair.1 = _
  rw [eq,run_add,run_cmp]
  simp [doneWith,run_halt,push]

theorem compareNat_lt_iff {a b : NF} (ha : a.Norm) (hb : b.Norm) :
    compareNat (reprNF a) (reprNF b) = 1 ↔ a.val < b.val := by
  rw [compareNat_correct,← NF.cmp_lt_iff ha hb]
  cases a.cmp b <;> decide

end LogicUnity.CrossRepo.UnitForestNumericComparator

#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.compareNat_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.run_cmp
#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.ticks_cmp_le
#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.compareNat_correct
#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.compareNat_lt_iff
#print axioms LogicUnity.CrossRepo.UnitForestNumericComparator.reprNF_injective

