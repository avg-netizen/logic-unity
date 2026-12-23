import LogicUnity.CrossRepo.RoadCrossRootMainCompMore
/-!
# Programs with functions on `Fin d` or changing tape functions, in a form that `rc` can follow

`Mixed.move` has its children as a function on `Fin d`; here they are a list. `Mixed.rows` and the reader `descend` change the tape function on the way; here the state is the number of times it was raised.
-/
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ## Programs on `Mixed` -/
open PointerCover.Stack (Mixed Expr Script Cnf cnfAdd cnfMulPow cnf scriptToCnf)
open PointerCover.Stack.Mixed.Parse (Events Event pack branch spell)

@[rceq] theorem ofFn_zero {α : Type} (f : Fin 0 → α) : List.ofFn f = [] := rfl
attribute [rceq] moveL_eq
@[rceq] theorem fill_eq' {δ : Type} {d : ℕ} (c : δ) (k : Fin d → δ) (i : ℕ) : PointerCover.Stack.Diagram.fill c k i = ((List.ofFn k)[i]?).getD c := by
  unfold PointerCover.Stack.Diagram.fill
  by_cases h : i < d
  · rw [dif_pos h,List.getElem?_eq_getElem (by simpa using h)]; simp
  · rw [dif_neg h,List.getElem?_eq_none (by simpa using h)]; rfl
/-- `scriptToCnf` with the children in a list. -/
def scriptL (l : List Expr) : Script → Cnf
  | .nil => []
  | .say p => [(l[p]?,0)]
  | .seq s t => cnfAdd (scriptL l s) (scriptL l t)
  | .loop s t => cnfMulPow (scriptL l s) (cnf t)
@[rceq] theorem scriptL_eq (d : ℕ) (k : Fin d → Expr) : ∀ s, scriptToCnf d k s = scriptL (List.ofFn k) s
  | .nil => rfl
  | .say p => by
    rw [scriptToCnf,scriptL]
    by_cases h : p < d
    · rw [dif_pos h,List.getElem?_eq_getElem (by simpa using h)]; simp
    · rw [dif_neg h,List.getElem?_eq_none (by simpa using h)]
  | .seq s t => by rw [scriptToCnf,scriptL,scriptL_eq d k s,scriptL_eq d k t]
  | .loop s t => by rw [scriptToCnf,scriptL,scriptL_eq d k s]
@[rceq] theorem pack_eq (p q : Mixed) (s : Events) : pack p q s = moveL p q (s.map Event.child) (spell s) := by
  rw [pack,moveL_eq]; congr 1
  exact Tac.ofFn_of Event.child s
/-- `Mixed.rows` for the tape function raised `d` times. -/
def rowsQ (T : ℕ → Pat) : ℕ → Mixed → Pat
  | _,.seed => BOPath.Above.Product.factorRows
  | d,.raise t => rowsQ T (d+1) t
  | d,.move p q n kids w => PointerCover.Stack.Diagram.following (lft T d) (rowsQ T d p) (rowsQ T d q) (PointerCover.Stack.Diagram.fill [] fun i => rowsQ T d (kids i)) n w
theorem rowsQ_eq (T : ℕ → Pat) : ∀ (t : Mixed) d, Mixed.rows (lft T d) t = rowsQ T d t
  | .seed,_ => rfl
  | .raise t,d => by
    rw [Mixed.rows,rowsQ,← rowsQ_eq T t (d+1)]; rfl
  | .move p q n kids w,d => by
    rw [Mixed.rows,rowsQ,rowsQ_eq T p,rowsQ_eq T q]; congr 2; funext i; exact rowsQ_eq T (kids i) d
@[rceq] theorem rows_eq (T : ℕ → Pat) (t : Mixed) : Mixed.rows T t = rowsQ T 0 t := rowsQ_eq T t 0
open PointerCover.Stack.Mixed.Parse (Reader descend readMove nextBase nextBase_eq)
/-- The reader `descend` for the tape function raised `d` times. -/
def descQ (T : ℕ → Pat) : ℕ → ℕ → Pat → Option Mixed
  | 0,_,P => if P = BOPath.Above.Product.factorRows then some .seed else none
  | n+1,d,P =>
    if P = BOPath.Above.Product.factorRows then some .seed
    else if P.take 5 = BOPath.Above.Product.factorRows ∧ (lft T d 5).length + 19 ≤ P.length then
      (readMove (lft T d) (descQ T n d) P).orElse fun _ => (descQ T n (d+1) P).map Mixed.raise
    else none
theorem descQ_eq (T : ℕ → Pat) : ∀ n d, descend n (lft T d) = descQ T n d
  | 0,_ => rfl
  | n+1,d => by
    funext P
    rw [descend,descQ,nextBase_eq,descQ_eq T n d,show BOPath.Above.Product.largeRows (lft T d) = lft T (d+1) from rfl,descQ_eq T n (d+1)]; rfl
@[rceq] theorem descend_eq (T : ℕ → Pat) (n : ℕ) (P : Pat) : descend n T P = descQ T n 0 P := congrFun (descQ_eq T n 0) P
@[rceq] theorem smallJoin_eq (t : ℕ) (u v : Calc.SmallCode) : Calc.smallJoin t u v = if t = 0 then Calc.smallOmega else if t = 1 then Calc.smallMul u v else if t = 2 then Calc.smallPow u v else Calc.smallDiag u := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; rfl
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := mxSz_mem (by first | exact ($hc).2 | (simp_all; done)); simp_all <;> omega))
/-- The tape after the exponents are filled in, with a list instead of nested functions. -/
def dnQ (w : ℕ → ℕ → Pat) (V : Calc.Gen.Pc) : ℕ → ℕ → List ℕ → ℕ → Pat
  | 0,_,rs,i => V rs i
  | r+1,m,rs,i => w m i ++ dnQ w V r (m+1) (i::rs) (i+(w m i).length)
theorem dnQ_app (w : ℕ → ℕ → Pat) (V : Calc.Gen.Pc) : ∀ r m, dnQ w (Calc.Gen.app (Calc.Gen.wordP (w (m+r))) V) r m = dnQ w V (r+1) m
  | 0,m => rfl
  | r+1,m => by
    funext rs i
    rw [dnQ,show m+(r+1) = m+1+r by omega,dnQ_app w V r (m+1)]; rfl
theorem dnQ_eq (w : ℕ → ℕ → Pat) : ∀ k V, Calc.Gen.dnP w k V = dnQ w V k 0
  | 0,V => rfl
  | k+1,V => by rw [Calc.Gen.dnP,dnQ_eq w k,← dnQ_app w V k 0,Nat.zero_add]
@[rceq] theorem dnP_eq (w : ℕ → ℕ → Pat) (k : ℕ) (V : Calc.Gen.Pc) (rs : List ℕ) (i : ℕ) : Calc.Gen.dnP w k V rs i = dnQ w V k 0 rs i := congrFun (congrFun (dnQ_eq w k V) rs) i
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
