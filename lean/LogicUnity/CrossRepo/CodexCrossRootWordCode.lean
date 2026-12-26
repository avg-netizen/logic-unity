import LogicUnity.CrossRepo.CodexCrossRootWords

/-!
# CROSS-ROOT. Computing the simple steps of a word

Staging only concerns the names of the coefficients. All operations on
simple steps use the verified programs of RoadCrossRoot.NOrdE.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace Words
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Back (Pre)
open RoadCrossRoot.NOrdE (SC Tools SL OS OkL)
open OutsideFour (cat cap lap lim Lim sp)
variable {A B J X Y : Pat} {r s t : List (ℕ × Pat)} {g h : ℕ}

open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

def atTime (c : Code) (n : ℕ) (P : Pat) : Option CutAddr :=
  (c.evaln n (Encodable.encode P)).map fun v => (Encodable.decode v).getD (0,[])

@[rcomp] theorem c_atTime : Computable fun p : Code × ℕ × Pat => atTime p.1 p.2.1 p.2.2 := by
  have a : Primrec fun q : Code × ℕ × Pat => q.1.evaln q.2.1 (Encodable.encode q.2.2) :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp .snd) .fst)
      (Primrec.encode.comp (Primrec.snd.comp .snd)))
  exact Computable.option_map a.to_comp
    (Computable.option_getD (Computable.decode.comp .snd) (.const _)).to₂

theorem atTime_good (e : i ∈ runCode c P) :
    (∀ n, atTime c n P = none ∨ atTime c n P = some i) ∧
    ∃ N, ∀ n, N ≤ n → atTime c n P = some i := by
  obtain ⟨v,r,rfl⟩ := (Part.mem_map_iff _).mp e
  constructor
  · intro n
    unfold atTime
    cases a : c.evaln n (Encodable.encode P) with
    | none => exact .inl rfl
    | some w =>
      have eq : w = v := Part.mem_unique (Code.evaln_sound a) r
      rw [eq]; exact .inr rfl
  obtain ⟨N,a⟩ := Code.evaln_complete.mp r
  refine ⟨N,fun n h => ?_⟩
  have p : c.evaln n (Encodable.encode P) = some v := Code.evaln_mono h a
  simp [atTime,p]

abbrev StackW := List (List SC)
abbrev Token := ℕ × Pat
def push (b : Tools) (c : Code) (n : ℕ) (st : StackW) (a : Token) : Option StackW :=
  let i := (st[0]?).getD []
  let j := (st[1]?).getD []
  cond (decide (a.1 = 0)) (some ([(0,b.one,0,0)]::st)) <|
  cond (decide (a.1 < 3)) ((atTime c n (stem++a.2)).map fun v => [(a.1,v,0,0)]::st) <|
  cond (decide (a.1 = 3)) (some ((j++i)::st.drop 2)) <|
  cond (decide (a.1 = 4)) (some ((clN b b.om nx i)::st.drop 1))
    (some ((clN b b.oo lx i)::st.drop 1))

abbrev PushArg := Code × ℕ × StackW × Token
theorem push_computable (T : b.Good) :
    Computable fun p : PushArg => push b p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have a : Computable fun p : PushArg => (p.2.2.1[0]?).getD [] := by comp
  have d : Computable fun p : PushArg => p.2.2.1.drop 1 := by comp
  unfold push
  exact Computable.cond (by comp) (by comp) (Computable.cond (by comp) (by comp)
    (Computable.cond (by comp) (by comp) (Computable.cond (by comp)
      (Computable.option_some.comp (Computable.list_cons.comp
        ((clN_computable T _ nx_computable).comp a) d))
      (Computable.option_some.comp (Computable.list_cons.comp
        ((clN_computable T _ lx_computable).comp a) d)))))

def execute (b : Tools) (c : Code) (n : ℕ) (r : Script) (st : Option StackW) : Option StackW :=
  r.foldl (fun z a => z.bind fun u => push b c n u a) st

abbrev ExecArg := Code × ℕ × Script × Option StackW
theorem execute_computable (T : b.Good) :
    Computable fun p : ExecArg => execute b p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have a : Computable fun p : (ExecArg × Option StackW × Token) × StackW =>
      (p.1.1.1,p.1.1.2.1,p.2,p.1.2.2) := by comp
  exact RoadCrossRoot.CtoA.computable_foldl
    (f:=fun p : ExecArg => p.2.2.1) (g:=fun p => p.2.2.2)
    (h:=fun q => q.2.1.bind fun u => push b q.1.1 q.1.2.1 u q.2.2)
    (by comp) (by comp) (Computable.option_bind (Computable.fst.comp .snd)
      ((push_computable T).comp a).to₂)

@[simp] theorem execute_none (b : Tools) (c : Code) (n : ℕ) (r : Script) :
    execute b c n r none = none := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem execute_append (b : Tools) (c : Code) (n : ℕ) (r s : Script) (z : Option StackW) :
    execute b c n (r++s) z = execute b c n s (execute b c n r z) := by
  unfold execute; rw [List.foldl_append]

def Says (b : Tools) (c : Code) (r : Script) (l : List SC) : Prop :=
  (∀ n st, execute b c n r (some st) = none ∨ execute b c n r (some st) = some (l::st)) ∧
  ∃ N, ∀ n, N ≤ n → ∀ st, execute b c n r (some st) = some (l::st)


theorem Says.self (b : Tools) (c : Code) : Says b c [(0,[])] [(0,b.one,0,0)] :=
  ⟨fun _ _ => .inr rfl,0,fun _ _ _ => rfl⟩

theorem Says.coef (h : p ≤ 1) (e : i ∈ runCode c (stem++V)) :
    Says b c [(p+1,V)] [(p+1,i,0,0)] := by
  obtain ⟨a,N,d⟩ := atTime_good e
  have g : p+1 < 3 := by omega
  constructor
  · intro n st
    rcases a n with u|u <;> simp [execute,push,u,g]
  exact ⟨N, fun n h st => by simp [execute,push,g,d n h]⟩

theorem Says.merge (a : Says b c r l) (d : Says b c s m') :
    Says b c (Words.merge r s) (l++m') := by
  obtain ⟨a,N,u⟩ := a
  obtain ⟨d,M,v⟩ := d
  constructor
  · intro n st
    rw [Words.merge,execute_append,execute_append]
    rcases a n st with e|e
    · rw [e,execute_none,execute_none]; exact .inl rfl
    rw [e]
    rcases d n (l::st) with e|e
    · rw [e,execute_none]; exact .inl rfl
    rw [e]; exact .inr rfl
  refine ⟨max N M,fun n h st => ?_⟩
  rw [Words.merge,execute_append,execute_append,u n (by omega),v n (by omega)]
  rfl

theorem Says.shut {q : List SC → List SC}
    (a : Says b c r l)
    (d : ∀ n st, push b c n (l::st) (k,[]) = some (q l::st)) :
    Says b c (Words.shut k r) (q l) := by
  obtain ⟨a,N,u⟩ := a
  constructor
  · intro n st
    rw [Words.shut,execute_append]
    rcases a n st with e|e
    · rw [e,execute_none]; exact .inl rfl
    rw [e]; exact .inr (d _ _)
  refine ⟨N,fun n h st => ?_⟩
  rw [Words.shut,execute_append,u n h]
  exact d _ _

theorem Says.cap (a : Says b c r l) : Says b c (Words.shut 4 r) (clN b b.om nx l) :=
  a.shut (q:=clN b b.om nx) (fun _ _ => rfl)
theorem Says.lap (a : Says b c r l) : Says b c (Words.shut 5 r) (clN b b.oo lx l) :=
  a.shut (q:=clN b b.oo lx) (fun _ _ => rfl)

end Words
end LogicUnity.CrossRepo.CodexCrossRoot
