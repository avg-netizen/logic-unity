import LogicUnity.CrossRepo.CodexCrossRootWordAct

/-!
# CROSS-ROOT. Eliminating all nested words over arbitrary coefficients

The parse uses the finite Pre test. The partial program stages only
subroutine calls on earlier tapes. No test of rankability is performed.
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

def WordTape (P : Pat) : Prop :=
  ∃ A V r, P = stem++(A++V) ∧ Pre (A++V) ∧ A ≠ [] ∧ ReadsW (slot A) V r

def tryWord (P : Pat) (k : ℕ) : Option (Pat × Script) :=
  let W := P.drop 3
  let A := W.take k
  if P = stem++W ∧ Back.preB W = true ∧ A ≠ [] then
    (plan (W.length+1) (slot A) (W.drop k)).map fun s => (A,s)
  else none

def findWord (P : Pat) : Option (Pat × Script) :=
  ((List.range P.length).find? fun i => (tryWord P i).isSome).bind (tryWord P)

@[rcomp] theorem c_tryWord : Computable fun p : Pat × ℕ => tryWord p.1 p.2 := by
  unfold tryWord; comp
@[rcomp] theorem c_findWord : Computable findWord := by unfold findWord; comp

theorem findWord_sound (a : findWord P = some (A,r)) :
    ∃ V, P = stem++(A++V) ∧ Pre (A++V) ∧ A ≠ [] ∧ ReadsW (slot A) V r := by
  obtain ⟨i,_,e⟩ := Option.bind_eq_some_iff.mp a
  unfold tryWord at e
  dsimp only at e
  split at e
  next b =>
    obtain ⟨s,d,h⟩ := Option.map_eq_some_iff.mp e
    cases h
    refine ⟨_,?_,?_,b.2.2,plan_reads d⟩
    · rw [List.take_append_drop]; exact b.1
    rw [List.take_append_drop]; exact Back.preB_iff.mp b.2.1
  next => cases e

theorem findWord_iff : (findWord P).isSome = true ↔ WordTape P := by
  constructor
  · intro h
    obtain ⟨⟨A,r⟩,a⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨V,e⟩ := findWord_sound a
    exact ⟨_,_,_,e⟩
  rintro ⟨A,V,r,e,v,a,d⟩
  have h : (tryWord P A.length).isSome = true := by
    have f := d.plan_yes (k:=(A++V).length+1) (by rw [List.length_append]; omega)
    rw [List.length_append] at f
    simp [tryWord,Back.preB_iff.mpr v,a,e,f]
  have p := d.pos
  have l : A.length ∈ List.range P.length := List.mem_range.mpr
    (by rw [e,List.length_append,List.length_append]; omega)
  unfold findWord
  cases b : (List.range P.length).find? (fun i => (tryWord P i).isSome) with
  | none => exact (List.find?_eq_none.mp b _ l h).elim
  | some i => have k := List.find?_some b; exact k

def stage (b : Tools) (n : ℕ) (c : Code) (A : Pat) (s : Script) : Option CutAddr :=
  (atTime c n (stem++A)).bind fun i =>
    (execute b c n s (some [])).map fun st => evN b ((st[0]?).getD [],i)

def ask (b : Tools) (n : ℕ) (q : Code × Pat) : Option CutAddr :=
  let t := (findWord q.2).getD ([],[])
  stage b n q.1 t.1 t.2

abbrev StageArg := ℕ × Code × Pat × Script
theorem stage_computable (t : b.Good) :
    Computable fun p : StageArg => stage b p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have a : Computable fun p : StageArg => atTime p.2.1 p.1 (stem++p.2.2.1) := by comp
  have d : Computable fun p : StageArg × CutAddr => ((p.1.2.1,p.1.1,p.1.2.2.2,some []) : ExecArg) :=
    by comp
  have g : Computable fun p : (StageArg × CutAddr) × StackW =>
      ((p.2[0]?).getD [],p.1.2) := by comp
  exact Computable.option_bind a
    (Computable.option_map ((execute_computable t).comp d) ((evN_computable t).comp g).to₂).to₂

set_option maxHeartbeats 2800000 in
theorem ask_computable (t : b.Good) : Computable₂ (ask b) := by
  have a : Computable fun p : ℕ × Code × Pat =>
      (p.1,p.2.1,((findWord p.2.2).getD ([],[])).1,((findWord p.2.2).getD ([],[])).2) := by comp
  exact (stage_computable t).comp a

theorem stage_good (e : i ∈ runCode c (stem++A)) (r : Says b c s l) :
    (∀ n, stage b n c A s = none ∨ stage b n c A s = some (evN b (l,i))) ∧
    ∃ N, stage b N c A s = some (evN b (l,i)) := by
  obtain ⟨a,N,v⟩ := atTime_good e
  obtain ⟨o,M,w⟩ := r
  constructor
  · intro n
    unfold stage
    rcases a n with f|f
    · rw [f]; exact .inl rfl
    rw [f,Option.bind_some]
    rcases o n [] with g|g
    · rw [g]; exact .inl rfl
    rw [g]; exact .inr rfl
  refine ⟨max N M,?_⟩
  rw [stage,v _ (by omega),Option.bind_some,w _ (by omega)]
  rfl


theorem word_rule : RuleOn WordTape := by
  obtain ⟨b,t⟩ := RoadCrossRoot.NOrdE.tools namesC jumpP
  refine ⟨RoadCrossRoot.Open.run (ask b),run_partrec (ask_computable t),?_⟩
  intro P x c h v r _ d
  obtain ⟨⟨A,s⟩,a⟩ := Option.isSome_iff_exists.mp (findWord_iff.mpr h)
  obtain ⟨V,rfl,p,q,o⟩ := findWord_sound a
  have w : Weak (A++V) x := ⟨p.linked,p.valid,p.stable,r⟩
  obtain ⟨T,F,l,u,m,g,z,j,k,e⟩ := o.brief t q rfl w d
  obtain ⟨y,f,_,i,n,bn⟩ := earlier_pre w d (List.length_pos_iff.mp o.pos)
  have h := List.length_pos_iff.mpr q
  have y0 := weak_omega f h
  have l1 : 5 ≤ slot A := by rw [slot_eq]; omega
  have w' := m.act f (one_lt_omega0.trans_le y0) l1
  rw [g,e y y0] at w'
  have eq := hasRankRaw_unique w'.rank w.rank
  obtain ⟨all,N,here⟩ := stage_good n z
  have eq' : ∀ m, ask b m (c,stem++(A++V)) = stage b m c A s := by
    intro m; simp only [ask,a,Option.getD_some]
  obtain ⟨a',mem,p',j'⟩ := run_spec (p:=ask b) (a:=(c,stem++(A++V)))
    ⟨N,by rw [eq',here]; rfl⟩
  rw [eq'] at j'
  rcases all p' with g|g
  · rw [g] at j'; cases j'
  rw [g] at j'
  obtain rfl := Option.some.inj j'
  exact ⟨_,mem,eq ▸ evN_spec t j k y0 bn⟩

end Words

open Words (WordTape findWord findWord_iff word_rule)

def Bare (P : Pat) : Prop := Unsplit P ∧ ¬ WordTape P

theorem main_iff_bare_rule : RoadCrossRoot.Open.MainQuestion ↔ RuleOn Bare :=
  main_iff_unsplit_rule.trans
    (rule_remove (test:=fun P => (findWord P).isSome) (by comp) (fun _ => findWord_iff) word_rule)

theorem main_iff_bare : RoadCrossRoot.Open.MainQuestion ↔ RoadCrossRoot.Open.Names Bare :=
  ⟨fun h => h.mono fun _ _ => trivial,fun h => main_iff_bare_rule.mpr (rule_names h)⟩

end LogicUnity.CrossRepo.CodexCrossRoot
