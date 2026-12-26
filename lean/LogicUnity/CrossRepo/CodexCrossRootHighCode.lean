import LogicUnity.CrossRepo.CodexCrossRootHigher

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot (rootAt)
open RoadCrossRoot.Calc.Gen (prefix_lt)
open RoadCrossRoot.Comp (foldl_comp)
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {F : O → O}

abbrev IState := Pat × CutAddr
abbrev Cmd := ℕ × Pat × ℕ × ℕ × ℕ
def cert (p : IState) : Prop := ∃ x, Block p.1 (ε_ x) ∧ Nm p.2 x

def feedAt (p : IState) (f : ℕ) : Option (Pat × CutAddr × CutAddr) :=
  (endpointE epsStep f (stem++p.1)).map fun i => (p.1 ++ feed epsStep (slot p.1),p.2,i)
def digitAt (p : IState) (V : Pat) (f : ℕ) : Option (Pat × CutAddr × CutAddr) :=
  if blkB f V = true then
    (endpointE epsStep f (stem++V)).map fun i => (p.1 ++ Product.placed epsStep V (slot p.1),p.2,i)
  else none
def higherAt (p : IState) (f n m : ℕ) : Option IState :=
  if higherB f n && stepB m f n then
    let V := stepE f p.1 n
    if p.1 = V then some p else (endpointE epsStep m (stem++V)).map fun i => (V,i)
  else none

@[rcomp] theorem c_feedAt : Computable fun p : IState × ℕ => feedAt p.1 p.2 := by
  unfold feedAt; comp
@[rcomp] theorem c_digitAt : Computable fun p : IState × Pat × ℕ => digitAt p.1 p.2.1 p.2.2 := by
  unfold digitAt; comp
@[rcomp] theorem c_higherAt : Computable fun p : IState × ℕ × ℕ × ℕ =>
    higherAt p.1 p.2.1 p.2.2.1 p.2.2.2 := by unfold higherAt; comp

def exec (S : CutAddr × CutAddr → CutAddr) (p : IState) (c : Cmd) : Option IState :=
  cond (decide (c.1 < 2)) ((cond (decide (c.1 = 0)) (feedAt p c.2.2.2.2)
    (digitAt p c.2.1 c.2.2.2.2)).map fun q => (q.1,S q.2))
    (higherAt p c.2.2.1 c.2.2.2.1 c.2.2.2.2)

theorem exec_comp {S : CutAddr × CutAddr → CutAddr} (cS : Computable S) :
    Computable fun p : IState × Cmd => exec S p.1 p.2 := by
  have a : Computable fun p : IState × Cmd => decide (p.2.1 < 2) := by comp
  have b : Computable fun p : IState × Cmd => cond (decide (p.2.1 = 0)) (feedAt p.1 p.2.2.2.2.2)
      (digitAt p.1 p.2.2.1 p.2.2.2.2.2) := by comp
  have c : Computable fun p : IState × Cmd => higherAt p.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by comp
  have k : Computable fun q : (IState × Cmd) × Pat × CutAddr × CutAddr => (q.2.1,S q.2.2) :=
    (Computable.fst.comp .snd).pair (cS.comp (Computable.snd.comp .snd))
  exact Computable.cond a (Computable.option_map b k.to₂) c

def evalCmds (S : CutAddr × CutAddr → CutAddr) (o : CutAddr) (cs : List Cmd) : Option IState :=
  cs.foldl (fun u c => u.bind fun p => exec S p c) (some (factorRows,o))

theorem evalCmds_comp {S : CutAddr × CutAddr → CutAddr} (cS : Computable S) (o : CutAddr) :
    Computable (evalCmds S o) := by
  have w : Computable fun p : List Cmd × Option IState × Cmd =>
      p.2.1.bind fun u => exec S u p.2.2 :=
    Computable.option_bind (Computable.fst.comp .snd)
      ((exec_comp cS).comp (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp .fst)))).to₂
  exact foldl_comp (g:=fun (_ : List Cmd) (u : Option IState) (c : Cmd) => u.bind fun p => exec S p c) .id (.const _) w


theorem step_pre (U : Pat) (s : EpsStep) : U <+: evalStep epsStep U s := by
  cases s with
  | emit b ds => exact digit_prefix ..
  | _ => exact List.prefix_append ..

theorem higherAt_sound {p q : IState} (u : cert p) (e : higherAt p f n m = some q) :
    cert q := by
  obtain ⟨x,b,a⟩ := u
  unfold higherAt at e
  dsimp only at e
  split_ifs at e with h r
  · exact Option.some.inj e ▸ (show cert p from ⟨x,b,a⟩)
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rw [← higherB_eq] at h1
  rw [← stepB_eq] at h2
  obtain ⟨y,v,l⟩ := higher_ok h1 h2 b (RoadCrossRoot.Jump.len_pos b)
  rw [stepE_eq] at v
  have fy : ε_ y = y := by
    rcases l with l|l
    · have pre := step_pre p.1 (decodeEpsStep f n)
      rw [stepE_eq] at pre
      have u := (prefix_lt v.root v.rank b.rank ((List.prefix_append_right_inj _).mpr pre)
        (by simp [stem,LogicUnity.TrackA.Raw.base])).2
      exact False.elim ((u (fun t => r (List.append_cancel_left t))).ne l.symm)
    · exact l
  obtain ⟨i,t,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨y,by rw [fy]; exact v,endpointE_rank epsilon_jump t v.rank⟩

theorem exec_sound {S : CutAddr × CutAddr → CutAddr} {p q : IState} {c : Cmd}
    (h : ∀ i j x y, Nm i x → Nm j y → Nm (S (i,j)) (x+y))
    (u : cert p) (e : exec S p c = some q) : cert q := by
  unfold exec at e
  cases a : decide (c.1 < 2) with
  | false => rw [a,cond_false] at e; exact higherAt_sound u e
  | true =>
    rw [a,cond_true] at e
    obtain ⟨x,b,d⟩ := u
    have l := RoadCrossRoot.Jump.len_pos b
    obtain ⟨z,j,rfl⟩ := Option.map_eq_some_iff.mp e
    cases w : decide (c.1 = 0) with
    | true =>
      rw [w,cond_true,feedAt] at j
      obtain ⟨i,a,rfl⟩ := Option.map_eq_some_iff.mp j
      exact ⟨_,add_feed b l,h _ _ _ _ d (endpointE_rank epsilon_jump a b.rank)⟩
    | false =>
      rw [w,cond_false,digitAt] at j
      split_ifs at j with v
      obtain ⟨y,r⟩ := blockOk_sound (V:=c.2.1) (f:=c.2.2.2.2) epsilon_jump v
      obtain ⟨i,a,rfl⟩ := Option.map_eq_some_iff.mp j
      exact ⟨_,add_digit b l r,h _ _ _ _ d (endpointE_rank epsilon_jump a r.rank)⟩

theorem evalCmds_snoc (S : CutAddr × CutAddr → CutAddr) (o : CutAddr) (cs : List Cmd) (c : Cmd) :
    evalCmds S o (cs++[c]) = (evalCmds S o cs).bind fun p => exec S p c := by
  simp only [evalCmds,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem evalCmds_sound {S : CutAddr × CutAddr → CutAddr} {o : CutAddr} {p : IState}
    (h : ∀ i j x y, Nm i x → Nm j y → Nm (S (i,j)) (x+y)) (ho : Nm o coreBound)
    {cs : List Cmd} (e : evalCmds S o cs = some p) : cert p := by
  induction cs using List.reverseRecOn generalizing p with
  | nil =>
    change some (factorRows,o) = some p at e
    obtain rfl := Option.some.inj e
    exact ⟨coreBound,by rw [core_epsilon]; exact factor_block,ho⟩
  | append_singleton cs c ih =>
    rw [evalCmds_snoc] at e
    obtain ⟨q,t,a⟩ := Option.bind_eq_some_iff.mp e
    exact exec_sound h (ih t) a

end LogicUnity.CrossRepo.CodexCrossRoot

