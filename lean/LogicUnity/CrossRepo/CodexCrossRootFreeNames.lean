import LogicUnity.CrossRepo.CodexCrossRootGenerators

/-!
# CROSS-ROOT. Unconditional names with nested words and weak coefficients

The class of seeds can be any class with a sound staged naming program.
For the main application we start from every block of OrdG and take
the closure under words, arbitrary epsilon-index substitutions,
derivatives, deletions and backwards M steps. The ambient class includes
all the joint constructors.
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

namespace WeakWords

open RoadCrossRoot.NOrdE (SC Tools SL OS OkL Ob hd hd_computable nmL nmL_computable
  ok_none ok_one ok_two mk putR appH capR capR_computable lapR lapR_computable one_mem two_mem)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low)
open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

variable {K : Pat → Prop} {R S : Pat} {o : Ob} {ps : List Ob}

def pull (U : Pat) : Option Pat :=
  if Back.preB U = true then
    if U.length ≠ 0 ∧ Raw.case (stem++U) = .del then some U.dropLast else Back.next5 U
  else none

@[rcomp] theorem c_pull : Computable pull := by unfold pull; comp

theorem pull_iff : pull U = some V ↔ Tail.Drop U V ∨ OutsideFour.Back U V := by
  unfold pull
  constructor
  · intro a
    split at a
    next p =>
      have q := Back.preB_iff.mp p
      split at a
      next j => exact .inl ⟨q.linked,q.valid,q.stable,j.2,j.1,(Option.some.inj a).symm⟩
      next =>
        have f := Back.next5_iff.mp a
        exact .inr ⟨q.linked,q.valid,q.stable,f.1,f.2⟩
    next => cases a
  rintro (d|d)
  · rw [if_pos (Back.preB_iff.mpr ⟨d.linked,d.valid,d.stable⟩),
      if_pos ⟨d.step.1,d.isDel⟩,d.step.2]
  rw [if_pos (Back.preB_iff.mpr ⟨d.linked,d.valid,d.stable⟩),
    if_neg (by simp [d.isM]),Back.next5_iff.mpr ⟨d.isM,d.step⟩]

def Undo (a : Ob) (ps : List Ob) : Prop :=
  ∃ v, ps = [v] ∧ (a.1 = true ∧ v.1 = true ∧ pull a.2 = some v.2)

theorem op_undo : OpOk Sound Undo := by
  have c : Computable fun q : ℕ × Ob =>
      bif q.2.1 then (pull q.2.2).map (fun W => ((true,W) : Ob)) else none := by comp
  refine OpOk.of_same (R:=Sound) (E:=fun a v : Ob => a.1 = true ∧ v.1 = true ∧ pull a.2 = some v.2)
    c (fun _ a v b h r => ?_) fun a v h => ⟨0,?_⟩
  · obtain ⟨a,U⟩ := a
    cases a with
    | false => cases h
    | true =>
      obtain ⟨W,e,rfl⟩ := Option.map_eq_some_iff.mp
        (show (pull U).map (fun W => ((true,W) : Ob)) = some v from h)
      obtain ⟨x,w,n⟩ := r.bl
      refine .inl ⟨rfl,x,?_,n⟩
      exact (pull_iff.mp e).elim (fun u => Tail.weak_drop u w) (fun u => Tail.weak_back u w)
  obtain ⟨_,U⟩ := a
  obtain ⟨_,W⟩ := v
  obtain ⟨rfl,rfl,h⟩ := h
  simp [h]

def Build (K : Pat → Prop) (o : Ob) (ps : List Ob) : Prop :=
  ((ps = [] ∧ (o.1 = true ∧ K o.2)) ∨ Undo o ps ∨ Apply o ps) ∨
  ((Join 0 o ps ∨ Join 1 o ps) ∨ Join 2 o ps ∨ Join 3 o ps) ∨
  ((Self o ps ∨ Coef 0 o ps ∨ Coef 1 o ps) ∨ Concat o ps ∨ Close capR o ps ∨ Close lapR o ps)

abbrev Produced (K : Pat → Prop) (U : Pat) := Cls (Build K) (true,U)
abbrev Word (K : Pat → Prop) (U : Pat) := Cls (Build K) (false,U)

theorem right_build (h : Right Named K) : Right Sound (Cls (Build K)) := by
  obtain ⟨b,t⟩ := RoadCrossRoot.NOrdE.tools namesC jumpP
  exact (((right_seed h).leaf.or (op_undo.or (op_apply t))).or
    (((op_join 0).or (op_join 1) |>.or ((op_join 2).or (op_join 3))).or
      ((op_self.or ((op_coef (p:=0) (by decide)).or (op_coef (p:=1) le_rfl))).or
        (op_concat.or ((op_cap t).or (op_lap t)))))).cls

theorem right_produced (h : Right Named K) : Right Named (Produced K) := by
  obtain ⟨p,c,s,t⟩ := right_build h
  refine ⟨fun k U => (p k (true,U)).map hd,Computable.option_map
    (c.comp .fst ((Computable.const true).pair .snd)) (hd_computable.comp .snd).to₂,
    fun k U i e => ?_,fun U k => ?_⟩
  · obtain ⟨l,e',rfl⟩ := Option.map_eq_some_iff.mp e
    exact (s _ _ _ e').bl
  obtain ⟨n,e⟩ := t (true,U) k
  exact ⟨n,by simpa using e⟩

theorem right_tapes (h : Right Named K) : Right TN (OrdOf K) := by
  suffices a : Right TN fun P => ∃ U, P = stem++U ∧ K U from
    right_joint ((right_wideK.or a).mono fun _ k => k.2.imp (fun h => ⟨k.1,h⟩) id)
  obtain ⟨p,c,s,t⟩ := h
  have cond : Computable fun q : ℕ × Pat => decide (q.2 = stem ++ q.2.drop 3) := by comp
  have drop : Computable fun q : ℕ × Pat => q.2.drop 3 := by comp
  refine ⟨fun k P => bif decide (P = stem ++ P.drop 3) then p k (P.drop 3) else none,
    Computable.cond cond (c.comp .fst drop) (Computable.const none),fun k P i e => ?_,?_⟩
  · dsimp only at e
    by_cases q : P = stem ++ P.drop 3
    · rw [decide_eq_true q] at e
      obtain ⟨x,b,n⟩ := s _ _ _ e
      exact ⟨x,by rw [q]; exact b.rank,n⟩
    rw [decide_eq_false q] at e; cases e
  rintro _ ⟨U,rfl,b⟩
  obtain ⟨k,e⟩ := t U b
  exact ⟨k,by dsimp only; rw [show (stem++U).drop 3 = U from rfl,decide_eq_true rfl]; exact e⟩

abbrev WordBlock := Produced Tail.BlkG
abbrev WordClass := OrdOf WordBlock

theorem right_words : Right TN WordClass := right_tapes (right_produced right_G)
theorem names_words : RoadCrossRoot.Open.Names WordClass := right_words.names
theorem compares_words : GeminiCrossRootNamesBridge.ComparesOn WordClass :=
  (GeminiCrossRootNamesBridge.names_iff_comparesOn
    (fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w)).mp names_words

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
