import LogicUnity.CrossRepo.CodexCrossRootSplit

/-!
# CROSS-ROOT. The remaining rule may ignore every exposed layer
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

abbrev Args := ℕ × Bool × CutAddr × CutAddr

theorem result_program : ∃ f : Args → CutAddr, Computable f ∧
    ∀ k U V x y i j, fits k U V → Weak U x → Weak V y → Nm i x → Nm j y →
      Nm (f (k,decide (V = []),i,j)) (result k x y) := by
  obtain ⟨mul,pow,cm,cp,hm,hp⟩ := mulPow
  obtain ⟨eps,ce,he⟩ := arbitrary_jump
  obtain ⟨next,cn,hn⟩ := nextP
  obtain ⟨zeta,cz,hz⟩ := nextZeta
  let f : Args → CutAddr := fun p =>
    cond (decide (p.1 = 0)) (mul p.2.2) (cond (decide (p.1 = 1)) (pow p.2.2)
      (cond (decide (p.1 = 2)) (cond p.2.1 (next p.2.2.1) (eps p.2.2))
        (mul (zeta p.2.2.1,p.2.2.2))))
  refine ⟨f,?_,?_⟩
  · have d : Computable fun p : Args =>
        cond p.2.1 (next p.2.2.1) (eps p.2.2) :=
      Computable.cond (by comp) (cn.comp (by comp)) (ce.comp (by comp))
    have t : Computable fun p : Args =>
        cond (decide (p.1 = 2)) (cond p.2.1 (next p.2.2.1) (eps p.2.2))
          (mul (zeta p.2.2.1,p.2.2.2)) := by
      exact Computable.cond (by comp) d (cm.comp ((cz.comp (by comp)).pair (by comp)))
    exact Computable.cond (by comp) (cm.comp (by comp)) (Computable.cond (by comp) (cp.comp (by comp)) t)
  intro k U V x y i j l a b r s
  rcases k_cases l with rfl|rfl|rfl|rfl
  · exact hm i j x y r s
  · exact hp i j x y r s
  · change Nm (cond (decide (V = [])) (next i) (eps (i,j))) (fromAny x y)
    by_cases h : V = []
    · subst V
      rw [hasRankRaw_unique b.rank StandIns.stem_rank,decide_eq_true rfl,cond_true]
      have e : fromAny x 1 = ε_ (ix x) := by
        rw [fromAny,show (1:O) = 1+0 from (add_zero _).symm,pre_add,add_zero]
      rw [e]
      exact hn _ _ (weak_omega a (List.length_pos_iff.mpr l.2.1)) r
    · rw [decide_eq_false h,cond_false,fromAny_big (weak_omega b (List.length_pos_iff.mpr h))]
      exact he _ _ _ _ r s
  · exact hm _ _ _ _ (hz i x r) s

def unpackSplit (P : Pat) : Factors := (findSplit P).getD (0,[],[])

@[rcomp] theorem c_unpackSplit : Computable unpackSplit := by unfold unpackSplit; comp

def applySplit (f : Args → CutAddr) (c : Code) (P : Pat) : Part CutAddr :=
  let t := unpackSplit P
  (runCode c (stem++t.2.1)).bind fun i =>
    (runCode c (stem++t.2.2)).map fun j =>
      f (t.1,decide (t.2.2 = []),i,j)

theorem applySplit_part {f : Args → CutAddr} (cf : Computable f) :
    Partrec₂ (applySplit f) := by
  have a : Computable fun p : Code × Pat => stem++(unpackSplit p.2).2.1 := by comp
  have b : Computable fun p : (Code × Pat) × CutAddr => stem++(unpackSplit p.1.2).2.2 := by comp
  have d : Computable fun p : ((Code × Pat) × CutAddr) × CutAddr =>
    ((unpackSplit p.1.1.2).1,decide ((unpackSplit p.1.1.2).2.2 = []),p.1.2,p.2) := by comp
  exact (runCode_part.comp Computable.fst a).bind
    ((runCode_part.comp (Computable.fst.comp .fst) b).map (cf.comp d).to₂)

theorem split_rule : RuleOn SplitTape := by
  obtain ⟨f,c,h⟩ := result_program
  refine ⟨fun q => applySplit f q.1 q.2,applySplit_part c,?_⟩
  intro P z n s _ r _ d
  obtain ⟨⟨k,U,V⟩,a⟩ := Option.isSome_iff_exists.mp (findSplit_iff.mpr s)
  have w : SplitAt P k U V := findSplit_sound a
  obtain ⟨x,y,u,v,rfl,l,t⟩ := split_parts w r
  obtain ⟨i,m,g⟩ := d _ _ u.valid u.rank l
  obtain ⟨j,b,q⟩ := d _ _ v.valid v.rank t
  refine ⟨_,?_,h _ _ _ _ _ i j w.2.1 u v g q⟩
  simp only [applySplit,unpackSplit,a,Option.getD_some]
  exact Part.mem_bind m (Part.mem_map (fun j => f (k,decide (V = []),i,j)) b)

def Unsplit (P : Pat) : Prop := Residual P ∧ ¬ SplitTape P

theorem main_iff_unsplit_rule : RoadCrossRoot.Open.MainQuestion ↔ RuleOn Unsplit :=
  main_iff_earlier.trans
    (rule_remove (test:=fun P => (findSplit P).isSome) (by comp) (fun _ => findSplit_iff) split_rule)

theorem main_iff_unsplit : RoadCrossRoot.Open.MainQuestion ↔ RoadCrossRoot.Open.Names Unsplit :=
  ⟨fun h => h.mono fun _ _ => trivial,fun h => main_iff_unsplit_rule.mpr (rule_names h)⟩

end LogicUnity.CrossRepo.CodexCrossRoot

