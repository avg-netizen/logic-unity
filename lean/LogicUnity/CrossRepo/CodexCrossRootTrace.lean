import LogicUnity.CrossRepo.CodexCrossRootBoundary

/-!
# CROSS-ROOT. All generated words can be parsed

A generated word is stored at place 5. At any position after the stem
and the first link it has a script for the earlier-tape rule.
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

open Words (ReadsW)

def Trace (R : Pat) : Prop :=
  ∃ T F, Tail.WL 5 T F ∧ T 5 = R ∧ ∀ g, 4 < g → ∃ s, ReadsW g (T g) s

theorem Trace.self : Trace [stub 5] :=
  ⟨_,_,Tail.WL.stub,rfl,fun g _ => ⟨_,.self g⟩⟩

theorem Trace.coef (h : p ≤ 1) (w : WordBlock U) (u : U ≠ []) :
    Trace (relabel p 1 U) := by
  obtain ⟨x,b,_⟩ := produced_low w
  have l := List.length_pos_iff.mpr u
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact ⟨_,_,Tail.WL.mul b l,rfl,fun g _ => ⟨_,.coef g _ h (weak_pre b) u⟩⟩
  exact ⟨_,_,Tail.WL.pow b l,rfl,fun g _ => ⟨_,.coef g _ h (weak_pre b) u⟩⟩

theorem Trace.concat (a : Trace U) (b : Trace V) : Trace (U++putR (V,5+U.length)) := by
  obtain ⟨T,F,t,rfl,d⟩ := a
  obtain ⟨S,G,u,rfl,e⟩ := b
  refine ⟨_,_,t.cat u,?_,fun g h => ?_⟩
  · unfold OutsideFour.cat
    rw [place u (show 4 < 5+(T 5).length by omega)]
  obtain ⟨_,p⟩ := d g h
  obtain ⟨_,q⟩ := e (g+(T g).length) (by omega)
  exact ⟨_,p.cat q⟩

theorem Trace.cap (a : Trace U) : Trace (capR U) := by
  obtain ⟨T,F,t,rfl,d⟩ := a
  refine ⟨_,_,t.cap,rfl,fun g h => ?_⟩
  obtain ⟨_,p⟩ := d g h
  exact ⟨_,p.cap⟩

theorem Trace.lap (a : Trace U) : Trace (lapR U) := by
  obtain ⟨T,F,t,rfl,d⟩ := a
  refine ⟨_,_,t.lap,rfl,fun g h => ?_⟩
  obtain ⟨_,p⟩ := d g h
  exact ⟨_,p.lap⟩

theorem Trace.at_pos {g : ℕ} (a : Trace U) (l : 4 < g) :
    ∃ s, ReadsW g (putR (U,g)) s := by
  obtain ⟨T,F,t,rfl,d⟩ := a
  rw [←place t l]
  exact d g l

theorem word_trace (u : Cls (Build Tail.BlkG) o) (f : o.1 = false) : Trace o.2 := by
  induction u with
  | @mk o ps d c ih =>
    have j : ∀ k, Join k o ps → False := by
      rintro k ⟨_,_,_,_,rfl⟩
      cases f
    have k : ∀ p, p ≤ 1 → Coef p o ps → Trace o.2 := by
      rintro p h ⟨⟨a,V⟩,rfl,g,rfl⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq] at g
      obtain ⟨rfl,v⟩ := g
      exact .coef h (c _ List.mem_cons_self) v
    rcases d with (a|a|a)|((a|a)|a|a)|((a|a|a)|a|a|a)
    · have e := a.2.1; rw [f] at e; cases e
    · obtain ⟨_,_,e,_⟩ := a; rw [f] at e; cases e
    · obtain ⟨_,_,_,_,rfl⟩ := a; cases f
    · exact (j _ a).elim
    · exact (j _ a).elim
    · exact (j _ a).elim
    · exact (j _ a).elim
    · obtain ⟨_,rfl⟩ := a; exact .self
    · exact k 0 (by decide) a
    · exact k 1 le_rfl a
    · obtain ⟨p,q,rfl,t,rfl⟩ := a
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at t
      exact (ih p (by simp) t.1).concat (ih q (by simp) t.2)
    · obtain ⟨p,rfl,t,rfl⟩ := a
      exact (ih p (by simp) (by simpa using t)).cap
    obtain ⟨p,rfl,t,rfl⟩ := a
    exact (ih p (by simp) (by simpa using t)).lap

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
