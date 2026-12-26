import LogicUnity.CrossRepo.CodexCrossRootTrace

/-!
# CROSS-ROOT. Where the unrestricted program is still needed

The exact remainder is disjoint from the entire weak word class. This
does not require deciding membership in that class.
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

open Words (WordTape)

def Top (U : Pat) : Prop := Tail.BlkG U ∨ SplitTape (stem++U) ∨ WordTape (stem++U)

theorem block_cases (s : Cls (Build Tail.BlkG) o) (g : o.1 = true)
    (v : Back.Pre o.2) (l : Raw.case (stem++o.2) = .limit) : Top o.2 := by
  cases s with
  | @mk _ ps d c =>
    have j : ∀ k, Join k o ps → Top o.2 := by
      rintro k ⟨⟨a,U⟩,⟨b,V⟩,rfl,t,rfl⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq] at t
      obtain ⟨⟨rfl,rfl⟩,t⟩ := t
      have right : WordBlock V := c (true,V) (by simp)
      obtain ⟨_,w,_⟩ := produced_low right
      exact .inr (.inl ⟨k,U,V,rfl,t,v,weak_pre w⟩)
    have bad : ∀ R, o = (false,R) → False := by rintro R rfl; cases g
    rcases d with (a|a|a)|((a|a)|a|a)|((a|a|a)|a|a|a)
    · exact .inl a.2.2
    · obtain ⟨_,_,_,_,p⟩ := a
      rcases pull_iff.mp p with y|y
      · rw [y.isDel] at l; cases l
      rw [y.isM] at l; cases l
    · obtain ⟨⟨a,U⟩,⟨b,V⟩,rfl,t,rfl⟩ := a
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at t
      obtain ⟨⟨rfl,rfl⟩,t⟩ := t
      have w := word_trace (c (false,V) (by simp)) rfl
      obtain ⟨s,z⟩ := w.at_pos (g:=slot U) (by
        have := List.length_pos_iff.mpr t
        rw [slot_eq]; omega)
      exact .inr (.inr ⟨U,putR (V,slot U),s,rfl,v,t,z⟩)
    · exact j _ a
    · exact j _ a
    · exact j _ a
    · exact j _ a
    · exact (bad _ a.2).elim
    · obtain ⟨_,_,_,e⟩ := a; exact (bad _ e).elim
    · obtain ⟨_,_,_,e⟩ := a; exact (bad _ e).elim
    · obtain ⟨_,_,_,_,e⟩ := a; exact (bad _ e).elim
    · obtain ⟨_,_,_,e⟩ := a; exact (bad _ e).elim
    obtain ⟨_,_,_,e⟩ := a; exact (bad _ e).elim

theorem bare_excludes (h : Bare P) : ¬ WordClass P := by
  intro w
  obtain ⟨U,rfl,b⟩ := prime_extra w h.1.1.1 h.1.1.2.1
  obtain ⟨_,u,_⟩ := produced_low b
  rcases block_cases b rfl (weak_pre u) h.1.1.1.limit with g|s|t
  · exact h.1.1.2.1 g.ordG
  · exact h.1.2 s
  exact h.2 t

theorem bare_iff : Bare P ↔ Prime P ∧ ¬ WordClass P ∧ ¬ SplitTape P ∧ ¬ WordTape P := by
  refine ⟨fun h => ⟨h.1.1.1,bare_excludes h,h.1.2,h.2⟩,?_⟩
  rintro ⟨p,n,s,t⟩
  exact ⟨⟨⟨p,fun g => n (of_G g),fun h => n (of_tree h)⟩,s⟩,t⟩

theorem main_iff_remaining : RoadCrossRoot.Open.MainQuestion ↔
    RoadCrossRoot.Open.Names (fun P => Prime P ∧ ¬ WordClass P ∧ ¬ SplitTape P ∧ ¬ WordTape P) := by
  have e : Bare = fun P => Prime P ∧ ¬ WordClass P ∧ ¬ SplitTape P ∧ ¬ WordTape P :=
    funext fun _ => propext bare_iff
  rw [←e]; exact main_iff_bare

theorem cone_stand_in : RoadCrossRoot.More.Finds WordClass
    GeminiCrossRootNamesBridge.InChainCone := names_iff_finds.mp names_words

theorem main_iff_stand_in : RoadCrossRoot.Open.MainQuestion ↔
    RoadCrossRoot.More.Finds Bare WordClass :=
  main_iff_bare.trans (names_iff_finds_in
    (fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w) names_words)

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
