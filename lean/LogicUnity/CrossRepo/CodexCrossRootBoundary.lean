import LogicUnity.CrossRepo.CodexCrossRootIncludes

/-!
# CROSS-ROOT. Exact separation from the class with derivatives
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

theorem prime_extra (h : OrdOf K P) (a : Prime P) (b : ¬ Tail.OrdG P) :
    ∃ U, P = stem++U ∧ K U := by
  induction h with
  | mixed r => exact (b (.mixed r)).elim
  | path r => exact (b (.path r)).elim
  | pure v q => exact (b (.pure v q)).elim
  | block p => exact (b (.block p)).elim
  | extra v k =>
    rcases k with k|k
    · exact (b (.extra v (.inl k))).elim
    exact k
  | times _ s d _ => exact (a.omega _ rfl s d).elim
  | back _ _ w =>
    have l := a.limit
    rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [l] at c <;> cases c
  | @add U D u v s d i j =>
    by_cases n : D = []
    · subst D; rw [show inflate U [] = U by simp [inflate,Lift]] at a b ⊢
      exact i a b
    rcases u.valid.base_len.lt_or_eq with t|t
    · exact (a.sum U D rfl n t u.valid s v.valid d).elim
    obtain rfl : U = base := (u.valid.starts.eq_of_length (by rw [←t]; rfl)).symm
    rw [inflate_base] at a b ⊢
    exact j a b

theorem derivative_free (h : DerivBlock U) : NoDel (stem++U) := by
  have a : Right BN DerivBlock :=
    ((op_base namesC).or (((RoadCrossRoot.NOrdE.op_jump nextP).or op_insert).or op_raise)).cls
  obtain ⟨f,_,s,d⟩ := a.named
  obtain ⟨i,m⟩ := Part.dom_iff_mem.mp (d _ h)
  obtain ⟨_,b,_⟩ := s _ i m
  exact b.root.free

theorem prime_idle_out (a : Prime P) (b : ¬ Tail.OrdG P) (d : ¬ NoDel P) :
    ¬ WithDerivative P := by
  rintro (g|h)
  · exact b g
  obtain ⟨U,rfl,u⟩ := prime_extra h a b
  exact d (derivative_free u)

theorem atom_in : WordBlock atomRows :=
  seed (K:=Tail.BlkG) ⟨_,.leaf (.leaf (.inl (.asm atom_asm)))⟩

theorem idle_in : WordBlock idleStart := by
  have h : Tail.Drop idleStart (RoadCrossRoot.Calc.ready atomRows) :=
    ⟨idleStart_weak.linked,idleStart_weak.valid,idleStart_weak.stable,idleStart_del,
      by decide,rfl⟩
  exact undo (diagonal atom_in (by decide)) (.inl h)

theorem cutPrime_in : WordClass cutPrime :=
  over_block (inserted idle_in (advanced atom_in (by decide)) (by decide))

theorem strict_words : ∃ P, WordClass P ∧ ¬ WithDerivative P ∧ Prime P ∧ ¬ NoDel P ∧
    HasRankRaw P (ε_ (ε_ (0:O))) ∧ ε_ (ε_ (0:O)) < height εF :=
  ⟨cutPrime,cutPrime_in,prime_idle_out cutPrime_prime cutPrime_out cutPrime_idle,
    cutPrime_prime,cutPrime_idle,cutPrime_rank.rank,testPrime_low⟩

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
