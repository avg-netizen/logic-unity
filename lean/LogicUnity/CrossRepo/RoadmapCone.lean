import LogicUnity.CrossRepo.BOReactivatedPointer
import LogicUnity.CrossRepo.BOLiteralRankAlternatives
import LogicUnity.CrossRepo.RankLowerBounds
import LogicUnity.CrossRepo.BOCalibrationEndpoint

/-! Two tests for a proposed rank interpretation. -/
namespace LogicUnity.CrossRepo.RoadmapCone
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawStableFrontier
open RawReplicaSweep RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure
open BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal

abbrev O := Ordinal.{0}
structure Block (D : Pat) (a : O) : Prop where
  pos : 0 < D.length
  ok : Valid (base ++ D)
  st : Stable (base ++ D)
  iso : Isolated D
  rank : HasRankRaw (base ++ D) a

variable {D : Pat} {a : O}

def wrap (D : Pat) := D ++ [nodeRow 3 ((base++D).length+1)]

theorem Block.wraps (h : Block D a) : Block (wrap D) (a*ω) := by
  have hp := h.pos
  have hj : 3 < (base++D).length+1 := by simp [base]; omega
  have e : base ++ wrap D = omegaPointer D := by simp [wrap,omegaPointer]
  refine ⟨by simp [wrap],?_,?_,?_,e.symm ▸ omega_pointer_rank hp h.ok h.st h.iso h.rank⟩
  · rw [e]
    exact valid_snoc h.ok (RankLowerBounds.rowAt_nodeRow hj.le (.inr ⟨le_rfl,hj⟩))
  · rw [e]
    exact stable_append_unsuitable h.st (by simp [nodeRow,suitable])
  · apply isolated_append h.iso
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .node (z:=[3,(base++D).length+1,(base++D).length+2]) rfl (by simp [High,base])

theorem Block.reps (h : Block D a) {k : ℕ} (hk : 0 < k) :
    Block (copies 3 D k) (a*(k:O)) := by
  obtain ⟨v,s,r⟩ := repeated_isolated h.ok h.st h.iso h.rank k
  refine ⟨by rw [copies_len]; exact Nat.mul_pos h.pos hk,v,s,?_,r⟩
  clear v s r hk
  induction k with
  | zero => simp [Isolated,RawTransientClosure.copies]
  | succ k ih =>
    rw [RawTransientClosure.copies]
    apply isolated_append ih
    intro r hr
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hr
    exact BOReactivatedPointer.shell_shift (h.iso _ m) le_rfl

theorem Block.children (h : Block D a) (m : ℕ) :
    ∃ Q, E (base ++ wrap D) m = some Q ∧ HasRankRaw Q (a*((2^m : ℕ):O)) := by
  have bd := valid_suffix_bounds h.ok rfl (show base.length+1=3 by decide)
  refine ⟨_,?_,(repeated_isolated h.ok h.st h.iso h.rank (2^m)).2.2⟩
  simpa only [wrap,←List.append_assoc,layout_copies 3 D h.pos bd] using
    (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl h.pos bd ((base++D).length+1) m)

theorem gainBlock : Block gainBody ν := by
  refine ⟨by decide,valid_iff_syntax.mpr (by decide),?_,body_isolated,?_⟩
  · rw [body_eq,BOGainLimit.gainLimit]
    exact stable_append_unsuitable (BOGainLimit.compact_stable 1) (by decide)
  · rw [body_eq]; exact compact_rank

theorem aboveBO (n : ℕ) : Block (wrap^[n] gainBody) (ν*ω^(n:O)) := by
  induction n with
  | zero => simpa using gainBlock
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,opow_add_one,←mul_assoc]
    exact ih.wraps

theorem oneBlock : Block [nodeRow 0 3] 1 := by
  refine ⟨by decide,valid_iff_syntax.mpr (by decide),stable_of_local (by decide),?_,?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .root (z:=[3,4]) rfl (by simp [High])
  · simpa only [zero_add] using HasRankRaw.succ (p:=base++[nodeRow 0 3]) (α:=0) (by decide) (.zero (by decide))

def fan (n : ℕ) := base ++ wrap (copies 3 [nodeRow 0 3] (n+1))
theorem fan_spec (n : ℕ) : Valid (fan n) ∧ Stable (fan n) ∧ HasRankRaw (fan n) ω ∧
    ∀ m : ℕ, ∃ Q, E (fan n) m = some Q ∧ HasRankRaw Q (((n+1)*2^m : ℕ):O) := by
  have h := oneBlock.reps (Nat.succ_pos n)
  rw [one_mul] at h
  have k := h.wraps
  rw [natCast_mul_omega0 (Nat.succ_pos n)] at k
  exact ⟨k.ok,k.st,k.rank,fun m => by simpa only [fan,Ordinal.natCast_mul,Nat.succ_eq_add_one] using h.children m⟩

/-- Any exact readout of even the first positive child's rank needs
infinitely many states on rank omega. -/
theorem tag_injective {T : Type*} (tag : Pat → T) (readout : T → O)
    (correct : ∀ P Q b, Valid P → Stable P → HasRankRaw P ω →
      E P 1 = some Q → HasRankRaw Q b → readout (tag P) = b) :
    Function.Injective (tag ∘ fan) := by
  have val (n : ℕ) : readout ((tag ∘ fan) n) = (((n+1)*2^1 : ℕ):O) := by
    obtain ⟨v,s,r,c⟩ := fan_spec n
    obtain ⟨Q,e,b⟩ := c 1
    exact correct _ _ _ v s r e b
  intro i j he
  have eq := (val i).symm.trans ((congrArg readout he).trans (val j))
  have en : (i+1)*2^1 = (j+1)*2^1 := by exact_mod_cast eq
  omega

theorem strictly_above_BO : ∃ P, Valid P ∧ Stable P ∧ ∃ b, HasRankRaw P b ∧ ν < b := by
  have h := gainBlock.wraps
  have pos : 0 < ν := (BOCutSeries.gain_positive 0).trans
    (BOGainMultiplication.gain_strict_below_compact_limit 0)
  have lt := (Ordinal.isNormal_mul_right pos).strictMono
    (show (1:O) < ω by simp)
  rw [mul_one] at lt
  exact ⟨_,h.ok,h.st,_,h.rank,lt⟩

open LogicUnity.Lanes.AstraA RawLiteralReach RawRankCutCertificates

/-- Paths include rank-neutral calls, but the initial positive expansion
    excludes the endpoint. -/
theorem cone_iff (x : O) :
    (∃ m P Q, E Named.bo (m+1) = some P ∧ Reaches P Q ∧
      Valid Q ∧ Stable Q ∧ HasRankRaw Q x) ↔ x < ν := by
  constructor
  · rintro ⟨m,P,Q,e,p,_,_,r⟩
    exact ((BOStageMatchedRanks.exact_child_spectrum m e x).mp
      ⟨Q,p,r⟩).trans_lt (BOGainMultiplication.gain_strict_below_compact_limit _)
  · exact BOCalibrationEndpoint.literal_below_compact_limit

theorem lower {P : Pat} {b : O} (v : Valid P) (s : Stable P) (r : HasRankRaw P a) (le : b ≤ a) :
    ∃ Q, Valid Q ∧ Stable Q ∧ HasRankRaw Q b := by
  obtain ⟨Q,p,h⟩ := realize_of_le_rank r le
  suffices t : Valid Q ∧ Stable Q from ⟨Q,t.1,t.2,h⟩
  clear h r
  induction p with
  | refl => exact ⟨v,s⟩
  | tail _ e ih =>
    obtain ⟨m,call⟩ := e
    exact ih (raw_call_valid v call) (raw_stable v s ⟨m,call⟩)

/-- Even if tied ranks are freely split, strict comparisons force every
    ordinal readout to dominate the actual rank. -/
theorem dominates (f : Pat → O)
    (mono : ∀ P Q x y, Valid P → Stable P → HasRankRaw P x →
      Valid Q → Stable Q → HasRankRaw Q y → x < y → f P < f Q)
    (x : O) : ∀ P, Valid P → Stable P → HasRankRaw P x → x ≤ f P := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro P v s r
    apply le_of_forall_lt
    intro y hy
    obtain ⟨Q,w,t,u⟩ := lower v s r hy.le
    exact (ih y hy Q w t u).trans_lt (mono Q P y x w t u v s r hy)

theorem required_room (f : Pat → O)
    (mono : ∀ P Q x y, Valid P → Stable P → HasRankRaw P x →
      Valid Q → Stable Q → HasRankRaw Q y → x < y → f P < f Q) (n : ℕ) :
    ν*ω^(n:O) ≤ f (base ++ wrap^[n] gainBody) :=
  dominates f mono _ _ (aboveBO n).ok (aboveBO n).st (aboveBO n).rank

end LogicUnity.CrossRepo.RoadmapCone
#print axioms LogicUnity.CrossRepo.RoadmapCone.cone_iff
#print axioms LogicUnity.CrossRepo.RoadmapCone.required_room
#print axioms LogicUnity.CrossRepo.RoadmapCone.aboveBO
#print axioms LogicUnity.CrossRepo.RoadmapCone.fan_spec
#print axioms LogicUnity.CrossRepo.RoadmapCone.tag_injective
#print axioms LogicUnity.CrossRepo.RoadmapCone.strictly_above_BO
