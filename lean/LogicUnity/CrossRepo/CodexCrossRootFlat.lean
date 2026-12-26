import LogicUnity.CrossRepo.CodexCrossRootWeakFactors

/-!
# CROSS-ROOT. Recursion through arbitrary operands

A right operand may already have the rank of the whole. Restrict the
call tree to calls preserving rank. These calls lift both through a sum
and through every layer acting by a function of the rank. A tie of both
ordinal measures can be broken using the tape length.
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

open Back (Pre)

def Flat (Q P : Pat) : Prop := StepR rawStep Q P ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x

theorem flat_acc (r : HasRankRaw P x) : Acc Flat P := by
  have a := raw_calls_accessible r
  clear r
  induction a with
  | intro _ _ ih => exact Acc.intro _ fun _ s => ih _ s.1

open Classical in
noncomputable def flatHeight (P : Pat) : O := if h : Acc Flat P then h.rank else 0

theorem flat_height (a : Acc Flat P) : flatHeight P = a.rank := by rw [flatHeight,dif_pos a]

theorem flat_lt (f : Flat Q P) : flatHeight Q < flatHeight P := by
  obtain ⟨_,r,_⟩ := f.2
  have a := flat_acc r
  rw [flat_height a,flat_height (a.inv f)]
  exact Acc.rank_lt_of_rel a f

theorem flat_mono {R : Pat → Pat → Prop} (step :
    ∀ ⦃P Q⦄, R P Q → ∀ ⦃W⦄, Flat W Q → ∃ Z, Flat Z P ∧ R Z W)
    (h : R P Q) (r : HasRankRaw Q y) : flatHeight Q ≤ flatHeight P := by
  have a := flat_acc r
  clear r
  induction a generalizing P with
  | intro Q pred ih =>
    rw [flat_height (Acc.intro Q pred), Acc.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨W,e⟩
    obtain ⟨Z,f,w⟩ := step h e
    rw [←flat_height (pred W e)]
    exact Order.succ_le_of_lt ((ih W e w).trans_lt (flat_lt f))

theorem flat_sum (u : Valid U) (s : Stable U) (a : HasRankRaw U x) (v : Valid (base++D))
    (i : Isolated D) (b : HasRankRaw (base++D) y) :
    flatHeight (base++D) ≤ flatHeight (inflate U D) := by
  let R : Pat → Pat → Prop := fun P Q =>
    ∃ D, P = inflate U D ∧ Q = base++D ∧ Valid (base++D) ∧ Isolated D
  refine flat_mono (R:=R) ?_ ⟨D,rfl,rfl,v,i⟩ b
  rintro _ _ ⟨D,rfl,rfl,v,i⟩ W ⟨⟨m,e⟩,y,r,t⟩
  obtain ⟨Z,rfl,d,g⟩ := RawFrozenSuffixCopy.lift_call u s v i e
  have w := raw_call_valid v e
  exact ⟨_,⟨⟨m,d⟩,_,add_isolated u s v i a r,add_isolated u s w g a t⟩,Z,rfl,rfl,w,g⟩

theorem flat_layer (u : Pre U) (act : ∀ V y, Weak V y →
    HasRankRaw (stem++layer p U V) (F y)) (b : Weak V y) :
    flatHeight (stem++V) ≤ flatHeight (stem++layer p U V) := by
  let R : Pat → Pat → Prop := fun P Q =>
    ∃ V, P = stem++layer p U V ∧ Q = stem++V ∧ Pre V
  refine flat_mono (R:=R) ?_ ⟨V,rfl,rfl,weak_pre b⟩ b.rank
  rintro _ _ ⟨V,rfl,rfl,v⟩ W ⟨⟨m,e⟩,y,r,t⟩
  have k : Weak V y := ⟨v.linked,v.valid,v.stable,r⟩
  have f : ¬ First V := fun h => (lt_irrefl _) (first_strict k h e t)
  obtain ⟨Z,rfl,w,d⟩ := layer_call u v f e p
  exact ⟨_,⟨⟨m,d⟩,_,act _ _ k,act _ _ ⟨w.linked,w.valid,w.stable,t⟩⟩,Z,rfl,rfl,w⟩

/-- Lexicographic order by rank, height of the tree of ties, and length. -/
def Before (P : Pat) (x : O) (Q : Pat) (y : O) : Prop :=
  y < x ∨ (y = x ∧ (flatHeight Q < flatHeight P ∨
    (flatHeight Q = flatHeight P ∧ Q.length < P.length)))

theorem before_order (l : y ≤ x) (h : flatHeight Q ≤ flatHeight P)
    (n : Q.length < P.length) : Before P x Q y := by
  rcases l.lt_or_eq with k|k
  · exact .inl k
  exact .inr ⟨k,h.lt_or_eq.imp_right fun a => ⟨a,n⟩⟩

theorem before_call (r : HasRankRaw P x) (e : StepR rawStep Q P)
    (t : HasRankRaw Q y) : y < x ∨ (y = x ∧ flatHeight Q < flatHeight P) := by
  obtain ⟨z,a,b⟩ := rank_below_call r e
  rcases ((hasRankRaw_unique t b).trans_le a).lt_or_eq with l|l
  · exact .inl l
  exact .inr ⟨l,flat_lt ⟨e,x,r,l ▸ t⟩⟩

theorem flat_reach (h : Reaches P Q) (r : HasRankRaw P x) (t : HasRankRaw Q x) :
    flatHeight Q ≤ flatHeight P := by
  induction h with
  | refl => exact le_rfl
  | tail w e ih =>
    obtain ⟨z,a,b⟩ := rank_below_call r e
    obtain ⟨y,l,k⟩ := reach_rank w b
    obtain rfl := le_antisymm a ((hasRankRaw_unique t k).trans_le l)
    exact (ih b).trans (flat_lt ⟨e,_,r,b⟩).le

theorem before_below (r : HasRankRaw P x) (h : Below P Q) (t : HasRankRaw Q y) :
    Before P x Q y := by
  obtain ⟨W,m,e,w⟩ := h
  obtain ⟨z,a,b⟩ := rank_below_call r ⟨m,e⟩
  obtain ⟨u,l,k⟩ := reach_rank w b
  have j := (hasRankRaw_unique t k).trans_le l
  rcases (j.trans a).lt_or_eq with v|v
  · exact .inl v
  subst y
  obtain rfl := le_antisymm a j
  exact .inr ⟨rfl,.inl ((flat_reach w b t).trans_lt (flat_lt ⟨⟨m,e⟩,_,r,b⟩))⟩

theorem Before.le (h : Before P x Q y) : y ≤ x := h.elim LT.lt.le (fun k => k.1.le)

theorem before_induction {C : Pat → O → Prop}
    (step : ∀ P x, Valid P → HasRankRaw P x →
      (∀ Q y, Valid Q → HasRankRaw Q y → Before P x Q y → C Q y) → C P x)
    (v : Valid P) (r : HasRankRaw P x) : C P x := by
  suffices main : ∀ x d n P, flatHeight P = d → P.length = n → Valid P →
      HasRankRaw P x → C P x from main _ _ _ _ rfl rfl v r
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ix =>
  intro d
  induction d using WellFoundedLT.induction with
  | ind d id =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n inn =>
  rintro P rfl rfl v r
  apply step P _ v r
  rintro Q y u t (l|⟨rfl,l|⟨e,l⟩⟩)
  · exact ix _ l _ _ _ rfl rfl u t
  · exact id _ l _ _ rfl rfl u t
  · exact inn _ l _ e rfl u t

end LogicUnity.CrossRepo.CodexCrossRoot

