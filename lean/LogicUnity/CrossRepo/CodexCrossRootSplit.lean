import LogicUnity.CrossRepo.CodexCrossRootRule

/-!
# CROSS-ROOT. Removing arbitrary products, powers, epsilon digit
substitutions and derivative prefixes

The operands need not be in any named class. Both may have idle rows.
All rank and termination facts about the operands are recovered from
the hypotheses on the whole tape and the finite syntax tests.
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
open RoadCrossRoot.Compose.Tm (unlayer lay_parts lay_len)

def front (k : ℕ) (U : Pat) : Pat :=
  if k = 2 then Product.advance U else if k = 3 then raise U else U

def pivot (k : ℕ) (U : Pat) : ℕ := if k = 2 then slot U-3 else if k = 3 then 0 else k

def assembly (k : ℕ) (U V : Pat) : Pat := layer (pivot k U) (front k U) V

def rear (k i : ℕ) (W : Pat) : Pat :=
  let b := front k (W.take i)
  unlayer (pivot k (W.take i)) b.length (W.drop b.length)

def fits (k : ℕ) (U V : Pat) : Prop := k ≤ 3 ∧ U ≠ [] ∧ (V ≠ [] ∨ 2 ≤ k)
instance (k : ℕ) (U V : Pat) : Decidable (fits k U V) := by unfold fits; infer_instance

def SplitAt (P : Pat) (k : ℕ) (U V : Pat) : Prop :=
  P = stem++assembly k U V ∧ fits k U V ∧ Pre (assembly k U V) ∧ Pre V

def SplitTape (P : Pat) : Prop := ∃ k U V, SplitAt P k U V

@[rcomp] theorem c_front : Computable fun p : ℕ × Pat => front p.1 p.2 := by unfold front; comp
@[rcomp] theorem c_pivot : Computable fun p : ℕ × Pat => pivot p.1 p.2 := by unfold pivot; comp
@[rcomp] theorem c_assembly : Computable fun p : ℕ × Pat × Pat => assembly p.1 p.2.1 p.2.2 := by
  unfold assembly; comp
@[rcomp] theorem c_rear : Computable fun p : ℕ × ℕ × Pat => rear p.1 p.2.1 p.2.2 := by
  unfold rear; comp
@[rcomp] theorem c_fits : Computable fun p : ℕ × Pat × Pat => decide (fits p.1 p.2.1 p.2.2) := by
  unfold fits; comp

theorem k_cases (h : fits k U V) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have := h.1
  omega

theorem assembly_eps (U V : Pat) : assembly 2 U V = substitute U V := by
  rw [substitute,place_at,←advance_step]
  rfl

theorem front_prefix (k : ℕ) (U : Pat) : U <+: front k U := by
  unfold front
  split
  · rw [advance_step]; exact List.prefix_append ..
  split
  · exact List.prefix_append ..
  · exact List.prefix_rfl

theorem assembly_prefix (k : ℕ) (U V : Pat) : U <+: assembly k U V :=
  (front_prefix k U).trans (List.prefix_append ..)

theorem assembly_parts (k : ℕ) (U V : Pat) :
    (assembly k U V).take U.length = U ∧ rear k U.length (assembly k U V) = V := by
  have a : (assembly k U V).take U.length = U := by
    obtain ⟨D,d⟩ := assembly_prefix k U V
    rw [←d,List.take_left]
  refine ⟨a,?_⟩
  unfold rear
  rw [a]
  exact (lay_parts (pivot k U) (front k U) V).2

theorem assembly_lengths (h : fits k U V) :
    U.length < (assembly k U V).length ∧ V.length < (assembly k U V).length := by
  have p := List.length_pos_iff.mpr h.2.1
  have t := (front_prefix k U).length_le
  rw [assembly,RoadCrossRoot.Compose.Tm.lay_len]
  refine ⟨?_,by omega⟩
  rcases h.2.2 with l|l
  · have := List.length_pos_iff.mpr l
    omega
  rcases (show k = 2 ∨ k = 3 by have := h.1; omega) with rfl|rfl
  · simp [front,advance_step,epsStep]; omega
  · simp [front,raise,upgrade_len,epsStep]; omega

noncomputable def result (k : ℕ) (x y : O) : O :=
  if k = 0 then x*y else if k = 1 then x^y else if k = 2 then fromAny x y
    else nextOf zet x * y

theorem assembly_rank (u : Weak U x) (l : U ≠ []) (a : k ≤ 3) (v : Weak V y) :
    Weak (assembly k U V) (result k x y) := by
  have n := List.length_pos_iff.mpr l
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · change Weak (layer 0 U V) (x*y)
    rw [layer_mul]; exact u.mul v
  · exact u.opow (one_lt_omega0.trans_le (weak_omega u n)) n v
  · rw [assembly_eps]
    have h := (weak_fromAny x).index v (U:=U) (a:=0) (by rwa [fromAny_zero]) n
    rw [zero_add] at h
    exact h
  · change Weak (layer 0 (raise U) V) (nextOf zet x * y)
    rw [layer_mul]; exact (weak_raise u n).mul v

theorem right_le_result (a : k ≤ 3) (l : ω ≤ x) (y : O) : y ≤ result k x y := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · exact (isNormal_mul_right (omega0_pos.trans_le l)).strictMono.le_apply
  · exact right_le_opow _ (one_lt_omega0.trans_le l)
  · exact (fromAny_adv x).normal.strictMono.le_apply
  · have z := (next_spec (show Order.IsNormal zet from isNormal_deriv εF) x).1.1
    exact (isNormal_mul_right ((omega0_pos.trans_le l).trans z)).strictMono.le_apply

theorem split_parts (s : SplitAt P k U V) (r : HasRankRaw P z) :
    ∃ x y, Weak U x ∧ Weak V y ∧ z = result k x y ∧ Before P z (stem++U) x ∧
      Before P z (stem++V) y := by
  obtain ⟨rfl,h,w,v⟩ := s
  have n := assembly_lengths h
  have j : Pre (front k U) := pre_left w
  obtain ⟨y,t⟩ := layer_right_ranked (p:=pivot k U) j v ⟨_,r⟩
  have b : Weak V y := ⟨v.linked,v.valid,v.stable,t⟩
  have left : ∃ x, Weak U x ∧ Before (stem++assembly k U V) z (stem++U) x := by
    obtain ⟨D,d⟩ := assembly_prefix k U V
    rw [←d] at w r n ⊢
    have ne : D ≠ [] := by rintro rfl; simp at n
    have p := pre_prefix w ⟨_,r⟩ ne
    obtain ⟨_,_,e,g⟩ := p
    obtain ⟨x,_,u⟩ := reach_rank (g.tail ⟨_,e⟩) r
    have q := pre_left w
    exact ⟨_,⟨q.linked,q.valid,q.stable,u⟩,before_below r ⟨_,_,e,g⟩ u⟩
  obtain ⟨x,u,l⟩ := left
  have e := hasRankRaw_unique r (assembly_rank u h.2.1 h.1 b).rank
  refine ⟨x,y,u,b,e,l,before_order ?_ ?_ (by simp only [List.length_append]; omega)⟩
  · exact (right_le_result h.1 (weak_omega u (List.length_pos_iff.mpr h.2.1)) y).trans_eq e.symm
  exact flat_layer (p:=pivot k U) (F:=result k x) j
    (fun _ _ w => (assembly_rank u h.2.1 h.1 w).rank) b


abbrev Factors := ℕ × Pat × Pat

def factor (P : Pat) (n : ℕ) : Factors :=
  let k := n%4
  let i := n/4
  let W := P.drop 3
  (k,W.take i,rear k i W)

def goodSplit (P : Pat) (q : Factors) : Bool :=
  decide (P = stem++assembly q.1 q.2.1 q.2.2 ∧ fits q.1 q.2.1 q.2.2) &&
  Back.preB (assembly q.1 q.2.1 q.2.2) && Back.preB q.2.2

def findSplit (P : Pat) : Option Factors :=
  ((List.range (4*P.length)).map (factor P)).find? (goodSplit P)

@[rcomp] theorem c_factor : Computable fun q : Pat × ℕ => factor q.1 q.2 := by
  unfold factor; comp

@[rcomp] theorem c_goodSplit : Computable fun q : Pat × Factors => goodSplit q.1 q.2 := by
  unfold goodSplit; comp

@[rcomp] theorem c_findSplit : Computable findSplit := by unfold findSplit; comp

theorem goodSplit_iff : goodSplit P (k,U,V) = true ↔ SplitAt P k U V := by
  simp [goodSplit,SplitAt,Back.preB_iff,and_assoc]

theorem findSplit_sound {q : Factors} (h : findSplit P = some q) : SplitAt P q.1 q.2.1 q.2.2 :=
  goodSplit_iff.mp (List.find?_some h)

theorem findSplit_iff : (findSplit P).isSome = true ↔ SplitTape P := by
  constructor
  · intro h
    obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,_,findSplit_sound h⟩
  · rintro ⟨k,U,V,s⟩
    suffices h : (k,U,V) ∈ (List.range (4*P.length)).map (factor P) by
      cases e : findSplit P with
      | none => exact absurd (goodSplit_iff.mpr s) (List.find?_eq_none.mp e _ h)
      | some => rfl
    have l := (assembly_lengths s.2.1).1
    have f := s.2.1.1
    refine List.mem_map.mpr ⟨4*U.length+k,List.mem_range.mpr ?_,?_⟩
    · rw [s.1,List.length_append]; omega
    have a : (4*U.length+k)%4 = k := by omega
    have b : (4*U.length+k)/4 = U.length := by omega
    have d : P.drop 3 = assembly k U V := by rw [s.1]; rfl
    obtain ⟨p,r⟩ := assembly_parts k U V
    simp only [factor,a,b,d,p,r]

end LogicUnity.CrossRepo.CodexCrossRoot

