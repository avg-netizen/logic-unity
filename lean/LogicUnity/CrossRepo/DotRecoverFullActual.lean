import LogicUnity.CrossRepo.DotRecoverFullPowers
import LogicUnity.CrossRepo.DotRecoverFullTransfer
import LogicUnity.CrossRepo.RoadRecoverPattern
import LogicUnity.CrossRepo.JointPinsRankLaws
import LogicUnity.CrossRepo.JointPinsRankCofinal
import LogicUnity.CrossRepo.JointPinsWellorderDemandBarrier
import LogicUnity.CrossRepo.DotRecoverFullFresh
import LogicUnity.CrossRepo.JointPinsWellorderWindowInitial
import LogicUnity.CrossRepo.JointPinsWellorderPieceObject
import LogicUnity.CrossRepo.DotRecoverFullFreshCountable
import Mathlib.Data.Nat.Pairing
import LogicUnity.CrossRepo.RoadRecoverRank
import LogicUnity.CrossRepo.JointPinsWellorderPieceRangeAll
import Mathlib.Data.Finset.Sort
import LogicUnity.CrossRepo.JointPinsWellorderPieceMemberMap
import LogicUnity.CrossRepo.JointPinsRankSmall
import LogicUnity.CrossRepo.DotRecoverFullStencil
import LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal
import LogicUnity.CrossRepo.JointPinsWellorderPieceCompress
import LogicUnity.CrossRepo.DotRecoverFullDigits
import LogicUnity.CrossRepo.JointPinsWellorderCoreTimes
import LogicUnity.CrossRepo.JointPinsWellorderWindowLeftAction

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.DotRecoverFullAdjacent
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open Bounds Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open scoped Classical
universe u

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "D" => uWord Alg z
local notation "O" => Set.Iio o

/-- Fixed first i positions and one position moving through the
natural-number tail. No assumptions on the ordinal label. -/
def frame (i t : ℕ) : Finset ℕ := insert (i+t) (Finset.range i)

theorem frame_fresh (i t : ℕ) : i+t∉Finset.range i := by simp <;> omega
theorem frame_card (i t : ℕ) : (frame i t).card=i+1 := by
  rw [frame,Finset.card_insert_of_notMem (frame_fresh i t),Finset.card_range]

theorem base_pos (i t : ℕ) : pos (Finset.range i) (i+t)=i := by
  unfold pos
  have E : (Finset.range i).filter (· < i+t)=Finset.range i := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [E,Finset.card_range]

theorem frame_pos_next (i t : ℕ) :
    pos (frame i t) (i+(t+1))=i+1 := by
  unfold frame
  rw [pos_right (frame_fresh i t) (by omega),base_pos]

theorem frame_pos_prev (i t : ℕ) :
    pos (frame i (t+1)) (i+t)=i := by
  unfold frame
  rw [pos_left (by omega),base_pos]

theorem fixed_width_few (i t : ℕ) (x : O) :
    Few z (fun _ : ℕ=>zeroAt z) (i+1) ((ordinals z ℕ).put (frame i t) x) := by
  intro F H
  have Sub : F⊆frame i t := by
    intro c M
    by_contra N
    have E := need_outside z x N
    exact (H c M).ne E.symm
  exact (Finset.card_le_card Sub).trans_eq (frame_card i t)

/-- A negative adjacent comparison forces an infinite descending
sequence of literal ordinal labels in one fixed bounded-support
fragment. The existing few_order theorem forbids that fragment
from being ill-founded. This settles the direction of adjacent
omission comparisons on ALL arbitrary ordinal points. -/
theorem adjacent_nonnegative (i : ℕ) (x : O) :
    (Alg).act (D (i+1)) x≤(Alg).act (D i) x := by
  by_contra! N
  let f (t : ℕ) : {a : Height z ℕ // Few z (fun _ : ℕ=>zeroAt z) (i+1) a} :=
    ⟨(ordinals z ℕ).put (frame i t) x,fixed_width_few z i t x⟩
  have Desc (t : ℕ) : f (t+1)<f t := by
    let a := i+t
    let b := i+(t+1)
    have Ha : a∉frame i (t+1) := by
      simp only [frame,Finset.mem_insert,Finset.mem_range,not_or]
      omega
    have Hb : b∉frame i t := by
      simp only [frame,Finset.mem_insert,Finset.mem_range,not_or]
      omega
    have E := Stages.jump_put (heights z) Ha x
    have G := Stages.jump_put (heights z) Hb x
    rw [show pos (frame i (t+1)) a=i from frame_pos_prev i t] at E
    rw [show pos (frame i t) b=i+1 from frame_pos_next i t] at G
    have Same : insert a (frame i (t+1))=insert b (frame i t) :=
      Finset.insert_comm ..
    rw [Same] at E
    change (ordinals z ℕ).put (frame i (t+1)) x < (ordinals z ℕ).put (frame i t) x
    rw [←E,←G,put_lt]
    exact N
  exact (wellFounded_iff_isEmpty_descending_chain.mp (few_order z (fun _ : ℕ=>zeroAt z) (i+1)).wf).false ⟨f,Desc⟩

/-- In particular self-application of ANY actual mover always
moves an ordinal no further than the original map does. -/
theorem self_app_nonnegative (x : O) :
    (Alg).act ((Alg).app z z) x≤(Alg).act z x :=
  adjacent_nonnegative z 0 x

#print axioms fixed_width_few
#print axioms adjacent_nonnegative
#print axioms self_app_nonnegative
end LogicUnity.CrossRepo.DotRecoverFullAdjacent



namespace LogicUnity.CrossRepo.DotRecoverFullSupports
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RoadRecover
open DotRecoverFullFresh

universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "κ" => kappa Alg z
local notation "D" => uWord Alg z
local notation "U" => fun i=>EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
local notation "O" => Set.Iio o

noncomputable def bounded (n : ℕ) (i : Fin (n+1))
    (x : Set.Iio (κ n).val) : Set.Iio (κ (n+1)).val := by
  let y : O := ⟨x.val,(show x.val<(κ n).val from x.prop).trans (κ n).prop⟩
  refine ⟨(U i.val y).val,?_⟩
  have E : (Alg).act (D i.val) (κ n)=κ (n+1) := by
    rw [orbit_shift (E:=Alg) z i.val n,if_neg (by omega : ¬ n < i.val)]
  change (Alg).act (D i.val) y<κ (n+1)
  rw [←E]
  exact (Alg).act_strictMono (D i.val) x.prop

theorem bounded_value (n : ℕ) (i : Fin (n+1)) (x : Set.Iio (κ n).val) :
    (bounded z n i x).val=(U i.val ⟨x.val,(show x.val<(κ n).val from x.prop).trans (κ n).prop⟩).val := rfl

/-- The adjacent omissions have exactly the literal ordinal range as
their equalizer. The object equalizer is already known; transitivity
of the rank hierarchy lets us detect a level preimage as a level. -/
theorem adjacent_eq_range (i : ℕ) (x : O) :
    U i x=U (i+1) x ↔ x∈Set.range (U i) := by
  constructor
  · intro E
    have R : (D i).val.val (levels o x)=(D (i+1)).val.val (levels o x) := by
      change (D i).val.val ((horizon ho).point x)=(D (i+1)).val.val ((horizon ho).point x)
      rw [←point_index,←point_index]
      exact congrArg (levels o) E
    obtain ⟨a,H⟩ := (object_equalizer z i (levels o x)).mp R
    have V : belongs (hierarchy o) ((D i).val.val a) := by
      change (D i).val.val a=levels o x at H
      rw [H]
      exact in_hierarchy.mpr ⟨x,rfl⟩
    have V' : belongs (hierarchy o) a :=
      (Strong.form (D i).prop (Form.hold () (0:Fin 1)) ![a]).mpr V
    obtain ⟨y,rfl⟩ := in_hierarchy.mp V'
    change (D i).val.val ((horizon ho).point y)=levels o x at H
    rw [←point_index] at H
    exact ⟨y,(levels o).injective H⟩
  · rintro ⟨y,rfl⟩
    have R := (object_equalizer z i (levels o (U i y))).mpr
      ⟨levels o y,(point_index (D i).val y).symm⟩
    change (D i).val.val ((horizon ho).point (U i y)) =
      (D (i+1)).val.val ((horizon ho).point (U i y)) at R
    rw [←point_index,←point_index] at R
    exact (levels o).injective R

/-- Every finite critical interval has cofinally many points
with all possible preceding positions essential. The statement
is about literal actual ordinal actions, not formal names. -/
theorem fresh_all (n : ℕ) (c : O) (H : c<κ (n+1)) :
    ∃ x : O,c<x ∧ x<κ (n+1) ∧ ∀ i≤n,U i x≠U (i+1) x := by
  have A0 : ω≤(κ n).val := (omega_kappa z n).le
  have B0 := kappa_initial z (n+1)
  have B1 : IsSuccPrelimit (κ (n+1)).val := by
    rw [←crit_uWord]
    exact Strong.prelimit (D (n+1)).prop
  obtain ⟨x,L,F⟩ := fresh_cofinal A0 B0 B1 (kappa_lt_succ Alg z n) (n+1)
    (bounded z n) ⟨c.val,H⟩
  let y : O := ⟨x.val,(show x.val<(κ (n+1)).val from x.prop).trans (κ (n+1)).prop⟩
  refine ⟨y,L,x.prop,?_⟩
  intro i I E
  obtain ⟨w,W⟩ := (adjacent_eq_range z i y).mp E
  have K : (Alg).act (D i) (κ n)=κ (n+1) := by rw [orbit_shift (E:=Alg) z i n,if_neg (by omega)]
  change (Alg).act (D i) w=y at W
  have T : w<κ n := ((Alg).act_strictMono (D i)).lt_iff_lt.mp (by rw [W,K];exact x.prop)
  let j : Fin (n+1) := ⟨i,by omega⟩
  apply F j
  refine ⟨⟨w.val,T⟩,Subtype.ext ?_⟩
  exact congrArg (fun r : O=>r.val) W

/-- All the infinitely many later adjacent omissions act identically
on such a point, while each of the first n+1 is nontrivial in the
equalizer test. Hence the exact support spectrum can be arbitrarily
large in every mover, not merely in a selected example. -/
theorem full_support (n : ℕ) :
    ∃ x : O,x<κ (n+1) ∧ ∀ i, U i x≠U (i+1) x ↔ i≤n := by
  obtain ⟨x,_,X,F⟩ := fresh_all z n (κ n) (kappa_lt_succ Alg z n)
  refine ⟨x,X,fun i=>⟨?_,F i⟩⟩
  intro E
  by_contra! L
  have A1 : x<(Alg).crit (D i) := by rw [crit_uWord];exact X.trans_le ((kappa_strictMono Alg z).monotone (by omega))
  have A2 : x<(Alg).crit (D (i+1)) := by rw [crit_uWord];exact X.trans_le ((kappa_strictMono Alg z).monotone (by omega))
  exact E (((Alg).crit_fix _ _ A1).trans ((Alg).crit_fix _ _ A2).symm)

#print axioms adjacent_eq_range
#print axioms fresh_all
#print axioms full_support
end LogicUnity.CrossRepo.DotRecoverFullSupports


namespace LogicUnity.CrossRepo.DotRecoverFullGeneric
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RoadRecover
open RealizeAbstractTables DotRecoverFullFreshCountable
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "O" => Set.Iio o

theorem move_above (a : Self ho) (x : O) (H : (Alg).crit a≤x) : x<(Alg).act a x := by
  refine lt_of_le_of_ne (((Alg).act_strictMono a).le_apply) ?_
  intro E
  have Bound (n : ℕ) : criticalSeq a.val n≤x := by
    induction n with
    | zero => exact H
    | succ n ih =>
      change (Alg).act a (criticalSeq a.val n)≤x
      exact (((Alg).act_strictMono a).monotone ih).trans_eq E.symm
  obtain ⟨n,L⟩ := Strong.cofinal a.prop x
  exact L.not_ge (Bound n)

theorem selfApp_eq_range (a : Self ho) (x : O) :
    (Alg).act a x=(Alg).act ((Alg).app a a) x ↔ x∈Set.range ((Alg).act a) := by
  constructor
  · intro E
    have R : a.val.val (levels o x)=((Alg).app a a).val.val (levels o x) := by
      change a.val.val ((horizon ho).point x)=((Alg).app a a).val.val ((horizon ho).point x)
      rw [←point_index,←point_index]
      exact congrArg (levels o) E
    obtain ⟨b,H⟩ := (same_read_iff a (levels o x)).mp R
    have V : belongs (hierarchy o) (a.val.val b) := by rw [H];exact in_hierarchy.mpr ⟨x,rfl⟩
    have V' : belongs (hierarchy o) b := (Strong.form a.prop (Form.hold () (0:Fin 1)) ![b]).mpr V
    obtain ⟨y,rfl⟩ := in_hierarchy.mp V'
    change a.val.val ((horizon ho).point y)=levels o x at H
    rw [←point_index] at H
    exact ⟨y,(levels o).injective H⟩
  · rintro ⟨y,rfl⟩
    have R := (same_read_iff a (levels o ((Alg).act a y))).mpr
      ⟨levels o y,(point_index a.val y).symm⟩
    change a.val.val ((horizon ho).point ((Alg).act a y))=
      ((Alg).app a a).val.val ((horizon ho).point ((Alg).act a y)) at R
    rw [←point_index,←point_index] at R
    exact (levels o).injective R

variable (z : Self ho)
local notation "γ" => gamma Alg z

theorem gamma_initial (k : ℕ) : IsInitial (γ k).val := crit_initial (num Alg z (2^k))

theorem gamma_prelimit (k : ℕ) : IsSuccPrelimit (γ k).val :=
  Strong.prelimit (num Alg z (2^k)).prop

theorem gamma_omega (k : ℕ) : ω<(γ k).val :=
  Strong.above_omega (num Alg z (2^k)).prop

theorem moving_hits_next {k : ℕ} {w : Code}
    (H : (Alg).crit (RealizeQiSource.eval C z w)≤γ k) :
    γ (k+1)≤(Alg).act (RealizeQiSource.eval C z w) (γ k) := by
  have L := move_above (RealizeQiSource.eval C z w) (γ k) H
  rw [RealizeQiUniversality.action (levelled z) z (universeLaws ho)] at L ⊢
  have I := (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp L
  exact (RealizeAbstractTables.strict Alg z).monotone (by omega)

theorem not_moving_fixes_gap {k : ℕ} {w : Code} {x : O}
    (X : x<γ (k+1)) (H : γ k<(Alg).crit (RealizeQiSource.eval C z w)) :
    (Alg).act (RealizeQiSource.eval C z w) x=x := by
  rw [RealizeQiUniversality.critical (levelled z) z (universeLaws ho)] at H
  have K := (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp H
  apply (Alg).crit_fix
  rw [RealizeQiUniversality.critical (levelled z) z (universeLaws ho)]
  exact X.trans_le ((RealizeAbstractTables.strict Alg z).monotone (by omega))

/-- Co-final simultaneous range tests in EVERY consecutive critical
name gap and for ANY finite list of compiler words. A point in the
gap can be chosen so that its only range memberships among those
words are precisely the words fixing the whole gap. -/
theorem generic_gap (k : ℕ) {ι : Type} [_root_.Countable ι] (w : ι → Code) (c : O) (H : c<γ (k+1)) :
    ∃ x : O,c<x ∧ γ k≤x ∧ x<γ (k+1) ∧
      ∀ i : ι, x∈Set.range ((Alg).act (RealizeQiSource.eval C z (w i))) ↔
        γ k<(Alg).crit (RealizeQiSource.eval C z (w i)) := by
  classical
  let a := γ k
  let b := γ (k+1)
  have AB : a<b := (RealizeAbstractTables.strict Alg z) (by omega)
  let g (i : ι) (y : Set.Iio a.val) : Set.Iio b.val :=
    let v := (Alg).act (RealizeQiSource.eval C z (w i)) ⟨y.val,(show y.val<a.val from y.prop).trans a.prop⟩
    if h : v<b then ⟨v.val,h⟩ else ⟨a.val,AB⟩
  let d := max c a
  have Db : d<b := max_lt H AB
  obtain ⟨x,L,F⟩ := fresh_countable (gamma_omega z k).le (gamma_initial z (k+1))
    (gamma_prelimit z (k+1)) AB g ⟨d.val,Db⟩
  let y : O := ⟨x.val,(show x.val<b.val from x.prop).trans b.prop⟩
  have Ly : d<y := L
  refine ⟨y,(le_max_left ..).trans_lt Ly,(le_max_right ..).trans Ly.le,x.prop,?_⟩
  intro i
  let e := RealizeQiSource.eval C z (w i)
  constructor
  · rintro ⟨p,P⟩
    by_contra! N
    have Bound : b≤(Alg).act e a := moving_hits_next z N
    have Low : p<a := ((Alg).act_strictMono e).lt_iff_lt.mp (by rw [P];exact x.prop.trans_le Bound)
    apply F i
    refine ⟨⟨p.val,Low⟩,?_⟩
    have Bv : (Alg).act e p<b := by rw [P];exact x.prop
    apply Subtype.ext
    have Pe : (⟨p.val,(show p.val<a.val from Low).trans a.prop⟩ : O)=p := rfl
    change (if h : (Alg).act e (⟨p.val,(show p.val<a.val from Low).trans a.prop⟩ : O)<b then
      (⟨((Alg).act e ⟨p.val,(show p.val<a.val from Low).trans a.prop⟩).val,h⟩ : Set.Iio b.val) else ⟨a.val,AB⟩).val=x.val
    rw [dif_pos Bv]
    exact congrArg (fun r : O=>r.val) P
  · intro N
    exact ⟨y,not_moving_fixes_gap z x.prop N⟩

/-- The range membership tests are internal to the observation
language: x is in the range of a word iff the two indicated
programs agree on x. Hence the whole generic signature of a gap
is determined by the universal critical-name labels. -/
theorem generic_signed (k : ℕ) {ι : Type} [_root_.Countable ι] (w : ι → Code) (c : O) (H : c<γ (k+1)) :
    ∃ x : O,c<x ∧ γ k≤x ∧ x<γ (k+1) ∧
      ∀ i : ι,
        ((Alg).act (RealizeQiSource.eval C z (w i)) x=
          (Alg).act (RealizeQiSource.eval C z (.app (w i) (w i))) x) ↔
        k<RealizeQiComparison.index (levelled z) (w i) := by
  obtain ⟨x,L,M,U,G⟩ := generic_gap z k w c H
  refine ⟨x,L,M,U,fun i=>?_⟩
  rw [RealizeQiSource.eval,selfApp_eq_range,G i,RealizeQiUniversality.critical (levelled z) z (universeLaws ho)]
  exact (RealizeAbstractTables.strict Alg z).lt_iff_lt

private def codeNat : Code→ℕ
  | .gen => 0
  | .app a b => 2*Nat.pair (codeNat a) (codeNat b)+1
  | .comp a b => 2*Nat.pair (codeNat a) (codeNat b)+2

private theorem codeNat_inj : Function.Injective codeNat := by
  intro x y H
  induction x generalizing y with
  | gen =>
    cases y <;> simp only [codeNat] at H
    · rfl
    · omega
    · omega
  | app a b IA IB =>
    cases y <;> simp only [codeNat] at H
    · omega
    · rename_i c d
      have E : Nat.pair (codeNat a) (codeNat b)=Nat.pair (codeNat c) (codeNat d) := by omega
      obtain ⟨A,B⟩ := Nat.pair_eq_pair.mp E
      rw [IA A,IB B]
    · omega
  | comp a b IA IB =>
    cases y <;> simp only [codeNat] at H
    · omega
    · omega
    · rename_i c d
      have E : Nat.pair (codeNat a) (codeNat b)=Nat.pair (codeNat c) (codeNat d) := by omega
      obtain ⟨A,B⟩ := Nat.pair_eq_pair.mp E
      rw [IA A,IB B]

/-- A single actual generic point handles every generated word,
not just each finite family separately. The range/equalizer
signature is determined by the common name index of its gap. -/
theorem all_words_generic (k : ℕ) (c : O) (H : c<γ (k+1)) :
    ∃ x : O,c<x ∧ γ k≤x ∧ x<γ (k+1) ∧ ∀ w : Code,
        ((Alg).act (RealizeQiSource.eval C z w) x=
          (Alg).act (RealizeQiSource.eval C z (.app w w)) x) ↔
        k<RealizeQiComparison.index (levelled z) w := by
  letI : _root_.Countable Code := codeNat_inj.countable
  exact generic_signed z k id c H

/-- On generic points the comparison is now an EXACT sign, not
just an equality test: all words whose critical name is at or
below the gap move their self-application strictly less. -/
theorem all_words_generic_strict (k : ℕ) (c : O) (H : c<γ (k+1)) :
    ∃ x : O,c<x ∧ γ k≤x ∧ x<γ (k+1) ∧ ∀ w : Code,
        ((Alg).act (RealizeQiSource.eval C z (.app w w)) x <
          (Alg).act (RealizeQiSource.eval C z w) x) ↔
        RealizeQiComparison.index (levelled z) w≤k := by
  obtain ⟨x,L,M,U,E⟩ := all_words_generic z k c H
  refine ⟨x,L,M,U,fun w=>?_⟩
  have K := DotRecoverFullAdjacent.self_app_nonnegative (RealizeQiSource.eval C z w) x
  change (Alg).act (RealizeQiSource.eval C z (.app w w)) x ≤ (Alg).act (RealizeQiSource.eval C z w) x at K
  constructor
  · intro T
    exact le_of_not_gt (fun N=>T.ne ((E w).mpr N).symm)
  · intro N
    exact lt_of_le_of_ne K (fun F=>N.not_gt ((E w).mp F.symm))

#print axioms all_words_generic_strict
#print axioms all_words_generic
#print axioms move_above
#print axioms selfApp_eq_range
#print axioms generic_gap
#print axioms generic_signed
end LogicUnity.CrossRepo.DotRecoverFullGeneric


namespace LogicUnity.CrossRepo.DotRecoverFullAdjacent
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
open Horizon LaverFBridge RealizeQiSource
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
variable {X : Type} [LinearOrder X]
local notation "O" => Set.Iio o

/-- Moving one support position to the right, without crossing
any other position, never lowers the represented ordinal. -/
theorem one_coordinate {F : Finset X} {a b : X} (x : O)
    (Ha : a∉F) (Hb : b∉F) (L : a<b)
    (P : pos F a=pos F b) :
    (ordinals z X).put (insert a F) x ≤ (ordinals z X).put (insert b F) x := by
  have E := Stages.jump_put (heights z) (show a∉insert b F from by simp [Ha,L.ne]) x
  have G := Stages.jump_put (heights z) (show b∉insert a F from by simp [Hb,L.ne']) x
  rw [pos_left L.le] at E
  rw [pos_right Ha L,←P] at G
  rw [Finset.insert_comm a b F] at E
  rw [←G,←E]
  rcases eq_or_lt_of_le (adjacent_nonnegative z (pos F a) x) with H|H
  · rw [show (heights z).jump (pos F a+1) x=(heights z).jump (pos F a) x from H]
  · exact ((put_lt z _ _ _).mpr H).le

theorem one_coordinate_of_gap {F : Finset X} {a b : X} (x : O)
    (L : a≤b) (H : ∀ c∈F,c<a ∨ b<c) :
    (ordinals z X).put (insert a F) x ≤ (ordinals z X).put (insert b F) x := by
  rcases L.eq_or_lt with rfl|L
  · exact le_rfl
  have Ha : a∉F := by intro M;exact (H a M).elim (lt_irrefl _) L.not_gt
  have Hb : b∉F := by intro M;exact (H b M).elim L.not_gt (lt_irrefl _)
  have P : pos F a=pos F b := by
    unfold pos
    congr 1
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨M,T⟩; exact ⟨M,T.trans L⟩
    · rintro ⟨M,T⟩
      exact ⟨M,(H c M).elim id (fun h=>(T.not_gt h).elim)⟩
  exact one_coordinate z x Ha Hb L P

private theorem lower_head {P S : List X} {a b : X}
    (H : List.Pairwise (·<·) (P++b::S)) (L : a≤b) (P₀ : ∀ p∈P,p<a) :
    List.Pairwise (·<·) (P++a::S) := by
  rw [List.pairwise_append,List.pairwise_cons] at H ⊢
  obtain ⟨Hp,⟨Hs,HT⟩,Across⟩ := H
  exact ⟨Hp,⟨fun s M=>L.trans_lt (Hs s M),HT⟩,
    fun p M s N=>(List.mem_cons.mp N).elim (fun E=>E ▸ P₀ p M)
      (fun M'=>Across p M s (List.mem_cons_of_mem _ M'))⟩

/-- Componentwise comparison of arbitrarily long ordered
same-size support lists, including arbitrary common prefix
and suffix. All coordinates may move at once. -/
theorem contextual_mono {l r : List X} (H : List.Forall₂ (·≤·) l r) (x : O)
    {P Q : List X} (V : List.Pairwise (·<·) (P++l++Q))
    (W : List.Pairwise (·<·) (P++r++Q)) :
    (ordinals z X).put (P++l++Q).toFinset x ≤
      (ordinals z X).put (P++r++Q).toFinset x := by
  induction H generalizing P Q with
  | nil => exact le_rfl
  | @cons a b l r L LR IH =>
    have V0 : List.Pairwise (·<·) (P++a::(l++Q)) := by simpa [List.append_assoc] using V
    have W0 : List.Pairwise (·<·) (P++b::(r++Q)) := by simpa [List.append_assoc] using W
    have P0 : ∀ p∈P,p<a := by
      intro p M
      exact (List.pairwise_append.mp V0).2.2 p M a (by simp)
    have Mid := lower_head W0 L P0
    have H₁ := IH (P:=P++[a]) (Q:=Q)
      (by simpa [List.append_assoc] using V0) (by simpa [List.append_assoc] using Mid)
    have B0 : ∀ c∈(P++r++Q).toFinset,c<a ∨ b<c := by
      intro c M
      have K : c∈P++(r++Q) := by simpa [List.append_assoc] using M
      rcases List.mem_append.mp K with N|N
      · exact Or.inl (P0 c N)
      · exact Or.inr ((List.pairwise_cons.mp (List.pairwise_append.mp W0).2.1).1 c N)
    have H₂ := one_coordinate_of_gap z x L B0
    have F₁ : (P++a::(r++Q)).toFinset=insert a (P++r++Q).toFinset := by
      ext p; simp only [List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_insert];tauto
    have F₂ : (P++b::(r++Q)).toFinset=insert b (P++r++Q).toFinset := by
      ext p; simp only [List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_insert];tauto
    rw [←F₁,←F₂] at H₂
    exact (by simpa [List.append_assoc] using H₁ :
      (ordinals z X).put (P++(a::l)++Q).toFinset x≤(ordinals z X).put (P++a::(r++Q)).toFinset x).trans
      (by simpa [List.append_assoc] using H₂)

theorem supportwise_mono {l r : List X} (H : List.Forall₂ (·≤·) l r) (x : O)
    (V : List.Pairwise (·<·) l) (W : List.Pairwise (·<·) r) :
    (ordinals z X).put l.toFinset x ≤ (ordinals z X).put r.toFinset x := by
  simpa using contextual_mono z H x (P:=[]) (Q:=[]) (by simpa using V) (by simpa using W)

#print axioms one_coordinate
#print axioms supportwise_mono
end LogicUnity.CrossRepo.DotRecoverFullAdjacent


namespace LogicUnity.CrossRepo.DotRecoverFullLiftOrder
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open DotRecoverFullAdjacent
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "O" => Set.Iio o

private theorem compare_lists {l : List ℕ} {σ τ : ℕ→ℕ}
    (H : ∀ i∈l,σ i≤τ i) : List.Forall₂ (·≤·) (l.map σ) (l.map τ) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .cons (H i (by simp)) (ih (fun k K=>H k (List.mem_cons_of_mem _ K)))

private theorem list_map_set (F : Finset ℕ) (σ : ℕ→ℕ) (h : StrictMono σ) :
    (F.sort.map σ).toFinset=F.map (OrderEmbedding.ofStrictMono σ h).toEmbedding := by
  ext i
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_map]
  exact exists_congr fun j=>and_congr_left fun _=>Finset.mem_sort (· ≤ ·)

/-- A complete sign law for componentwise comparable support
reindexings of a given actual ordinal. Only essential positions
matter; the increasing maps need not be finite omission words. -/
theorem lift_support_mono {σ τ : ℕ→ℕ} (h : StrictMono σ) (q : StrictMono τ) (x : O)
    (H : ∀ i∈sites z x,σ i≤τ i) :
    liftIndex z h x≤liftIndex z q x := by
  let F := sites z x
  let l := F.sort
  let a := label z (embedNat z x)
  rw [←(embed_strict z).le_iff_le,←embed_lift,←embed_lift]
  have E : embedNat z x=(ordinals z ℕ).put F a := (label_ok z _).symm
  rw [E,Insertion.push_put,Insertion.push_put,←list_map_set F σ h,←list_map_set F τ q]
  have Ord : List.Pairwise (·<·) l := F.sortedLT_sort.pairwise
  exact supportwise_mono z (compare_lists (fun i M=>H i ((Finset.mem_sort (· ≤ ·)).mp M))) a
    (List.Pairwise.map _ (fun _ _ L=>h L) Ord)
    (List.Pairwise.map _ (fun _ _ L=>q L) Ord)

theorem lift_support_strict_iff {σ τ : ℕ→ℕ} (h : StrictMono σ) (q : StrictMono τ) (x : O)
    (H : ∀ i∈sites z x,σ i≤τ i) :
    liftIndex z h x<liftIndex z q x ↔ ∃ i∈sites z x,σ i<τ i := by
  constructor
  · intro L
    by_contra! N
    have E : ∀ i∈sites z x,σ i=τ i := fun i M=>(H i M).antisymm (N i M)
    exact L.ne ((all_agreement z h q x).mpr E)
  · rintro ⟨i,M,L⟩
    apply lt_of_le_of_ne (lift_support_mono z h q x H)
    exact fun E=>L.ne ((all_agreement z h q x).mp E i M)

#print axioms lift_support_mono
#print axioms lift_support_strict_iff
end LogicUnity.CrossRepo.DotRecoverFullLiftOrder


namespace LogicUnity.CrossRepo.DotRecoverFullProfile
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource
open DotRecoverFullAdjacent DotRecoverFullSupports
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "D" => uWord Alg z
local notation "O" => Set.Iio o
local notation "U" => fun i=>EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)

theorem site_iff_adjacent (x : O) (i : ℕ) :
    i∈sites z x ↔ U i x≠U (i+1) x := by
  rw [←anchors_level z x,anchor_test]
  change ((D i).val.val ((horizon ho).point x)≠(D (i+1)).val.val ((horizon ho).point x)) ↔ _
  rw [←point_index,←point_index]
  exact (levels o).injective.ne_iff

theorem omission_antitone (x : O) : Antitone (fun i=>U i x) :=
  antitone_nat_of_succ_le (fun i=>adjacent_nonnegative z i x)

theorem omit_eq_iff {i j : ℕ} (H : i≤j) (x : O) :
    U i x=U j x ↔ ∀ k, i≤k→k<j→k∉sites z x := by
  constructor
  · intro E k K L S
    have A := omission_antitone z x K
    have B := omission_antitone z x (Nat.succ_le_of_lt L)
    have C := adjacent_nonnegative z k x
    have F : U k x≤U (k+1) x := calc
      U k x ≤ U i x := A
      _ = U j x := E
      _ ≤ U (k+1) x := B
    exact (site_iff_adjacent z x k).mp S (F.antisymm C)
  · intro N
    have A : ∀ m, i ≤ m → m ≤ j → U i x=U m x := by
      intro m M
      induction m,M using Nat.le_induction with
      | base => intro; rfl
      | succ m M IH =>
        intro Q
        have K := N m M (by omega)
        have E : U m x=U (m+1) x := by
          by_contra N
          exact K ((site_iff_adjacent z x m).mpr N)
        exact (IH (by omega)).trans E
    exact A j H le_rfl

theorem omit_strict_iff {i j : ℕ} (H : i≤j) (x : O) :
    U j x<U i x ↔ ∃ k∈sites z x,i≤k ∧ k<j := by
  have A := omission_antitone z x H
  constructor
  · intro K
    by_contra! N
    have E := (omit_eq_iff z H x).mpr (fun k L R M=>(N k M L).not_gt R)
    exact K.ne E.symm
  · rintro ⟨k,M,L,R⟩
    apply lt_of_le_of_ne A
    intro E
    exact (omit_eq_iff z H x).mp E.symm k L R M

/-- Extend any finite support to an increasing infinite reindexing
by listing its elements in order and continuing above its maximum. -/
def enumerateTail (F : Finset ℕ) (i : ℕ) : ℕ :=
  if H : i<F.sort.length then F.sort[i] else F.sup id+1+(i-F.sort.length)

theorem enumerateTail_strict (F : Finset ℕ) : StrictMono (enumerateTail F) := by
  intro i j L
  unfold enumerateTail
  by_cases H : j<F.sort.length
  · have G : i<F.sort.length := L.trans H
    rw [dif_pos G,dif_pos H]
    exact List.pairwise_iff_getElem.mp F.sortedLT_sort.pairwise _ _ G H L
  · rw [dif_neg H]
    by_cases G : i<F.sort.length
    · rw [dif_pos G]
      have M : F.sort[i]∈F := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem G)
      have K := Finset.le_sup (f:=id) M
      change F.sort[i]≤F.sup id at K
      omega
    · rw [dif_neg G]
      omega

theorem enumerateTail_image (F : Finset ℕ) :
    (Finset.range F.card).map (OrderEmbedding.ofStrictMono _ (enumerateTail_strict F)).toEmbedding=F := by
  ext j
  simp only [Finset.mem_map,Finset.mem_range]
  constructor
  · rintro ⟨i,I,rfl⟩
    have H : i<F.sort.length := by simpa using I
    change enumerateTail F i∈F
    rw [enumerateTail,dif_pos H]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem H)
  · intro J
    obtain ⟨i,I,E⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr J)
    exact ⟨i,by simpa using I,by change enumerateTail F i=j;rw [enumerateTail,dif_pos I,E]⟩

theorem every_support (F : Finset ℕ) : ∃ x : O,sites z x=F := by
  by_cases H : F.card=0
  · have E := Finset.card_eq_zero.mp H
    let x : O := ⟨0,omega0_pos.trans ((Strong.above_omega z.prop).trans (firstMove z.val).prop)⟩
    refine ⟨x,?_⟩
    rw [E]
    ext i
    simp only [Finset.notMem_empty,iff_false,site_iff_adjacent]
    have L : x<(Alg).crit (D i) := bot_le.trans_lt (Strong.above_omega (D i).prop)
    have R : x<(Alg).crit (D (i+1)) := bot_le.trans_lt (Strong.above_omega (D (i+1)).prop)
    exact not_ne_iff.mpr (((Alg).crit_fix _ _ L).trans ((Alg).crit_fix _ _ R).symm)
  · obtain ⟨n,N⟩ := Nat.exists_eq_succ_of_ne_zero H
    obtain ⟨x,_,E⟩ := full_support z n
    have Sites : sites z x=Finset.range F.card := by
      ext i
      rw [site_iff_adjacent,E i,Finset.mem_range,N]
      omega
    let h := enumerateTail_strict F
    refine ⟨liftIndex z h x,?_⟩
    rw [sites_lift,Sites,enumerateTail_image]

/-- Every finite support signature is realized, and its complete
order/equality pattern among the single point's omission images is
forced by its support alone. Thus there is no mover-dependent
separation in this whole observable profile. -/
theorem all_profiles (F : Finset ℕ) :
    ∃ x : O, ∀ i j,i≤j→
      (U j x<U i x ↔ ∃ k∈F,i≤k ∧ k<j) := by
  obtain ⟨x,E⟩ := every_support z F
  exact ⟨x,fun i j H=>by rw [omit_strict_iff z H x,E]⟩

#print axioms site_iff_adjacent
#print axioms omit_strict_iff
#print axioms every_support
#print axioms all_profiles
end LogicUnity.CrossRepo.DotRecoverFullProfile





namespace LogicUnity.CrossRepo.DotRecoverFullOrbitPriority
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open Bounds Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open DotRecoverFullAdjacent DotRecoverFullPriorityGlobal
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "O" => Set.Iio o
variable {n : ℕ}

theorem put_stencil {X Y : Type} [LinearOrder X] [LinearOrder Y]
    {m : ℕ} (e : Fin m↪o X) (f : Fin m↪o Y) (P Q : Finset (Fin m)) (x y : O) :
    (ordinals z X).put (P.map e.toEmbedding) x < (ordinals z X).put (Q.map e.toEmbedding) y ↔
      (ordinals z Y).put (P.map f.toEmbedding) x < (ordinals z Y).put (Q.map f.toEmbedding) y := by
  rw [←Insertion.push_put,←Insertion.push_put,←Insertion.push_put,←Insertion.push_put,
    (height_push z e).lt_iff_lt,(height_push z f).lt_iff_lt]

def chart (a : Fin n→ℚ) : Finset ℚ := DotRecoverFullStencil.leftChart a

def compare (x : O) (a b : Fin n→ℚ) : Prop :=
    (ordinals z ℚ).put (chart a) x < (ordinals z ℚ).put (chart b) x

theorem local_sign {a b c d : Fin n→ℚ} (x : O)
    (AB : DotRecoverFullInterpolation.apart a b)
    (CD : DotRecoverFullInterpolation.apart c d)
    (H : DotRecoverFullInterpolation.signs a b c d) :
    compare z x a b ↔ compare z x c d := by
  obtain ⟨m,e,f,P,Q,E,F,G,K⟩ := DotRecoverFullStencil.common_stencil AB CD H
  unfold compare chart
  rw [←E,←F,←G,←K]
  exact put_stencil z e f P Q x x

theorem chart_card {a : Fin n→ℚ} (H : StrictMono a) : (chart a).card=n := by
  unfold chart DotRecoverFullStencil.leftChart
  rw [Finset.card_image_of_injective _ H.injective]
  simp

theorem chart_list (a : Fin n→ℚ) : ((List.finRange n).map a).toFinset=chart a := by
  ext i
  simp [chart,DotRecoverFullStencil.leftChart,List.mem_map]

theorem ordered_list {a : Fin n→ℚ} (H : StrictMono a) :
    List.Pairwise (·<·) ((List.finRange n).map a) := by
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j I J L
  apply H
  simpa using L

private theorem chart_inj {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b)
    (E : chart a=chart b) : a=b := by
  have H₁ : a=(chart a).orderEmbOfFin (chart_card A) :=
    Finset.orderEmbOfFin_unique (chart_card A) (fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) A
  have H₂ : b=(chart a).orderEmbOfFin (chart_card A) :=
    Finset.orderEmbOfFin_unique (chart_card A)
      (fun i=>E.symm ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) B
  exact H₁.trans H₂.symm

/-- A fully essential label on n positions has literal support
equal to any chart containing exactly n positions. -/
theorem fully_supported {X : Type} [LinearOrder X] (x : O) (F : Finset X)
    (Card : F.card=n) (H : ∀ i<n,demand z x i≠zeroAt z) :
    Demands.support z ((ordinals z X).put F x)=F := by
  apply Finset.Subset.antisymm (support_sub z F x)
  intro c M
  rw [Demands.support,Set.Finite.mem_toFinset,Set.mem_setOf_eq,need_inside z x M]
  exact H _ (Card ▸ pos_lt M)

theorem compare_total {a b : Fin n→ℚ} (x : O) (A : StrictMono a) (B : StrictMono b)
    (Full : ∀ i<n,demand z x i≠zeroAt z) (N : a≠b) :
    compare z x a b ∨ compare z x b a := by
  by_contra! H
  have E : (ordinals z ℚ).put (chart a) x=(ordinals z ℚ).put (chart b) x :=
    le_antisymm (le_of_not_gt H.2) (le_of_not_gt H.1)
  have F := congrArg (Demands.support z) E
  rw [fully_supported z x _ (chart_card A) Full,fully_supported z x _ (chart_card B) Full] at F
  exact N (chart_inj A B F)

theorem compare_mono {a b : Fin n→ℚ} (x : O) (A : StrictMono a) (B : StrictMono b)
    (Full : ∀ i<n,demand z x i≠zeroAt z)
    (H : ∀ i,a i≤b i) (L : ∃ i,a i<b i) : compare z x a b := by
  have Rel : List.Forall₂ (·≤·) ((List.finRange n).map a) ((List.finRange n).map b) := by
    have K (l : List (Fin n)) : List.Forall₂ (·≤·) (l.map a) (l.map b) := by
      induction l with
      | nil => exact .nil
      | cons i l IH=>exact .cons (H i) IH
    exact K _
  have Le := supportwise_mono z Rel x (ordered_list A) (ordered_list B)
  rw [chart_list,chart_list] at Le
  apply lt_of_le_of_ne Le
  intro E
  have F := congrArg (Demands.support z) E
  rw [fully_supported z x _ (chart_card A) Full,fully_supported z x _ (chart_card B) Full] at F
  have Q := chart_inj A B F
  obtain ⟨i,I⟩ := L
  exact I.ne (congrFun Q i)

/-- Internal ordinal labels on essential finite supports supply
precisely the abstract global priority structure. -/
def actualOrder (x : O) (Full : ∀ i<n,demand z x i≠zeroAt z) :
    GlobalOrder n where
  lt := compare z x
  irrefl a _ := lt_irrefl _
  trans _ _ _ H K := H.trans K
  total a b A B H := compare_total z x A B Full H
  localSign := local_sign z x
  monotone A B H L := compare_mono z x A B Full H L

theorem actual_priority_exact (x : O) (Full : ∀ i<n,demand z x i≠zeroAt z)
    {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b) {i : Fin n}
    (N : a i≠b i)
    (H : ∀ j,a j≠b j→j≠i→(actualOrder z x Full).priority.beats i j) :
    (ordinals z ℚ).put (chart a) x < (ordinals z ℚ).put (chart b) x ↔ a i<b i :=
  (actualOrder z x Full).global_priority_exact A B N H

#print axioms local_sign
#print axioms fully_supported
#print axioms actual_priority_exact
end LogicUnity.CrossRepo.DotRecoverFullOrbitPriority


namespace LogicUnity.CrossRepo.DotRecoverFullRadixRealize
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource
open DotRecoverFullDigits
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "κ" => kappa Alg z
local notation "O" => Set.Iio o

noncomputable def zero : O := ⟨0,omega0_pos.trans ((Strong.above_omega z.prop).trans (firstMove z.val).prop)⟩
noncomputable def one : O := ⟨1,one_lt_omega0.trans ((Strong.above_omega z.prop).trans (firstMove z.val).prop)⟩

theorem lift_id' (h : StrictMono (id : ℕ→ℕ)) (x : O) : liftIndex z h x=x := by
  obtain ⟨n,N⟩ := orbit_cofinal z x
  rw [lift_agree z h (Reindex.strict []) (fun i _=>rfl) N,lift_ground]
  rfl

theorem lift_plus' {σ : ℕ→ℕ} (h : StrictMono σ) (a b : O) :
    liftIndex z h (plus z a b)=plus z (liftIndex z h a) (liftIndex z h b) := by
  by_cases E : σ=id
  · subst σ; simp only [lift_id']
  · rw [lift_action z h E]
    exact image_plus (Reindex.arrow z h E) a b

theorem lift_times' {σ : ℕ→ℕ} (h : StrictMono σ) (a b : O) :
    liftIndex z h (times z a b)=times z (liftIndex z h a) (liftIndex z h b) := by
  by_cases E : σ=id
  · subst σ;simp only [lift_id']
  · rw [lift_action z h E]
    exact image_times (Reindex.arrow z h E) a b

theorem lift_kappa' {σ : ℕ→ℕ} (h : StrictMono σ) (n : ℕ) :
    liftIndex z h (κ n)=κ (σ n) := by
  by_cases E : σ=id
  · subst σ;rw [lift_id'];rfl
  · rw [lift_action z h E]
    exact Reindex.arrow_act z h E n

theorem lift_zero' {σ : ℕ→ℕ} (h : StrictMono σ) :
    liftIndex z h (zero z)=zero z := by
  by_cases E : σ=id
  · subst σ;exact lift_id' z h _
  · rw [lift_action z h E]
    apply (Alg).crit_fix
    exact omega0_pos.trans (Strong.above_omega (Reindex.arrow z h E).prop)

theorem lift_one' {σ : ℕ→ℕ} (h : StrictMono σ) :
    liftIndex z h (one z)=one z := by
  by_cases E : σ=id
  · subst σ;exact lift_id' z h _
  · rw [lift_action z h E]
    apply (Alg).crit_fix
    exact one_lt_omega0.trans (Strong.above_omega (Reindex.arrow z h E).prop)

noncomputable def powAt (B : O) : ℕ→O
  | 0 => one z
  | n+1 => times z (powAt B n) B

theorem powAt_val (B : O) (n : ℕ) : (powAt z B n).val=B.val^n := by
  induction n with
  | zero => rfl
  | succ n IH => change (powAt z B n).val*B.val=B.val^(n+1);rw [IH,pow_succ]

theorem powAt_lift {σ : ℕ→ℕ} (h : StrictMono σ) (B : O) (n : ℕ) :
    liftIndex z h (powAt z B n)=powAt z (liftIndex z h B) n := by
  induction n with
  | zero => exact lift_one' z h
  | succ n IH => rw [powAt,lift_times',IH,powAt]

noncomputable def encodeAt (B : O) : List O→O
  | [] => zero z
  | d::s => plus z (times z (powAt z B s.length) d) (encodeAt B s)

theorem encodeAt_val (B : O) (ds : List O) :
    (encodeAt z B ds).val=encode B.val (ds.map Subtype.val) := by
  induction ds with
  | nil => rfl
  | cons d s IH =>
    change (powAt z B s.length).val*d.val+(encodeAt z B s).val=
      B.val^(s.map Subtype.val).length*d.val+encode B.val (s.map Subtype.val)
    rw [powAt_val,IH,List.length_map]

theorem encodeAt_lift {σ : ℕ→ℕ} (h : StrictMono σ) (B : O) (ds : List O) :
    liftIndex z h (encodeAt z B ds)=encodeAt z (liftIndex z h B) (ds.map (liftIndex z h)) := by
  induction ds with
  | nil => exact lift_zero' z h
  | cons d s IH =>
    rw [encodeAt,lift_plus',lift_times',powAt_lift,IH,List.map_cons,encodeAt,List.length_map]

/-- Critical radix label. The largest support position t is
the base, digits are earlier positions in any desired priority
order. Its leading base ensures t is highest priority. -/
noncomputable def represent (t : ℕ) (s : List ℕ) : O :=
  plus z (κ t) (encodeAt z (κ t) (s.map κ))

theorem represent_val (t : ℕ) (s : List ℕ) :
    (represent z t s).val=(κ t).val+encode (κ t).val (s.map (fun i=>(κ i).val)) := by
  change (κ t).val+(encodeAt z (κ t) (s.map κ)).val=_
  rw [encodeAt_val,List.map_map]
  rfl

theorem represent_lift {σ : ℕ→ℕ} (h : StrictMono σ) (t : ℕ) (s : List ℕ) :
    liftIndex z h (represent z t s)=represent z (σ t) (s.map σ) := by
  unfold represent
  rw [lift_plus',encodeAt_lift,lift_kappa',List.map_map,List.map_map]
  have E : List.map (liftIndex z h ∘ κ) s=List.map (κ ∘ σ) s := by
    apply List.map_congr_left
    intro i _
    exact lift_kappa' z h i
  rw [E]

theorem represent_floor (t : ℕ) (s : List ℕ) : κ t≤represent z t s := by
  change (κ t).val≤(represent z t s).val
  rw [represent_val]
  exact le_self_add

theorem represent_roof (t : ℕ) (s : List ℕ) (H : ∀ i∈s,i<t) :
    represent z t s<κ (t+1) := by
  have B := kappa_lt_succ Alg z t
  have Pos : 0<(κ t).val := (omega_kappa z t).pos
  have Power (m : ℕ) : (κ t).val^m<(κ (t+1)).val := by
    induction m with
    | zero => simpa using one_lt_omega0.trans (omega_kappa z (t+1))
    | succ m IH => rw [pow_succ];exact kappa_mul z (t+1) IH B
  have D : ∀ d∈s.map (fun i=>(κ i).val),d<(κ t).val := by
    intro d M
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp M
    exact kappa_strictMono Alg z (H i I)
  have T := DotRecoverFullDigits.encode_bound Pos D
  change (represent z t s).val<(κ (t+1)).val
  rw [represent_val]
  exact kappa_add z (t+1) B (T.trans (Power _))

/-- Different largest support indices determine the order. For
equal bases, digits compare in the exact specified priority list.
Therefore every finite permutation of earlier positions is
realized by an actual ordinal expression, not a formal new model. -/
theorem represent_compare (t u : ℕ) (s r : List ℕ)
    (SL : ∀ i∈s,i<t) (RL : ∀ i∈r,i<u) (Len : s.length=r.length) :
    represent z t s<represent z u r ↔
      t<u ∨ t=u ∧ lex (s.map (fun i=>(κ i).val)) (r.map (fun i=>(κ i).val)) := by
  rcases lt_trichotomy t u with L|L|L
  · have E := (represent_roof z t s SL).trans_le
      (((kappa_strictMono Alg z).monotone (show t+1≤u by omega)).trans (represent_floor z u r))
    exact iff_of_true E (Or.inl L)
  · subst u
    change (represent z t s).val<(represent z t r).val ↔ _
    rw [represent_val,represent_val,(Ordinal.isNormal_add_right _).strictMono.lt_iff_lt]
    simp only [lt_irrefl,false_or,true_and]
    apply encode_lex (show 0<(κ t).val from omega0_pos.trans (omega_kappa z t))
      (by simpa using Len) <;>
      intro a M <;> obtain ⟨i,I,rfl⟩ := List.mem_map.mp M
    · exact kappa_strictMono Alg z (SL i I)
    · exact kappa_strictMono Alg z (RL i I)
  · have E := (represent_roof z u r RL).trans_le
      (((kappa_strictMono Alg z).monotone (show u+1≤t by omega)).trans (represent_floor z t s))
    exact iff_of_false E.not_gt (by simp [L.not_gt,L.ne'])

#print axioms lift_plus'
#print axioms lift_times'
#print axioms represent_lift
#print axioms represent_roof
#print axioms represent_compare
end LogicUnity.CrossRepo.DotRecoverFullRadixRealize
