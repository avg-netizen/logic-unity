import LogicUnity.CrossRepo.CodexRecoverTwo
import LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff

/-!
# Simultaneous separation without orienting the missing edges

An ordinal pairing which is injective, strictly increasing in either
coordinate and preserved by every mover lets one combine tests of missing
edges even when their order signs differ. All that must be shared by the
witnesses is the weak order of listed points and the positive equations.
-/

namespace LogicUnity.CrossRepo.CodexRecoverJoin

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo
open DotRecoverFullOreActual DotRecoverFullActualOrbitIff
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'

section OrdinalPair
noncomputable def cube (m : Ordinal.{u}) : Ordinal.{u} := (m * m) * m

/-- At height m use base m+1 for two digits. The next cube leaves
room for the whole block of digits. -/
noncomputable def pair (a b : Ordinal.{u}) : Ordinal.{u} :=
  let m := max a b
  cube m + ((succ m) * a + b)

theorem square_le {a b : Ordinal.{u}} (h : a ≤ b) : a * a ≤ b * b :=
  (mul_le_mul_left h a).trans (mul_le_mul_right h b)

theorem cube_mono : Monotone cube.{u} := by
  intro a b h
  exact (mul_le_mul_left (square_le h) a).trans (mul_le_mul_right h (b * b))

theorem digit_lt {a b c d m : Ordinal.{u}} (l : a < c) (h : b ≤ m) :
    succ m * a + b < succ m * c + d := by
  calc
    _ < succ m * a + succ m := (Ordinal.isNormal_add_right _).strictMono (h.trans_lt (lt_succ m))
    _ = succ m * succ a := by rw [Order.succ_eq_add_one a,mul_add,mul_one]
    _ ≤ succ m * c := mul_le_mul_right (Order.succ_le_iff.mpr l) _
    _ ≤ _ := le_self_add

theorem pair_upper (a b : Ordinal.{u}) : pair a b < cube (succ (max a b)) := by
  let m := max a b
  have hi : succ m * a + b < succ m * succ m := by
    simpa only [add_zero] using
      (digit_lt (a := a) (c := succ m) (d := 0)
        ((show a ≤ m from le_max_left ..).trans_lt (lt_succ m)) (show b ≤ m from le_max_right ..))
  have e : cube (succ m) = (succ m * succ m) * m + succ m * succ m := by
    unfold cube
    conv_lhs => rhs; rw [Order.succ_eq_add_one]
    rw [mul_add,mul_one]
  change cube m + _ < cube (succ m)
  rw [e]
  apply lt_of_lt_of_le ((Ordinal.isNormal_add_right (cube m)).strictMono hi)
  exact add_le_add_left (mul_le_mul_left (square_le (le_succ m)) _) _

theorem pair_block {a b c d : Ordinal.{u}} (h : max a b < max c d) : pair a b < pair c d := by
  apply (pair_upper a b).trans_le
  exact (cube_mono (Order.succ_le_iff.mpr h)).trans le_self_add

theorem pair_lex {a b c d : Ordinal.{u}} (h : max a b = max c d) (l : a < c) :
    pair a b < pair c d := by
  unfold pair
  dsimp only
  rw [← h]
  exact (Ordinal.isNormal_add_right _).strictMono (digit_lt l (le_max_right ..))

theorem pair_second {a b d : Ordinal.{u}} (h : max a b = max a d) (l : b < d) :
    pair a b < pair a d := by
  unfold pair
  dsimp only
  rw [← h]
  exact (Ordinal.isNormal_add_right _).strictMono ((Ordinal.isNormal_add_right _).strictMono l)

theorem pair_injective {a b c d : Ordinal.{u}} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have h : max a b = max c d :=
    le_antisymm (le_of_not_gt fun l => (pair_block l).ne' e)
      (le_of_not_gt fun l => (pair_block l).ne e)
  have l : a = c :=
    le_antisymm (le_of_not_gt fun g => (pair_lex h.symm g).ne' e)
      (le_of_not_gt fun g => (pair_lex h g).ne e)
  subst c
  exact ⟨rfl,le_antisymm (le_of_not_gt fun g => (pair_second h.symm g).ne' e)
    (le_of_not_gt fun g => (pair_second h g).ne e)⟩

theorem pair_left (b : Ordinal.{u}) : StrictMono (fun a => pair a b) := by
  intro a c h
  rcases (max_le_max h.le (le_refl b)).eq_or_lt with he|hl
  · exact pair_lex he h
  · exact pair_block hl

theorem pair_right (a : Ordinal.{u}) : StrictMono (pair a) := by
  intro b d h
  rcases (max_le_max (le_refl a) h.le).eq_or_lt with he|hl
  · exact pair_second he h
  · exact pair_block hl

end OrdinalPair

noncomputable def join (z : Self ho) (x y : O) : O :=
  let d := data z
  let m := max x y
  d.addO (d.mulO (d.mulO m m) m) (d.addO (d.mulO (d.next m) x) y)

theorem join_val (z : Self ho) (x y : O) : (join z x y).val = pair x.val y.val := rfl

theorem join_inj (z : Self ho) {a b c d : O} :
    join z a b = join z c d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    have h := congrArg Subtype.val e
    rw [join_val,join_val] at h
    exact ⟨Subtype.ext (pair_injective h).1,Subtype.ext (pair_injective h).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem join_left (z : Self ho) (b : O) : StrictMono (fun a => join z a b) :=
  fun _ _ h => pair_left b.val h

theorem join_right (z : Self ho) (a : O) : StrictMono (join z a) :=
  fun _ _ h => pair_right a.val h

theorem join_mono (z : Self ho) {a b c d : O} (l : a ≤ c) (r : b ≤ d) :
    join z a b ≤ join z c d :=
  ((join_left z b).monotone l).trans ((join_right z c).monotone r)

theorem join_act (z : Self ho) (w : Code) (x y : O) :
    atPoint z w (join z x y) = join z (atPoint z w x) (atPoint z w y) := by
  have ha (s t : O) : atPoint z w ((data z).addO s t) =
      (data z).addO (atPoint z w s) (atPoint z w t) := (arithmetic z).plus (some w) s t
  have hm (s t : O) : atPoint z w ((data z).mulO s t) =
      (data z).mulO (atPoint z w s) (atPoint z w t) := (arithmetic z).times (some w) s t
  have hn (s : O) : atPoint z w ((data z).next s) = (data z).next (atPoint z w s) :=
    DotRecoverFullOrdinalSeed.image_next (data z) (arithmetic z) (some w) s
  have h : atPoint z w (max x y) = max (atPoint z w x) (atPoint z w y) :=
    ((actual z).strict w).monotone.map_max
  simp only [join,ha,hm,hn,h]

#print axioms join_act
#print axioms join_inj

variable {ι : Type} {W : Set Code} {P : Pattern ι}

/-- Agreement on all required equations and on the weak point order.
Comparisons with missing outputs are left entirely free. -/
structure Positive (z : Self ho) (W : Set Code) (P : Pattern ι) (x : ι → O) : Prop where
  order : ∀ i j, P.lt i j ∨ ¬ P.lt j i → x i ≤ x j
  move : ∀ a ∈ W, ∀ i j, P.move a i j → atPoint z a (x i) = x j

abbrev Probe (W : Set Code) (ι : Type) := (ι × ι) ⊕ (W × ι × ι)

def Check (z : Self ho) (P : Pattern ι) (x : ι → O) : Probe W ι → Prop
  | .inl (i,j) => P.lt i j → x i ≠ x j
  | .inr (a,i,j) => ¬ P.move a.val i j → atPoint z a.val (x i) ≠ x j

theorem positive_iff (z : Self ho) (x : ι → O) :
    Shows Cmp z W P x ↔ Positive z W P x ∧ ∀ t : Probe W ι, Check z P x t := by
  constructor
  · intro h
    refine ⟨⟨fun i j hij => ?_,fun a ha i j => (h.2 a ha i j).mpr⟩,?_⟩
    · exact hij.elim (fun l => ((h.1 _ _).mpr l).le)
        (fun l => le_of_not_gt fun p => l ((h.1 _ _).mp p))
    · rintro (⟨i,j⟩|⟨a,i,j⟩)
      · exact fun l => ((h.1 i j).mpr l).ne
      · exact fun n e => n ((h.2 a.val a.prop i j).mp e)
  · rintro ⟨h,test⟩
    refine ⟨fun i j => ⟨fun l => ?_,fun l => ?_⟩,fun a ha i j => ⟨fun e => ?_,h.move a ha i j⟩⟩
    · exact Classical.byContradiction fun n => l.not_ge (h.order _ _ (.inr n))
    · exact lt_of_le_of_ne (h.order i j (.inl l)) (test (.inl (i,j)) l)
    · exact Classical.byContradiction fun n => test (.inr (⟨a,ha⟩,i,j)) n e

theorem Positive.joined {z : Self ho} {x y : ι → O}
    (p : Positive z W P x) (q : Positive z W P y) :
    Positive z W P (fun i => join z (x i) (y i)) := by
  refine ⟨fun i j h => join_mono z (p.order _ _ h) (q.order _ _ h),fun a ha i j e => ?_⟩
  rw [join_act,p.move a ha i j e,q.move a ha i j e]

theorem check_join (z : Self ho) (x y : ι → O) (t : Probe W ι)
    (h : Check z P x t ∨ Check z P y t) :
    Check z P (fun i => join z (x i) (y i)) t := by
  rcases t with ⟨i,j⟩|⟨a,i,j⟩
  · intro p e
    have f := (join_inj z).mp e
    exact h.elim (fun a => a p f.1) (fun a => a p f.2)
  · intro n e
    rw [join_act] at e
    have f := (join_inj z).mp e
    exact h.elim (fun a => a n f.1) (fun a => a n f.2)

theorem combine (z : Self ho) (S : Set (Probe W ι)) (fin : S.Finite)
    (tests : ∀ t ∈ S, ∃ x : ι → O, Positive z W P x ∧ Check z P x t) :
    ∃ x : ι → O, Positive z W P x ∧ ∀ t ∈ S, Check z P x t := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    let zero : O := ⟨0,(Strong.positive z.prop).trans ((Alg).crit z).prop⟩
    refine ⟨fun _ => zero,⟨fun _ _ _ => le_rfl,fun a _ _ _ _ => ?_⟩,by simp⟩
    exact (Alg).crit_fix (word z a) _ (Strong.positive (word z a).prop)
  | @insert t S _ _ ih =>
    obtain ⟨x,hx,tx⟩ := tests t (Set.mem_insert t S)
    obtain ⟨y,hy,ty⟩ := ih (fun u hu => tests u (Set.mem_insert_of_mem t hu))
    refine ⟨_,hx.joined hy,fun u hu => check_join z x y u ?_⟩
    rcases Set.mem_insert_iff.mp hu with rfl|mem
    · exact .inl tx
    · exact .inr (ty _ mem)

/-- For every finite pattern the listed points may be separated one
pair at a time, and every missing edge may be ruled out independently.
All the other missing edges can take either sign, or become equalities. -/
theorem observes_iff_probes (z : Self ho) [Finite ι] (hW : W.Finite) :
    Observes Cmp z W P ↔
      ∀ t : Probe W ι, ∃ x : ι → O, Positive z W P x ∧ Check z P x t := by
  letI := hW.fintype
  constructor
  · rintro ⟨x,h⟩ t
    have p := (positive_iff z x).mp h
    exact ⟨x,p.1,p.2 t⟩
  · intro h
    obtain ⟨x,hx,tx⟩ := combine z (Set.univ : Set (Probe W ι)) (Set.finite_univ)
      (P := P) (fun t _ => h t)
    exact ⟨x,(positive_iff z x).mpr ⟨hx,fun t => tx t (Set.mem_univ t)⟩⟩

#print axioms observes_iff_probes

/-- One positive-order test allows all other coordinates to collapse. -/
def HasProbe (z : Self ho) (P : Pattern ι) (t : Probe W ι) : Prop :=
  ∃ x : ι → O, Positive z W P x ∧ Check z P x t

/-- The exact pattern of the given points, used only to recover a
positive witness from signed transfer. -/
def exactPattern (z : Self ho) (x : ι → O) : Pattern ι where
  lt i j := x i < x j
  move w i j := atPoint z w (x i) = x j

theorem probes_of_signed (z : Self ho) (z' : Self ho')
    (incl : ∀ Q : Pattern ι, Observes Cmp z W Q → Observes Cmp' z' W Q)
    (P : Pattern ι) (t : Probe W ι) :
    HasProbe z P t → HasProbe z' P t := by
  rintro ⟨x,pos,h⟩
  obtain ⟨y,sy⟩ := incl (exactPattern z x)
    ⟨x,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  have ord (i j) : y i < y j ↔ x i < x j := sy.1 i j
  have eq (a) (ha : a ∈ W) (i j) :
      atPoint z' a (y i) = y j ↔ atPoint z a (x i) = x j := sy.2 a ha i j
  refine ⟨y,⟨fun i j l => ?_,fun a ha i j m => (eq a ha _ _).mpr (pos.move _ ha _ _ m)⟩,?_⟩
  · exact le_of_not_gt fun bad => (pos.order i j l).not_gt ((ord j i).mp bad)
  · rcases t with ⟨i,j⟩|⟨a,i,j⟩
    · intro lt e
      have l := (pos.order i j (.inl lt)).lt_of_ne (h lt)
      exact ((ord i j).mpr l).ne e
    · exact fun n e => h n ((eq _ a.prop i j).mp e)

/-- Exact reduction of signed inclusion, for *fixed* arity and word set,
to the transfer of positive equations with one required disequality. -/
theorem signed_iff_probes (z : Self ho) (z' : Self ho') [Finite ι] (hW : W.Finite) :
    (∀ P : Pattern ι, Observes Cmp z W P → Observes Cmp' z' W P) ↔
    (∀ (P : Pattern ι) (t : Probe W ι), HasProbe z P t → HasProbe z' P t) := by
  refine ⟨probes_of_signed z z',fun transfer P obs => ?_⟩
  exact (observes_iff_probes z' hW).mpr fun t => transfer P t ((observes_iff_probes z hW).mp obs t)

#print axioms signed_iff_probes
end LogicUnity.CrossRepo.CodexRecoverJoin
