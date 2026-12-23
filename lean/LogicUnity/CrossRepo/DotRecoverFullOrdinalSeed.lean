import LogicUnity.CrossRepo.DotRecoverFullOnePointReduction
import LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing
import Mathlib.SetTheory.Ordinal.Arithmetic
namespace LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed
open Ordinal Order Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullOnePointReduction DotRecoverFullStrictSuperposition
universe u
variable {o : Ordinal.{u}} {K : Type}
variable (S : ClosedAction K (Set.Iio o)) (N : ℕ→(Set.Iio o))

/-- Named cofinal cuts supply closure under ordinary ordinal
arithmetic. No inaccessible or regularity assumption on the
ambient limit itself is required. -/
structure CutData (N : ℕ → Set.Iio o) where
  cofinal : ∀ x : (Set.Iio o),∃ n,x<N n
  mono : Monotone N
  omega : ∀ n,ω<(N n).val
  prelimit : ∀ n,IsSuccPrelimit (N n).val
  plus : ∀ n {a b : Ordinal.{u}},a<(N n).val→b<(N n).val→a+b<(N n).val
  times : ∀ n {a b : Ordinal.{u}},a<(N n).val→b<(N n).val→a*b<(N n).val
namespace CutData
variable {N} (D : CutData N)
include D
theorem rank_prelimit : IsSuccPrelimit o := by
  rw [isSuccPrelimit_iff_succ_lt]
  intro a H
  obtain ⟨n,L⟩:=D.cofinal ⟨a,H⟩
  exact (D.prelimit n).succ_lt L |>.trans (N n).prop
def natO (n : ℕ) : (Set.Iio o) := ⟨n,(natCast_lt_omega0 n).trans ((D.omega 0).trans (N 0).prop)⟩
def omegaO : (Set.Iio o) := ⟨ω,(D.omega 0).trans (N 0).prop⟩
theorem both (a b : (Set.Iio o)) : ∃ n,a<N n∧b<N n := by
  obtain ⟨n,A⟩:=D.cofinal a
  obtain ⟨m,B⟩:=D.cofinal b
  exact ⟨max n m,A.trans_le (D.mono (le_max_left ..)),B.trans_le (D.mono (le_max_right ..))⟩
noncomputable def addO (a b : (Set.Iio o)) : (Set.Iio o) :=
  ⟨a.val+b.val,by obtain ⟨n,A,B⟩:=D.both a b;exact (D.plus n A B).trans (N n).prop⟩
noncomputable def mulO (a b : (Set.Iio o)) : (Set.Iio o) :=
  ⟨a.val*b.val,by obtain ⟨n,A,B⟩:=D.both a b;exact (D.times n A B).trans (N n).prop⟩
def next (a : (Set.Iio o)) : (Set.Iio o) := ⟨Order.succ a.val,D.rank_prelimit.succ_lt a.prop⟩
noncomputable def base (x : (Set.Iio o)) : (Set.Iio o) := D.mulO D.omegaO (D.next x)
theorem next_eq (a : (Set.Iio o)) : D.next a=D.addO a (D.natO 1) := by
  apply Subtype.ext
  change Order.succ a.val=a.val+(1:ℕ)
  simpa using Order.succ_eq_add_one a.val
theorem next_mono : StrictMono D.next := fun a b H=>show Order.succ a.val<Order.succ b.val from succ_strictMono (show a.val<b.val from H)
theorem base_mono : StrictMono D.base :=
  fun _ _ H=>(isNormal_mul_right omega0_pos).strictMono (D.next_mono H)
theorem next_iff (a b : (Set.Iio o)) : a<b↔D.next a≤b := (Order.succ_le_iff (a:=a.val) (b:=b.val)).symm
theorem rise (a : (Set.Iio o)) : a<D.next a := Order.lt_succ a.val
theorem beneath (x : (Set.Iio o)) (n : ℕ) (H : x<N n) : D.next (D.base x)≤N n := by
  apply le_of_lt
  apply (D.prelimit n).succ_lt
  exact D.times n (D.omega n) ((D.prelimit n).succ_lt H)
theorem reflects (x : (Set.Iio o)) (n : ℕ) (H : D.next (D.base x)≤N n) : x<N n := by
  have B : x≤D.base x := (D.rise x).le.trans (Ordinal.le_mul_right _ omega0_pos)
  exact B.trans_lt ((D.rise (D.base x)).trans_le H)

end CutData

/-- The only extra arithmetic requirements on the original
maps are elementary preservation of ordinal operations. -/
structure Arithmetic (S : ClosedAction K (Set.Iio o)) (D : CutData N) : Prop where
  nat : ∀ a n,S.act.act a (D.natO n)=D.natO n
  omega : ∀ a,S.act.act a D.omegaO=D.omegaO
  plus : ∀ a x y,S.act.act a (D.addO x y)=D.addO (S.act.act a x) (S.act.act a y)
  times : ∀ a x y,S.act.act a (D.mulO x y)=D.mulO (S.act.act a x) (S.act.act a y)
variable {N} (D : CutData N) {S} (A : Arithmetic N S D)
include A
theorem image_next (a : K) (x : (Set.Iio o)) : S.act.act a (D.next x)=D.next (S.act.act a x) := by
  rw [D.next_eq,A.plus,A.nat,←D.next_eq]
theorem image_base (a : K) (x : (Set.Iio o)) : S.act.act a (D.base x)=D.base (S.act.act a x) := by
  unfold CutData.base
  rw [A.times,A.omega,image_next D A]

/-- The omega tail is cofinal in the base, and its image is
the same omega tail. This establishes actual continuity at
every encoded base without a general normality hypothesis. -/
theorem base_continuous (a : K) (x : (Set.Iio o)) :
    lowerImage S.act a (D.base x)=S.act.act a (D.base x) := by
  apply le_antisymm (lower_bound _ _ _)
  classical
  by_contra! L
  let y := lowerImage S.act a (D.base x)
  rw [image_base D A] at L
  change y.val<ω*Order.succ (S.act.act a x).val at L
  rw [Order.succ_eq_add_one,mul_add,mul_one] at L
  obtain ⟨d,dW,B⟩:=(Ordinal.lt_add_iff omega0_ne_zero).mp L
  obtain ⟨n,rfl⟩:=Ordinal.lt_omega0.mp dW
  let t := D.addO (D.mulO D.omegaO x) (D.natO n)
  have T : t<D.base x := by
    change ω*x.val+(n:Ordinal.{u})<ω*Order.succ x.val
    rw [Order.succ_eq_add_one,mul_add,mul_one]
    exact (Ordinal.isNormal_add_right _).strictMono (natCast_lt_omega0 n)
  have E : (S.act.act a t).val=ω*(S.act.act a x).val+(n:Ordinal.{u}) := by
    unfold t
    rw [A.plus,A.times,A.omega,A.nat]
    rfl
  have F : S.act.act a t<y := (lower_spec _ _ _ _).mp le_rfl t T
  exact (show (S.act.act a t).val<y.val from F).not_ge (E.symm ▸ B)

noncomputable def encoding : SeedEncoding S N where
  base := D.base
  next := D.next
  base_mono := D.base_mono
  next_mono := D.next_mono
  next_iff := D.next_iff
  rise := D.rise
  image := image_base D A
  continuous := base_continuous D A
  below := D.beneath
  reflects_below := D.reflects

open DotRecoverFullOrdinalPairing in
noncomputable def pairing : Pairing S.act.act where
  pair x y := D.mulO (D.next x) (D.next y)
  left y := fun x x' L=>pair_left y.val L
  right x := fun y y' L=>pair_right x.val L
  image a x y := by rw [A.times,image_next D A,image_next D A]

#print axioms base_continuous
#print axioms encoding
#print axioms pairing
end LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed
