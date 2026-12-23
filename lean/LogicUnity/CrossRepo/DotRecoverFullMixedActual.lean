import LogicUnity.CrossRepo.DotRecoverFullPowers
import LogicUnity.CrossRepo.DotRecoverFullMixedTail
namespace LogicUnity.CrossRepo.DotRecoverFullMixedActual
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RoadRecover
open DotRecoverFullMixedTail DotRecoverFullPowers DotRecoverFullGrid
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

def encode : Code → DotRecoverFullMixedTail.Expr
  | .gen => .gen
  | .comp a b => .comp (encode a) (encode b)
  | .app a b => .app (encode a) (encode b)

def decode : DotRecoverFullMixedTail.Expr → Code
  | .gen => .gen
  | .comp a b => .comp (decode a) (decode b)
  | .app a b => .app (decode a) (decode b)

theorem decode_encode (w : Code) : decode (encode w)=w := by
  induction w <;> simp [encode, decode, *]

noncomputable def model (z : Self ho) : Model (Set.Iio o) where
  f := (system z).f
  eval w := (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z (decode w))
  gen := rfl
  comp a b x := by rw [decode,RealizeQiSource.eval,(universeComp ho).act_comp]
  app a b x := by rw [decode,RealizeQiSource.eval,(universeAlgebra ho).act_app]

theorem code_eval (z : Self ho) (w : Code) :
    (model z).eval (encode w)=(universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w) := by
  change (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z (decode (encode w)))=_
  rw [decode_encode]

theorem code_tail (z : Self ho) (w : Code) (n : ℕ) (H : (encode w).depth≤n)
    (x : Set.Iio o) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w) ((system z).f^[n] x)=
      (system z).f^[n+(encode w).shift] x := by
  rw [←code_eval]
  exact (model z).eventual (encode w) n H x

def TailObserves (z : Self ho) {ι : Type} (W : Set Code) (n : ℕ) (P : Pattern ι) : Prop :=
  ∃ x : ι→Set.Iio o,Shows (universeComp ho) z W P (fun i=>(system z).f^[n] (x i))

theorem tail_transfer (z : Self ho) (z' : Self ho') {ι : Type} [Finite ι]
    {W : Set Code} {n : ℕ} (H : ∀ w∈W,(encode w).depth≤n) {P : Pattern ι}
    (A : TailObserves z W n P) : TailObserves z' W n P := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨s,S⟩:=A
  let t := (system z).transfer (system z') s
  have O : ∀ i j,s i<s j↔t i<t j :=
    fun i j=>((system z).transfer_order (system z') s i j).symm
  have E : ∀ k : ℕ,∀ i j,(model z).f^[k] (s i)=s j ↔ (model z').f^[k] (t i)=t j :=
    fun k i j=>((system z).transfer_edge (system z') s i j k).symm
  have T := (model z).tail_transfer (model z') (system z).mono (system z').mono s t n
    (encode '' W) (by rintro w ⟨c,C,rfl⟩;exact H c C) O E
  refine ⟨t,fun i j=>(T.1 i j).symm.trans (S.1 i j),?_⟩
  intro w Hw i j
  have K := T.2 (encode w) (Set.mem_image_of_mem encode Hw) i j
  rw [code_eval,code_eval] at K
  exact K.symm.trans (S.2 w Hw i j)

/-- The full mixed-code age agrees on all tuples in the common
power image determined by code thresholds. This is stronger
than the power-only theorem but does not include arbitrary
points outside that image. -/
theorem tail_observes_iff (z : Self ho) (z' : Self ho') {ι : Type} [Finite ι]
    {W : Set Code} {n : ℕ} (H : ∀ w∈W,(encode w).depth≤n) (P : Pattern ι) :
    TailObserves z W n P↔TailObserves z' W n P :=
  ⟨tail_transfer z z' H,tail_transfer z' z H⟩

/-- This common-image restriction is genuinely nontrivial:
compare the generator with its self-application at the first
critical point. An unlabelled two-point pattern can distinguish
this point from every point in the first image. -/
theorem proper_image_obstruction (z : Self ho) :
    ∃ P : Pattern (Fin 2),
      Observes (universeComp ho) z {Code.gen,.app .gen .gen} P ∧
      ¬TailObserves z {Code.gen,.app .gen .gen} 1 P := by
  let A := universeAlgebra ho
  let x : Fin 2→Set.Iio o := fun i=>if i=0 then A.crit z else A.act z (A.crit z)
  let P : Pattern (Fin 2) := {
    lt := fun i j=>x i<x j
    move := fun w i j=>A.act (RealizeQiSource.eval (universeComp ho) z w) (x i)=x j }
  refine ⟨P,⟨x,fun _ _=>Iff.rfl,fun _ _ _ _=>Iff.rfl⟩,?_⟩
  rintro ⟨s,S⟩
  have N : ¬P.move .gen 0 0 := by
    change ¬A.act z (x 0)=x 0
    simpa [x] using (A.crit_lt z).ne.symm
  have F : P.move (.app .gen .gen) 0 0 := by
    change A.act (A.app z z) (x 0)=x 0
    have H : A.crit z < A.crit (A.app z z) := by rw [A.crit_app];exact A.crit_lt z
    simpa [x] using A.crit_fix (A.app z z) (A.crit z) H
  have L := (S.2 (.app .gen .gen) (by simp) 0 0).mpr F
  apply N
  apply (S.2 .gen (by simp) 0 0).mp
  have K := (model z).first_image_agree (s 0)
  change A.act z ((system z).f (s 0))=A.act (A.app z z) ((system z).f (s 0)) at K
  simpa only [Function.iterate_one, RealizeQiSource.eval] using K.trans (by simpa only [Function.iterate_one,RealizeQiSource.eval,A] using L)

#print axioms code_tail
#print axioms tail_transfer
#print axioms tail_observes_iff
#print axioms proper_image_obstruction
end LogicUnity.CrossRepo.DotRecoverFullMixedActual
