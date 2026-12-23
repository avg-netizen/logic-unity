import LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation
import LogicUnity.CrossRepo.DotRecoverFullClosureAge
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullAgePalette
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open DotRecoverFullAtlasTruncation DotRecoverFullCompositionAge
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o

/-- No finite atlas level can change under sufficiently large
literal restricted-rank agreement of the generator. This
works pointwise on the SAME ambient ordinal set, including
points above the named cap. -/
theorem atlas_locally_constant (u : Self ho) (n : ℕ) :
    ∃ d : O,∀ v : Self ho,EqualBelow d u v→Atlas u n=Atlas v n := by
  classical
  let cs := RealizeQiComparison.numeral n ::
    (Finset.univ.toList.map fun a : Letters n=>RealizeQiComparison.pure (AppDyadicCritical.shiftWord a.val))
  obtain ⟨d,D⟩:=finite_bound u cs (gamma Alg u n)
  refine ⟨d,?_⟩
  intro v H
  have G : gamma Alg u n=gamma Alg v n := by
    have Q := (D v H (RealizeQiComparison.numeral n) (by simp [cs])).2
    have U := RealizeQiUniversality.critical (levelled u) u (universeLaws ho) (RealizeQiComparison.numeral n)
    have V := RealizeQiUniversality.critical (levelled u) v (universeLaws ho) (RealizeQiComparison.numeral n)
    rw [RealizeQiComparison.index_numeral] at U V
    exact U.symm.trans (Q.trans V)
  have E (x : O) : sig u n x=sig v n x := by
    by_cases X : x<gamma Alg u n
    · have Q (a : Letters n) : output u n a x=output v n a x := by
        let c := RealizeQiComparison.pure (AppDyadicCritical.shiftWord a.val)
        have M : c∈cs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,by simp,rfl⟩)
        have B := (D v H c M).1.act X
        rw [RealizeQiUniversality.eval_pure (C:=Cmp) (j:=u),RealizeQiUniversality.eval_pure (C:=Cmp) (j:=v)] at B
        exact B
      apply Prod.ext
      · funext a
        change decide (output u n a x<gamma Alg u n)=decide (output v n a x<gamma Alg v n)
        apply decide_eq_decide.mpr
        rw [Q,G]
      · funext a b
        change decide (output u n a x<output u n b x ∧ output u n a x<gamma Alg u n ∧ output u n b x<gamma Alg u n)=
          decide (output v n a x<output v n b x ∧ output v n a x<gamma Alg v n ∧ output v n b x<gamma Alg v n)
        apply decide_eq_decide.mpr
        rw [Q a,Q b,G]
    · have U (a : Letters n) : ¬output u n a x<gamma Alg u n :=
        fun L=>X (((Alg).act_strictMono _).le_apply.trans_lt L)
      have V (a : Letters n) : ¬output v n a x<gamma Alg v n :=
        fun L=>X (((Alg).act_strictMono _).le_apply.trans_lt (G.symm ▸ L))
      apply Prod.ext
      · funext a
        simp [sig,U,V]
      · funext a b
        simp [sig,U,V]
  ext t
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x,(E x).symm⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,E x⟩

/-- A finitely or infinitely many-generated syntax; only the
finite root family will be used for the limit result. -/
inductive Multi (J : Type) where
  | gen (i : J)
  | app (a b : Multi J)
  | comp (a b : Multi J)
variable {J : Type} (root : J → Self ho)
noncomputable def evalMulti : Multi J → Self ho
  | .gen i => root i
  | .app a b => (Alg).app (evalMulti a) (evalMulti b)
  | .comp a b => (Cmp).comp (evalMulti a) (evalMulti b)
noncomputable def select : Multi J → J
  | .gen i => i
  | .app _ b => select b
  | .comp a b => if (Alg).crit (evalMulti root b)<(Alg).crit (evalMulti root a) then select b else select a

/-- A term formed from any family of roots has precisely one
of the original roots' full observation ages. No new age can
be made by mixing them with application and composition. -/
theorem multi_age {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) (w : Multi J) :
    Observes Cmp (evalMulti root w) W P↔Observes Cmp (root (select root w)) W P := by
  classical
  induction w with
  | gen i => rfl
  | app a b A B => exact (app_observes_iff _ _ F P).trans B
  | comp a b A B =>
    rw [evalMulti,composition_age _ _ F P,select]
    split <;> assumption

theorem atlas_eq_of_age (u v : Self ho)
    (H : ∀ (I : Type) [Finite I] (W : Set Code), W.Finite → ∀ P : Pattern I,
      Observes Cmp u W P↔Observes Cmp v W P) (n : ℕ) : Atlas u n=Atlas v n := by
  apply Set.Subset.antisymm
  · exact atlas_of_age u v (graph_of_observes u v (fun I _ W F P=>(H I W F P).mp)) n
  · exact atlas_of_age v u (graph_of_observes v u (fun I _ W F P=>(H I W F P).mpr)) n

theorem multi_atlas (w : Multi J) (n : ℕ) :
    Atlas (evalMulti root w) n=Atlas (root (select root w)) n :=
  atlas_eq_of_age _ _ (fun I _ W F P=>multi_age root F P w) n

/-- FINITE PALETTE CONSERVATION: even taking bounded-rank
limits of expressions in finitely many actual roots cannot
create a new full finite observation age. A finite atlas
level is locally constant, and the finite inverse system
then selects a single root that agrees at every level.
No actual iterability or rank-continuity assumption. -/
theorem closure_palette [Fintype J] (u : Self ho)
    (H : ∀ d : O,∃ w : Multi J,EqualBelow d u (evalMulti root w)) :
    ∃ i : J,∀ n,Atlas u n=Atlas (root i) n := by
  classical
  have At (n : ℕ) : ∃ i : J,Atlas u n=Atlas (root i) n := by
    obtain ⟨d,D⟩:=atlas_locally_constant u n
    obtain ⟨w,W⟩:=H d
    exact ⟨select root w,(D _ W).trans (multi_atlas root w n)⟩
  by_contra! N
  choose k K using N
  let n := Finset.univ.sup k
  obtain ⟨i,E⟩:=At n
  have L : k i≤n := Finset.le_sup (f:=k) (Finset.mem_univ i)
  apply K i
  rw [atlas_truncate u L,atlas_truncate (root i) L,E]

/-- A full observation class, not just equality of a
collection of signatures, belongs to the finite palette. -/
theorem closure_palette_age [Fintype J] (u : Self ho)
    (H : ∀ d : O,∃ w : Multi J,EqualBelow d u (evalMulti root w)) :
    ∃ i : J,∀ (I : Type) [Finite I] (W : Set Code),W.Finite → ∀ P : Pattern I,
      Observes Cmp u W P↔Observes Cmp (root i) W P := by
  obtain ⟨i,A⟩:=closure_palette root u H
  refine ⟨i,?_⟩
  have U : GraphAgeTransfer (actualCore u).act (actualCore (root i)).act :=
    (atlas_iff u (root i)).mpr (fun n=>(A n).subset)
  have V : GraphAgeTransfer (actualCore (root i)).act (actualCore u).act :=
    (atlas_iff (root i) u).mpr (fun n=>(A n).symm.subset)
  intro I _ W F P
  exact ⟨observes_of_graph u _ U F,observes_of_graph _ u V F⟩

#print axioms atlas_locally_constant
#print axioms multi_age
#print axioms closure_palette_age
end LogicUnity.CrossRepo.DotRecoverFullAgePalette
