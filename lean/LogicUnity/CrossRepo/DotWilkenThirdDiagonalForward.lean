import LogicUnity.CrossRepo.DotWilkenThirdDiagonalClosed
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalForward
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalBoundary
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000


open FiniteArityVeblen (Sec sec_props)
open RnTernaryVeblen
theorem plane_zero (n : ℕ) : plane n 0=tower n := by
  funext i
  exact congrFun (veblenWith_zero _) i

theorem section_normal (n : ℕ) : IsNormal (fun δ=>plane n δ 0) := by
  apply isNormal_veblenWith_zero (tower_normal n)
  rw [←plane_zero n]
  exact (one_lt_of_eps (plane_eps n 0 0)).pos

theorem tower_step (n : ℕ) :
    tower (n+1)=deriv (fun δ=>plane n δ 0) := by
  rw [tower,Nat.cast_succ,←add_assoc,sec_eq_rangeHierarchy,
    LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,←sec_eq_rangeHierarchy]
  rfl

theorem plane_next (n : ℕ) (δ a : O) :
    a∈Set.range (plane n (δ+1)) ↔ plane n δ a=a := by
  constructor
  · intro H
    exact (mem_range_veblenWith (tower_normal n) (lt_add_one δ).bot_lt.ne').1 H δ (lt_add_one δ)
  · intro F
    apply (mem_range_veblenWith (tower_normal n) (lt_add_one δ).bot_lt.ne').2
    intro q L
    rcases lt_add_one_iff.1 L |>.lt_or_eq with L|rfl
    · exact (mem_range_veblenWith (tower_normal n) (zero_le.trans_lt L).ne').1
        (show a∈Set.range (plane n δ) from ⟨a,F⟩) q L
    · exact F

/-- Forward inclusion is sufficient: a strictly increasing extraction into
the true Veblen branch cannot place the arithmetic position before its
position among native hosts. This avoids any reverse μ premise. -/
theorem position_le_coordinate {S : Set O} {a j i : O} {f : O→O} (F : StrictMono f)
    (c : {b : O // b≤a ∧ b∈S})
    (e : {b : O // b≤a ∧ b∈S} ≃o Set.Iio j)
    (X : f i=c.1) (H : ∀ (b : O), b ≤ a → b ∈ S → b ∈ Set.range f) : (e c).1 ≤ i := by
  let p (u : Set.Iio (e c).1) : Set.Iio j := ⟨u.1,(show u.1 < (e c).1 from u.2).trans (show (e c).1 < j from (e c).2)⟩
  let b (u : Set.Iio (e c).1) := e.symm (p u)
  have bc (u : Set.Iio (e c).1) : b u<c := by
    apply e.strictMono.lt_iff_lt.1
    rw [show e (b u)=p u from e.apply_symm_apply _]
    exact u.2
  let g (u : Set.Iio (e c).1) := Classical.choose (H (b u).1 (b u).2.1 (b u).2.2)
  have G (u : Set.Iio (e c).1) : f (g u)=(b u).1 := Classical.choose_spec (H (b u).1 (b u).2.1 (b u).2.2)
  let g' (u : Set.Iio (e c).1) : Set.Iio i :=
    ⟨g u,F.lt_iff_lt.1 ((G u).trans_lt ((show (b u).1<c.1 from bc u).trans_eq X.symm))⟩
  have M : StrictMono g' := by
    intro u v U
    change g u<g v
    apply F.lt_iff_lt.1
    rw [G u,G v]
    exact e.symm.strictMono (show p u<p v from U)
  let z : (· < · : Set.Iio (e c).1 → Set.Iio (e c).1 → Prop) ↪r
      (· < · : Set.Iio i → Set.Iio i → Prop) :=
    {toFun := g',inj' := M.injective,map_rel_iff' := M.lt_iff_lt}
  have Q := z.ordinal_type_le
  let T (x : O) : Set.Iio x ≃o ULift.{1,0} x.ToType :=
    { toFun := fun x => ULift.up (Ordinal.ToType.mk x)
      invFun := fun x => Ordinal.ToType.mk.symm x.down
      left_inv := fun x => Ordinal.ToType.mk.symm_apply_apply x
      right_inv := fun x => by cases x; simp
      map_rel_iff' := fun {a b} => by
        change (Ordinal.ToType.mk a : x.ToType) ≤ Ordinal.ToType.mk b ↔ a ≤ b
        exact Ordinal.ToType.mk.map_rel_iff }
  have EQ (x : O) : Ordinal.type (· < · : Set.Iio x → Set.Iio x → Prop)=Ordinal.lift.{1,0} x := by
    rw [Ordinal.type_eq.2 ⟨(T x).toRelIsoLT⟩]
    change Ordinal.type (ULift.down ⁻¹'o (· < · : x.ToType → x.ToType → Prop)) = Ordinal.lift.{1,0} x
    rw [Ordinal.type_ulift,Ordinal.type_toType]
  rw [EQ,EQ] at Q
  exact Ordinal.lift_le.1 Q

theorem threshold_step_range {R : Rows} {a : O} {n : ℕ}
    (H : a∈nativeThreshold R (n+1))
    (F : ∀ δ<a,BandHost n R δ a→a∈Set.range (plane (n+1) δ)) :
    a∈Set.range (tower (n+1+1)) := by
  obtain ⟨AH,E,Q⟩ := H
  have EL := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have L : ∀ δ<a,plane (n+1) δ 0≤a := by
    intro δ D
    have j : bandExp n a δ≤edge a (n+1+1) := by
      rw [bandExp,edge_succ a (n+1)]
      exact (add_le_add_iff_left _).2 (modeExp_lt E D).le
    obtain ⟨i,I⟩ := F δ D ⟨D,AH,E,((isNormal_opow one_lt_omega0).monotone j).trans Q⟩
    exact ((plane_normal _ _).monotone zero_le).trans_eq I
  rw [tower_step]
  apply (mem_range_deriv (section_normal (n+1))).2
  apply ((section_normal (n+1)).strictMono.id_le a).antisymm'
  rw [(section_normal (n+1)).apply_of_isSuccLimit EL]
  exact Ordinal.iSup_le (fun i=>L i.1 i.2)

#print axioms tower_step
#print axioms position_le_coordinate
#print axioms threshold_step_range
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalForward
