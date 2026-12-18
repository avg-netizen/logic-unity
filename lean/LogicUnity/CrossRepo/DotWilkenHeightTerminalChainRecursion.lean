import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.DotWilkenHeightBeyondCycles

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel2 rel2_le_rel1 proper_rel1_dvd)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnChainVeblenCube
open Alexander313.Carlson (coreBound)

def RelativeChainTop (ρ : O) (n : ℕ) (t : O) : Prop :=
  ∃ f : Fin (n+2)→O, StrictMono f ∧ (∀ i j,i≤j → rel2 ρ (f i) (f j)) ∧
    f nativeChainLast=t

theorem proper_rel2_target_dvd {ρ x y : O} (p : 0<ρ) (xy : x<y)
    (r : rel2 ρ x y) : ρ∣y := by
  by_contra n
  let j := y/ρ
  have E : ρ*j+y%ρ=y := Ordinal.div_add_mod y ρ
  have m : 0<y%ρ := by
    apply pos_iff_ne_zero.2
    intro z
    rw [z,add_zero] at E
    exact n ⟨j,E.symm⟩
  exact no_rel2_in_cell p xy
    ((lt_add_of_pos_right _ m).trans_eq E)
    (E.symm.trans_lt ((add_lt_add_iff_left _).2 (Ordinal.mod_lt y p.ne'))) r

theorem relative_chain_positive_grid {ρ : O} (p : 0<ρ) {n : ℕ}
    {f : Fin (n+2)→O} (M : StrictMono f) (R : ∀ i j,i≤j → rel2 ρ (f i) (f j)) :
    ∀ i, 0<f i ∧ ρ∣f i := by
  let a : Fin (n+2) := nativeChainFirst
  have f0 : f a<f (nativeChainLast (n:=n)) := M (nativeChainFirst_lt_last n)
  have edge := R a nativeChainLast (nativeChainFirst_le _)
  have ad := proper_rel1_dvd p f0 (rel2_le_rel1 edge)
  have ap := strict_rel1_pos p f0 (rel2_le_rel1 edge)
  intro i
  refine ⟨ap.trans_le (M.monotone (nativeChainFirst_le _)),?_⟩
  rcases (nativeChainFirst_le i).lt_or_eq with lt|eq
  · exact proper_rel2_target_dvd p (M lt) (R a i lt.le)
  · exact eq ▸ ad

/-- The canonical native chain's actual terminal chart contains a true
relative chain one point shorter. The native wall is also the last
native row-two point of that ν root. -/
theorem terminal_data_for_native_chain {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    let α := nativeChainIndex (n+1)
    let v := nuVal R α (muVal R α)
    (ω:O)^α=α ∧ lh2 R v=lhVal α ∧
      RelativeChainTop α n (lowerChart R α v (lhVal α)) := by
  obtain ⟨f,F,fm⟩ := nativeChain_at_canonical_top hR (n+1)
  let α := nativeChainIndex (n+1)
  let k := kappaVal R α
  let ξ := muVal R α
  let v := nuVal R α ξ
  let d := lhVal α
  have aa : α<A := nativeChainIndex_lt_A _
  have last : f (nativeChainLast (n:=n+1))=d :=
    fm.trans (lhVal_valueIndex (chainCanon (N:=(n+1)+2) (by omega))).symm
  have outer := F.2 (nativeChainFirst (n:=n+1)) nativeChainLast (nativeChainFirst_le _)
  have first : k≤f nativeChainFirst := by
    change kappaVal R α≤_
    rw [kappaVal_eq_root_lhVal R aa]
    change RnKappaIndex.root (R 1) d≤_
    rw [←last]
    exact RnKappaIndex.root_le_of (RnSerialCalibration.rows2_rows1 hR outer)
  obtain ⟨ep,allD⟩ := normalized_chain_component hR F fm aa first last.le
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have V := nuVal_mem_nuSet hR a1 aa ai (show ξ≤muVal R α from le_rfl)
  have Bd : d∈blockJBar R α ξ := by
    unfold blockJBar
    rw [if_neg (lt_irrefl _)]
    exact ⟨V.1.2,le_rfl⟩
  have first' : v≤f nativeChainFirst := le_of_not_gt (fun h=>
    native_no_external_second_bar hR aa ep le_rfl h Bd (last ▸ outer))
  have point (i : Fin ((n+1)+2)) : f i∈blockJBar R α ξ :=
    bar_down Bd (first'.trans (F.1.monotone (nativeChainFirst_le _)))
      ((F.1.monotone (nativeChain_le_last i)).trans_eq last)
  have dd : k∣d := last ▸ allD nativeChainLast
  have hd := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai (show ξ≤muVal R α from le_rfl)).1
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai le_rfl).2 ⟨Bd,dd⟩)).1.2
  have lh : lh2 R v=d := ((nuVal_le_lh2_le_lhVal hR a1 aa ai le_rfl).2.1).antisymm hd
  let t (i : Fin (n+2)) := lowerChart R α v (f i.succ)
  have E (i : Fin (n+2)) : liftChart R α v (t i)=f i.succ :=
    (expand_root hR aa ep V.2.1 (bar_left (point i.succ)) (allD _) id).1
  have pos (i : Fin (n+2)) : 0<t i := by
    apply (chart_strictMono (v:=v) hR aa ep).lt_iff_lt.1
    rw [chart_zero R hR,E i]
    exact first'.trans_lt (F.1 (show nativeChainFirst < i.succ from Nat.succ_pos _))
  have B (i : Fin (n+2)) : liftChart R α (nuVal R α ξ) (t i)∈blockJBar R α ξ :=
    (E i).symm ▸ point i.succ
  refine ⟨ep,lh,⟨t,?_ ,?_ ,?_⟩⟩
  · intro i j xy
    exact (chart_strictMono (v:=v) hR aa ep).lt_iff_lt.1
      ((E i).trans_lt ((F.1 (Fin.succ_lt_succ_iff.2 xy)).trans_eq (E j).symm))
  · intro i j xy
    apply (chart_order_reduction_bar hR aa ep le_rfl (pos i) (B j)
      (bar_inside_core hR aa ep le_rfl (B j))).2.2
    change R 2 (liftChart R α v (t i)) (liftChart R α v (t j))
    rw [E,E]
    exact F.2 _ _ (Fin.succ_le_succ_iff.2 xy)
  · change lowerChart R α v (f (nativeChainLast (n:=n)).succ)=lowerChart R α v d
    have J : (nativeChainLast (n:=n)).succ=nativeChainLast (n:=n+1) := by
      apply Fin.ext
      rfl
    rw [J,last]


theorem chainValue_le_lift_relative_top {R : Rows} (hR : presents (·≤2) false R)
    {α t : O} {n : ℕ} (aa : α<A) (ep : (ω:O)^α=α) (F : RelativeChainTop α n t)
    (cap : liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))) :
    chainValue ((n+1)+2)≤liftChart R α (nuVal R α (muVal R α)) t := by
  obtain ⟨f,S,E,last⟩ := F
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  let ξ := muVal R α
  let v := nuVal R α ξ
  let k := kappaVal R α
  have H (i : Fin (n+2)) : ∃ j, f i=α*j := (relative_chain_positive_grid p S E i).2
  choose g G using H
  have gg (i : Fin (n+2)) : 0<g i := by
    apply pos_iff_ne_zero.2
    intro z
    exact (relative_chain_positive_grid p S E i).1.ne' (by simpa only [z,mul_zero] using G i)
  have lift (i : Fin (n+2)) : liftChart R α v (f i)=v+k*g i := by
    rw [G i,←add_zero (α*g i),lift_mul_add p,kappaVal_zero hR,add_zero]
  have le (i : Fin (n+2)) : liftChart R α v (f i)≤liftChart R α v t :=
    (chart_strictMono (v:=v) hR aa ep).monotone
      ((S.monotone (nativeChain_le_last i)).trans_eq last)
  have D : GridChainBelow R (liftChart R α v t+1) (n+1) := by
    refine ⟨α,aa,ep,ξ,le_rfl,g,?_,?_,?_⟩
    · intro i j ij
      exact (mul_lt_mul_iff_right₀ p).1 ((G i).symm.trans_lt ((S ij).trans_eq (G j)))
    · intro i
      exact ⟨gg i,(lift i).symm.trans_le ((le i).trans cap),
        (lift i).symm.trans_lt ((le i).trans_lt (lt_add_one _))⟩
    · intro i j le
      rw [←G i,←G j]
      exact E i j le
  exact Order.le_of_lt_succ (chainValue_lt_of_gridChain hR D)

theorem native_terminal_chain_exact_relative_minimum {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    let α := nativeChainIndex (n+1)
    let v := nuVal R α (muVal R α)
    IsLeast {t : O | RelativeChainTop α n t} (lowerChart R α v (lhVal α)) := by
  let α := nativeChainIndex (n+1)
  let ξ := muVal R α
  let v := nuVal R α ξ
  let d := lhVal α
  let T := lowerChart R α v d
  have aa : α<A := nativeChainIndex_lt_A _
  obtain ⟨ep,lh,F⟩ := terminal_data_for_native_chain hR n
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have V := nuVal_mem_nuSet hR a1 aa ai (show ξ≤muVal R α from le_rfl)
  change lh2 R v=d at lh
  have D : kappaVal R α∣d :=
    lh ▸ (nuVal_le_lh2_le_lhVal hR a1 aa ai (show ξ≤muVal R α from le_rfl)).2.2
  have chartT : liftChart R α v T=d :=
    (expand_root hR aa ep V.2.1 V.1.2 D id).1
  refine ⟨F,?_⟩
  intro t ht
  by_contra! small
  have small' := (chart_strictMono (v:=v) hR aa ep small).trans_eq chartT
  have cap : liftChart R α v t≤lh2 R v := small'.le.trans_eq lh.symm
  have res := chainValue_le_lift_relative_top hR aa ep ht cap
  have exact : d=chainValue ((n+1)+2) := lhVal_valueIndex _
  exact small'.not_ge (exact.trans_le res)

/-- The outer α of a canonical chain is the first native epsilon
component whose terminal chart admits the shorter relative chain.
The order of the component indices, not just one successful realization,
provides the minimality. -/
theorem native_chain_first_terminal_host {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    IsLeast {α : O | α<A ∧ (ω:O)^α=α ∧
      ∃ t, RelativeChainTop α n t ∧
        liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))}
      (nativeChainIndex (n+1)) := by
  let α := nativeChainIndex (n+1)
  let ξ := muVal R α
  let v := nuVal R α ξ
  let d := lhVal α
  let T := lowerChart R α v d
  have aa : α<A := nativeChainIndex_lt_A _
  obtain ⟨ep,lh,F⟩ := terminal_data_for_native_chain hR n
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have V := nuVal_mem_nuSet hR a1 aa ai (show ξ≤muVal R α from le_rfl)
  change lh2 R v=d at lh
  have D : kappaVal R α∣d :=
    lh ▸ (nuVal_le_lh2_le_lhVal hR a1 aa ai (show ξ≤muVal R α from le_rfl)).2.2
  have chartT : liftChart R α v T=d :=
    (expand_root hR aa ep V.2.1 V.1.2 D id).1
  refine ⟨⟨aa,ep,T,F,chartT.trans_le lh.symm.le⟩,?_⟩
  intro β hβ
  obtain ⟨ba,E,t,F',B⟩ := hβ
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have Z := chainValue_le_lift_relative_top hR ba E F' B
  have H := (nuVal_le_lh2_le_lhVal hR b1 ba bi (show muVal R β≤muVal R β from le_rfl)).2.1
  exact le_of_not_gt (fun gt=>(lhVal_strictMono gt aa).not_ge
    ((lhVal_valueIndex (chainCanon (N:=(n+1)+2) (by omega))).trans_le (Z.trans (B.trans H))))

#print axioms relative_chain_positive_grid
#print axioms terminal_data_for_native_chain
#print axioms native_terminal_chain_exact_relative_minimum
#print axioms native_chain_first_terminal_host
end LogicUnity.CrossRepo.DotWilkenHeight
