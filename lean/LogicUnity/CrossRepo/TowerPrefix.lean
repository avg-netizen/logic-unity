import LogicUnity.CrossRepo.MovingPrefix
import LogicUnity.CrossRepo.TowerEval
import LogicUnity.CrossRepo.ZetaBand

/-! The stabilized tower assignment moves the cap tails on its epsilon prefix. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

noncomputable def towerMap (p x : O) (n : ℕ) (i : O) :=
  if h : (ω:O)^i=i then towerShift p x n ⟨i,h⟩ else i

theorem towerMap_atoms (p x : O) (n : ℕ) :
    atomMap (towerMap p x n) = towerShift p x n := by
  funext i
  exact dif_pos i.property

theorem towerMap_prefix {p x : O} (pe : ε_ p=p) (xe : ε_ x=x) (px : p<x) (n : ℕ) :
    MovingPrefix p x (epsStage p n) (towerMap p x n) := by
  have pf : (ω:O)^p=p := by simpa only [pe] using omega0_opow_epsilon p
  have rf : (ω:O)^epsStage p n=epsStage p n := by
    cases n with
    | zero => exact pf
    | succ n => exact omega0_opow_epsilon (epsStage p n + 1)
  obtain ⟨hm,he,low,atp⟩ := towerShift_spec pe xe px n
  refine ⟨epsStage_ge p n,rf,?_,?_,?_,?_,?_⟩
  · intro i ip
    unfold towerMap
    split_ifs with h
    · exact low ⟨i,h⟩ ip
    · rfl
  · exact (dif_pos pf).trans (atp ⟨p,pf⟩ rfl)
  · rwa [towerMap_atoms]
  · rwa [towerMap_atoms]
  · intro i ie pi ir
    obtain ⟨k,rfl⟩ := epsilon_in_range ie
    have pk : p < k :=
      (isNormal_veblen 1).strictMono.lt_iff_lt.mp (pe.trans_lt pi)
    have kp : 0 < k := zero_le.trans_lt pk
    have ki : k < ε_ k := by
      refine lt_of_le_of_ne (right_le_veblen 1 k) ?_
      intro eq
      have zle : nextZeta p ≤ k := (nextZeta_least p).2 ⟨pk,eq.symm⟩
      exact (ir.trans_lt (epsStage_lt_nextZeta p n)).not_ge (zle.trans_eq eq)
    let a : EpsilonAtom := ⟨ε_ k,omega0_opow_epsilon k⟩
    have moved : towerMap p x n (ε_ k) = ε_ (liftEps (towerShift p x n) k) :=
      (dif_pos a.property).trans ((towerShift_stable pe xe px n a ir).symm.trans
        (towerShift_succ p x n k))
    have pmap : liftEps (towerShift p x n) p = x :=
      (liftEps_atom _ ⟨p,pf⟩).trans (atp ⟨p,pf⟩ rfl)
    have kpos : 0 < liftEps (towerShift p x n) k :=
      zero_le.trans_lt (pmap.symm.trans_lt (liftEps_mono hm he pk))
    left
    refine ⟨trailingPower k,(trailingPower_le kp).trans_lt ki,⟨k,kp,rfl,rfl⟩,?_⟩
    rw [towerMap_atoms]
    exact ⟨liftEps (towerShift p x n) k,kpos,moved.symm,(liftEps_trailing hm he kp).symm⟩

end LogicUnity.CrossRepo
