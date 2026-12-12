import LogicUnity.CrossRepo.TowerShift
import LogicUnity.CrossRepo.TowerEval
import LogicUnity.CrossRepo.TowerCover

/-! Exact endpoints and finite range coverage for iterated epsilon shifts. -/
namespace LogicUnity.CrossRepo
open Ordinal Order Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem towerShift_top {p x : O} (pe : ε_ p=p) (xe : ε_ x=x) (px : p<x) (n : ℕ) :
    liftEps (towerShift p x n) (epsStage p n) = epsStage x n := by
  induction n with
  | zero =>
    let i : EpsilonAtom := ⟨p,by simpa only [pe] using omega0_opow_epsilon p⟩
    exact (liftEps_atom _ i).trans ((towerShift_spec pe xe px 0).2.2.2 i rfl)
  | succ n ih =>
    obtain ⟨hm,he,_⟩ := towerShift_spec pe xe px n
    let i : EpsilonAtom := ⟨ε_ (epsStage p n + 1),omega0_opow_epsilon _⟩
    refine (liftEps_atom _ i).trans ((towerShift_succ p x n (epsStage p n + 1)).trans ?_)
    rw [liftEps_add hm he,ih,liftEps_one,epsStage]

/-- One threshold below x works for all atoms of a finite sample, including
the endpoint. At each successor step, collect the supports of all indices
before selecting the threshold for the preceding stage. -/
theorem towerShift_cover {x : O} (xe : ε_ x=x) (n : ℕ) (S : Finset EpsilonAtom)
    (small : ∀ i ∈ S, i.val ≤ epsStage x n) :
    ∃ z<x, ∀ p, ε_ p=p → z<p → p<x → ∀ i ∈ S,
      ∃ j : EpsilonAtom, j.val ≤ epsStage p n ∧ towerShift p x n j=i.val := by
  induction n generalizing S with
  | zero =>
    let T := S.filter fun i => i.val < x
    have xp : 0<x := (Ordinal.epsilon_pos x).trans_eq xe
    refine ⟨T.sup Subtype.val,(Finset.sup_lt_iff xp).mpr (fun _ h => (Finset.mem_filter.mp h).2),?_⟩
    intro p pe zp px i hi
    obtain ⟨low,top⟩ := (towerShift_spec pe xe px 0).2.2
    rcases (show i.val ≤ x from small i hi).eq_or_lt with eq|lt
    · let j : EpsilonAtom := ⟨p,by simpa only [pe] using omega0_opow_epsilon p⟩
      exact ⟨j,le_rfl,(top j rfl).trans eq.symm⟩
    · have ip : i.val < p := (Finset.le_sup (f:=Subtype.val)
        (show i ∈ T from Finset.mem_filter.mpr ⟨hi,lt⟩)).trans_lt zp
      exact ⟨i,ip.le,low i ip⟩
  | succ n ih =>
    choose A hA using fun i : EpsilonAtom => epsilon_in_range i.property
    let T := S.biUnion fun i => (EpsTerm.code (A i)).support
    have bound : ∀ j ∈ T, j.val ≤ epsStage x n := by
      intro j hj
      obtain ⟨i,hi,ji⟩ := Finset.mem_biUnion.mp hj
      have le : A i ≤ epsStage x n + 1 :=
        (isNormal_veblen 1).strictMono.le_iff_le.mp ((hA i).trans_le (small i hi))
      have ja := EpsTerm.atom_le_val _ (EpsTerm.code_valid (A i)) ji
      rw [EpsTerm.val_code] at ja
      by_contra! lt
      have bad := (epsilon_is_limit j.property).isSuccPrelimit.succ_lt lt
      rw [succ_eq_add_one] at bad
      exact bad.not_ge (ja.trans le)
    obtain ⟨z,zx,cover⟩ := ih T bound
    refine ⟨z,zx,?_⟩
    intro p pe zp px i hi
    obtain ⟨hm,he,_⟩ := towerShift_spec pe xe px n
    obtain ⟨v,hv⟩ := liftEps_cover hm he (u:=A i) (by
      intro k hk
      obtain ⟨j,_,hj⟩ := cover p pe zp px k (Finset.mem_biUnion.mpr ⟨i,hi,hk⟩)
      exact ⟨j,hj⟩)
    let j : EpsilonAtom := ⟨ε_ v,omega0_opow_epsilon _⟩
    have eq : towerShift p x (n+1) j=i.val := by
      rw [show j = ⟨ε_ v,omega0_opow_epsilon _⟩ from rfl,towerShift_succ,hv]
      exact hA i
    refine ⟨j,?_,eq⟩
    obtain ⟨mono,eps,_⟩ := towerShift_spec pe xe px (n+1)
    apply (liftEps_mono mono eps).le_iff_le.mp
    rw [liftEps_atom,eq,towerShift_top pe xe px]
    exact small i hi

end LogicUnity.CrossRepo
