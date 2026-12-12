import LogicUnity.CrossRepo.TowerBase

/-! Iterating substitution on epsilon indices. Each step enlarges the
initial segment where the assignments have stabilized. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem liftEps_atom (H : EpsilonAtom → O) (i : EpsilonAtom) : liftEps H i.val = H i := by
  rw [liftEps,EpsTerm.code_eps,EpsTerm.val]

private noncomputable def towerIndex (i : EpsilonAtom) : O :=
  (epsilon_in_range i.property).choose

private theorem towerIndex_spec (i : EpsilonAtom) : ε_ (towerIndex i) = i.val :=
  (epsilon_in_range i.property).choose_spec

/-- Start with an increasing assignment taking p to x, then act on each
epsilon index by the preceding assignment on its hereditary atoms. -/
noncomputable def towerShift (p x : O) : ℕ → EpsilonAtom → O
  | 0, i => if i.val < p then i.val else if i.val = p then x else ε_ (x + i.val)
  | n+1, i => ε_ (liftEps (towerShift p x n) (towerIndex i))

theorem towerShift_succ (p x : O) (n : ℕ) (i : O) :
    towerShift p x (n+1) ⟨ε_ i,omega0_opow_epsilon i⟩ = ε_ (liftEps (towerShift p x n) i) := by
  have eq : towerIndex ⟨ε_ i,omega0_opow_epsilon i⟩ = i :=
    (isNormal_veblen 1).strictMono.injective (towerIndex_spec _)
  rw [towerShift,eq]

theorem towerShift_spec {p x : O} (pe : ε_ p=p) (xe : ε_ x=x) (px : p<x) (n : ℕ) :
    StrictMono (towerShift p x n) ∧
    (∀ i, (ω:O)^(towerShift p x n i)=towerShift p x n i) ∧
    (∀ i, i.val<p → towerShift p x n i=i.val) ∧
    (∀ i, i.val=p → towerShift p x n i=x) := by
  have em : StrictMono (fun k : O => ε_ k) := (isNormal_veblen 1).strictMono
  induction n with
  | zero =>
    have high (i : EpsilonAtom) : x < ε_ (x + i.val) :=
      xe.symm.trans_lt (em (lt_add_of_pos_right _ (epsilon_pos i.property)))
    refine ⟨?_,?_,fun _ h => by rw [towerShift,if_pos h],
      fun _ h => by rw [towerShift,if_neg h.not_lt,if_pos h]⟩
    · intro i j hij
      change i.val < j.val at hij
      rw [towerShift,towerShift]
      rcases lt_trichotomy j.val p with jp|jp|pj
      · rwa [if_pos (hij.trans jp),if_pos jp]
      · have ip := hij.trans_eq jp
        rw [if_pos ip,if_neg jp.not_lt,if_pos jp]
        exact ip.trans px
      rw [if_neg pj.not_gt,if_neg pj.ne']
      split_ifs with ip ip'
      · exact ip.trans (px.trans (high j))
      · exact high j
      · exact em (add_lt_add_right hij x)
    · intro i
      rw [towerShift]
      split_ifs
      · exact i.property
      · simpa only [xe] using omega0_opow_epsilon x
      · exact omega0_opow_epsilon _
  | succ n ih =>
    obtain ⟨mono,eps,low,atP⟩ := ih
    refine ⟨?_,fun i => by rw [towerShift]; exact omega0_opow_epsilon _,?_,?_⟩
    · intro i j hij
      rw [towerShift,towerShift]
      apply em
      apply liftEps_mono mono eps
      apply em.lt_iff_lt.mp
      rw [towerIndex_spec,towerIndex_spec]
      exact hij
    · intro i ip
      have lt := em.lt_iff_lt.mp ((towerIndex_spec i).trans_lt (ip.trans_eq pe.symm))
      rw [towerShift]
      refine (congrArg (fun k : O => ε_ k) ?_).trans (towerIndex_spec i)
      refine (EpsTerm.val_congr_support _ ?_).trans (EpsTerm.val_code (towerIndex i))
      intro j hj
      have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
      rw [EpsTerm.val_code] at le
      exact low j (le.trans_lt lt)
    · intro i ip
      have eq : towerIndex i = i.val :=
        (em.injective (((towerIndex_spec i).trans ip).trans pe.symm)).trans ip.symm
      rw [towerShift,eq,liftEps_atom,atP i ip,xe]

/-- At the next endpoint the index may be a successor. Its epsilon
support still lies in the preceding closed interval. -/
theorem towerShift_stable {p x : O} (pe : ε_ p=p) (xe : ε_ x=x) (px : p<x) (n : ℕ)
    (i : EpsilonAtom) (h : i.val ≤ epsStage p n) :
    towerShift p x (n+1) i=towerShift p x n i := by
  induction n generalizing i with
  | zero =>
    have h₀ := (towerShift_spec pe xe px 0).2.2
    have h₁ := (towerShift_spec pe xe px 1).2.2
    change i.val ≤ p at h
    rcases h.eq_or_lt with ip|ip
    · exact (h₁.2 i ip).trans (h₀.2 i ip).symm
    · exact (h₁.1 i ip).trans (h₀.1 i ip).symm
  | succ n ih =>
    rw [epsStage] at h
    have le : towerIndex i ≤ epsStage p n + 1 :=
      (isNormal_veblen 1).strictMono.le_iff_le.mp ((towerIndex_spec i).trans_le h)
    simp only [towerShift,liftEps]
    apply congrArg (fun k : O => ε_ k)
    apply EpsTerm.val_congr_support
    intro j hj
    have ji := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
    rw [EpsTerm.val_code] at ji
    apply ih j
    by_contra! lt
    have bad := (epsilon_is_limit j.property).isSuccPrelimit.succ_lt lt
    rw [succ_eq_add_one] at bad
    exact bad.not_ge (ji.trans le)

end LogicUnity.CrossRepo
