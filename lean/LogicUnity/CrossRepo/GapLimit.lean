import LogicUnity.CrossRepo.GapShift
import LogicUnity.CrossRepo.TowerEval
import LogicUnity.CrossRepo.ShortArithmetic

/-! Stabilizing the assignments through the full interval before the next zeta point. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private theorem stage_covers {r i : O} (h : i < nextZeta r) :
    ∃ n, i ≤ epsStage r n := by
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨n,hn.le⟩

noncomputable def gapLimit (H : O → O) (r i : O) : O :=
  if h : (ω:O)^i=i ∧ r < i ∧ i < nextZeta r then
    gapShift H r (stage_covers h.2.2).choose ⟨i,h.1⟩
  else H i

private theorem gapLimit_at_stage {H : O→O} {r : O}
    (hm : StrictMono (fun i : EpsilonAtom => H i.val))
    (he : ∀ i : EpsilonAtom,(ω:O)^H i.val=H i.val) (re : (ω:O)^r=r)
    (n : ℕ) (i : EpsilonAtom) (bound : i.val≤epsStage r n) :
    gapLimit H r i.val=gapShift H r n i := by
  unfold gapLimit
  by_cases ri : r < i.val
  · have iz := bound.trans_lt (epsStage_lt_nextZeta r n)
    rw [dif_pos ⟨i.property,ri,iz⟩]
    let m := (stage_covers iz).choose
    change gapShift H r m i=gapShift H r n i
    rcases le_total n m with nm|mn
    · exact gapShift_stable_le H r nm i bound
    · exact (gapShift_stable_le H r mn i (stage_covers iz).choose_spec).symm
  · rw [dif_neg (fun h => ri h.2.1)]
    exact ((gapShift_spec hm he re n).2.2 i (le_of_not_gt ri)).symm

theorem gapLimit_spec {H : O→O} {r : O}
    (hm : StrictMono (fun i : EpsilonAtom => H i.val))
    (he : ∀ i : EpsilonAtom,(ω:O)^H i.val=H i.val) (re : (ω:O)^r=r) :
    let G := gapLimit H r
    (∀ i, i≤r → G i=H i) ∧ StrictMonoOn G {i | (ω:O)^i=i ∧ i<nextZeta r} ∧
      ∀ i,(ω:O)^i=i → r < i → i < nextZeta r →
        G i < nextZeta (H r) ∧ (ω:O)^G i=G i ∧
        ∃ l < i, ShortAtom l i ∧ ShortAtom (liftEps (fun j : EpsilonAtom => G j.val) l) (G i) := by
  have low (i : O) (ir : i≤r) : gapLimit H r i=H i :=
    dif_neg fun h => ir.not_gt h.2.1
  refine ⟨low,?_,?_⟩
  · intro i hi j hj ij
    obtain ⟨n,hn⟩ := stage_covers hj.2
    rw [gapLimit_at_stage hm he re n ⟨i,hi.1⟩ (ij.le.trans hn),
      gapLimit_at_stage hm he re n ⟨j,hj.1⟩ hn]
    exact (gapShift_spec hm he re n).1 (show (⟨i,hi.1⟩ : EpsilonAtom)<⟨j,hj.1⟩ from ij)
  have em : StrictMono (fun k : O => ε_ k) := (isNormal_veblen 1).strictMono
  have hr := (nextZeta_least (H r)).1.1
  have zf := (nextZeta_least (H r)).1.2
  have ze : (ω:O)^nextZeta (H r)=nextZeta (H r) := by
    simpa only [zf] using omega0_opow_epsilon (nextZeta (H r))
  have principal : IsPrincipal (·+·) (nextZeta (H r)) := ze ▸ isPrincipal_add_omega0_opow _
  have atom_le {t : O} {j : EpsilonAtom} (hj : j∈(EpsTerm.code t).support) : j.val≤t := by
    simpa only [EpsTerm.val_code] using EpsTerm.atom_le_val _ (EpsTerm.code_valid t) hj
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro ie ri iz
    obtain ⟨k,rfl⟩ := epsilon_in_range ie
    obtain ⟨n,hn⟩ := stage_covers iz
    obtain ⟨nm,ne,_⟩ := gapShift_spec hm he re n
    have kp : 0 < k := by
      obtain ⟨a,ar⟩ := epsilon_in_range re
      exact zero_le.trans_lt (em.lt_iff_lt.mp (ar.trans_lt ri))
    have ki : k<ε_ k := by
      refine lt_of_le_of_ne (right_le_veblen 1 k) ?_
      intro eq
      exact iz.not_ge (((nextZeta_least r).2 ⟨ri.trans_eq eq.symm,eq.symm⟩).trans_eq eq)
    have atStage (j : EpsilonAtom) (ji : j.val≤ε_ k) :
        gapLimit H r j.val=gapShift H r n j :=
      gapLimit_at_stage hm he re n j (ji.trans hn)
    have moved : gapLimit H r (ε_ k)=ε_ (H r + liftEps (gapShift H r n) k) :=
      (gapLimit_at_stage hm he re (n+1) ⟨ε_ k,omega0_opow_epsilon k⟩
        (hn.trans (epsStage_lt r n).le)).trans (gapShift_succ H r n k ri)
    have lifted_lt : liftEps (gapShift H r n) k < nextZeta (H r) := by
      have tv := EpsTerm.transfer_valid (f:=Subtype.val) (fun _ _ h => h) nm
        (fun j : EpsilonAtom => j.property) ne _ (EpsTerm.code_valid k)
      apply EpsTerm.val_lt_epsilon_of_support ze _ tv
      intro j hj
      have ji := (atom_le hj).trans_lt ki
      rw [←atStage j ji.le]
      rcases le_or_gt j.val r with jr|rj
      · rw [low _ jr]
        exact (hm.monotone (show j≤⟨r,re⟩ from jr)).trans_lt hr
      · exact (ih j.val ji j.property rj (ji.trans iz)).1
    have lifted_pos : 0<liftEps (gapShift H r n) k :=
      zero_le.trans_lt (liftEps_mono nm ne kp)
    have tails : liftEps (fun j : EpsilonAtom => gapLimit H r j.val) (trailingPower k) =
        liftEps (gapShift H r n) (trailingPower k) :=
      EpsTerm.val_congr_support _ (fun j hj =>
        atStage j ((atom_le hj).trans ((trailingPower_le kp).trans ki.le)))
    refine ⟨?_,?_,trailingPower k,(trailingPower_le kp).trans_lt ki,⟨k,kp,rfl,rfl⟩,?_⟩
    · rw [moved]
      exact (em (principal hr lifted_lt)).trans_eq zf
    · rw [moved]
      exact omega0_opow_epsilon _
    · refine ⟨H r + liftEps (gapShift H r n) k,lifted_pos.trans_le le_add_self,moved.symm,?_⟩
      rw [trailing_add_pos _ lifted_pos,tails,liftEps_trailing nm ne kp]

end LogicUnity.CrossRepo
