import LogicUnity.CrossRepo.RoadWeakBaseReaLow
import LogicUnity.CrossRepo.RoadWeakBaseClrSen
import LogicUnity.CrossRepo.RoadWeakBaseResMulSen

/-!
# WEAK BASE: the restriction theorem for all numbers of points, as sentences derivable in RCA₀

* `reaSent`: "for every m and every set Θ there is a finite list T of elements of Θ such that over every well-order the minimal tuples of m points with type in Θ are the least tuples of the types in T, and each tuple of m points with type in Θ is above one of these". The number m is a variable of the sentence. `tru_rea`.
* `reaMSent`: the same for the level with ω·ξ. `tru_reaM`.
* `owqSent`: "the names over the pairs of numbers, the first place first, are a well-order": WO(ω^(ω²)). `tru_owq`.
* **`rea_prv`**, **`reaM_prv`**, `rea_reaM_prv`: RCA₀ proves that the three sentences are equivalent.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res Rea
open LogicUnity.CrossRepo.WeakBase.Clr (fPrD fPrL is_prD is_prL)

set_option autoImplicit false

/-- **The restriction theorem without named maps, for all numbers of points.** -/
def reaX : Fml XTm 0 0 := .all (.allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinP (vCl X1) (vCl X0) v2 (vCl X2) v0 ⟺ .bex (.fst v1) (fLea (vCl X1) (vCl X0) v3 (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X1) (vCl X0) v2 v0 ⟹ fTypIn (vCl X1) (vCl X0) (vCl X2) v0 ⟹ .bex (.fst v1) (.ex (fLea (vCl X1) (vCl X0) v4 (xent v3 v1) v0 ⋏ fAbv (vCl X0) v4 v0 v2))))))))
/-- **The same for the level with ω·ξ.** -/
def reaMX : Fml XTm 0 0 := .all (.allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinPM (vCl X1) (vCl X0) v2 (vCl X2) v0 ⟺ .bex (.fst v1) (fLeaM (vCl X1) (vCl X0) v3 (xent v2 v0) v1)) ⋏
  .all (fPts (fFD (vCl X1)) (fFL (vCl X0)) v2 v0 ⟹ fTypInM (vCl X1) (vCl X0) (vCl X2) v0 ⟹
    .bex (.fst v1) (.ex (fLeaM (vCl X1) (vCl X0) v4 (xent v3 v1) v0 ⋏ fAbv (fFL (vCl X0)) v4 v0 v2))))))))
/-- "For all D, L that consist of the names over the pairs of numbers and of the pairs in their order: L is a well-order on D." -/
def owqX : Fml XTm 0 0 := .allS (.allS (.all (v0 ε X1 ⟺ fPw (fPrD fUniv fUniv) (fPrL fNLt fNLt) v0) ⟹ .all (v0 ε X0 ⟺ fLexL (fPrL fNLt fNLt) v0) ⟹ fWO X1 X0))
def reaSent : Sentence := tr reaX
def reaMSent : Sentence := tr reaMX
def owqSent : Sentence := tr owqX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_rea : Tru 𝔐 reaSent ↔ ∀ m : 𝔐.N, ResB 𝔐 m := by
  refine (tru_tr _).trans ?_
  simp only [reaX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minP (is_v _) (is_v _) (is_v _), sat_lea (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typIn (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  refine forall_congr' fun m => ?_
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem tru_reaM : Tru 𝔐 reaMSent ↔ ∀ m : 𝔐.N, ResM 𝔐 m := by
  refine (tru_tr _).trans ?_
  simp only [reaMX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minPM (is_v _) (is_v _) (is_v _), sat_leaM (is_v _) (is_v _), sat_pts (is_fd (is_v _)) (is_fl (is_v _)), sat_typInM (is_v _) (is_v _) (is_v _),
    sat_abv (is_fl (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  refine forall_congr' fun m => ?_
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem tru_owq : Tru 𝔐 owqSent ↔ WOq 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [owqX, sat_allS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, is_pw (is_prD is_univ is_univ) (is_prL is_nlt is_nlt) _ _, is_lexL (is_prL is_nlt is_nlt) _ _, ev_v0, X0_val, X1_val]
  constructor
  · intro H
    have l := pw_lin (e2_lin (𝔐 := 𝔐))
    exact H ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w D L h1 h2
    rw [Set.ext h1, Set.ext h2]; exact w
end

/-- **RCA₀ proves: WO(ω^(ω²)) iff the restriction theorem without named maps, for all numbers of points.** -/
theorem rea_prv : Prv RCA (owqSent ⟺ reaSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_owq.trans (rea_iff.symm.trans tru_rea.symm))
/-- **RCA₀ proves: WO(ω^(ω²)) iff the restriction theorem for the level with ω·ξ, for all numbers of points.** -/
theorem reaM_prv : Prv RCA (owqSent ⟺ reaMSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_owq.trans (reaM_iff.symm.trans tru_reaM.symm))
theorem rea_reaM_prv : Prv RCA (reaSent ⟺ reaMSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_rea.trans (rea_iff.trans (reaM_iff.symm.trans tru_reaM.symm)))

end LogicUnity.CrossRepo.WeakBase.Syn
