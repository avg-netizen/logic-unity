import LogicUnity.CrossRepo.RoadWeakBaseRebLow
import LogicUnity.CrossRepo.RoadWeakBaseReaSen

/-!
# WEAK BASE: the restriction theorem for ξ ↦ β + ξ as a sentence

`rebSent`: "for every well-order X, every name B over X, every number m and every set Θ there is a finite list T of elements of Θ such that over X, for the map ξ ↦ B + ξ, the minimal m-tuples with type in Θ are the least tuples of the types in T, and each m-tuple with type in Θ is above one of these". `tru_reb`: it says `RebB`.
**`reb_prv`**: RCA₀ proves that it is equivalent to the conjunction of BΣ⁰₂ (`collSent`) and WO(ω^(ω²)) (`owqSent`). The derivation exists by the completeness theorem; it is not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res Rea Reb

set_option autoImplicit false

section
variable {n k : ℕ}
def fHullRb (D L : Cl k) (B s y : XTm n) : Fml XTm n k :=
  (fClosedB D L B y ⋏ fHas y s) ⋏ .all (fClosedB D L (up B) v0 ⟹ fHas v0 (up s) ⟹ .ball (.fst (up y)) (.bex (.fst v1) (xent v2 v0 ≐ xent (up3 y) v1)))
/-- t is the type of s, for ξ ↦ B + ξ. -/
def fTypRb (D L : Cl k) (B s t : XTm n) : Fml XTm n k := .ex (fHullRb D L (up B) (up s) v0 ⋏ (up t ≐ xpair (.fst (up t)) (.snd (up t)) ⋏ fDat D L (up B) (.fst (up t)) v0 ⋏ fPlc v0 (up s) (.snd (up t))))
def fTypInRb (D L : Cl k) (B : XTm n) (Θ : Cl k) (s : XTm n) : Fml XTm n k := .ex (Θ v0 ⋏ fTypRb D L (up B) (up s) v0)
/-- ρ is a minimal tuple with type in Θ. -/
def fMinRb (D L : Cl k) (B m : XTm n) (Θ : Cl k) (ρ : XTm n) : Fml XTm n k :=
  (fPts D L m ρ ⋏ fTypInRb D L B Θ ρ) ⋏ .all (fPts D L (up m) v0 ⟹ fTypInRb D L (up B) Θ v0 ⟹ fAbv L (up m) v0 (up ρ) ⟹ v0 ≐ up ρ)
/-- ρ is the least tuple of the type t. -/
def fLeaRb (D L : Cl k) (B m t ρ : XTm n) : Fml XTm n k := (fPts D L m ρ ⋏ fTypRb D L B ρ t) ⋏ .all (fPts D L (up m) v0 ⟹ fTypRb D L (up B) v0 (up t) ⟹ fAbv L (up m) (up ρ) v0)
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L Θ : Cl k} {A S Q : Set 𝔐.N}
theorem sat_hullRb (hD : Is V D A) (h : Is V L S) (B s y : XTm n) (v : Fin n → 𝔐.N) : Sat (fHullRb D L B s y) v V ↔ HullB A S (ev B v) (ev s v) (ev y v) := by
  simp only [fHullRb, sat_and, sat_all, sat_imp, sat_eq, sat_ball, sat_bex, sat_has, sat_closedB hD h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
/-- **The formula says `TypB`.** -/
theorem sat_typRb (hD : Is V D A) (h : Is V L S) (B s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fTypRb D L B s t) v V ↔ TypB A S (ev B v) (ev s v) (ev t v) := by
  simp only [fTypRb, sat_ex, sat_and, sat_eq, sat_hullRb hD h, sat_dat hD h, sat_plc, ev_pair, ev_fst, ev_snd, ev_up, ev_v0]; rfl
theorem sat_typInRb (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (B s : XTm n) (v : Fin n → 𝔐.N) : Sat (fTypInRb D L B Θ s) v V ↔ TypInB A S (ev B v) Q (ev s v) := by
  simp only [fTypInRb, sat_ex, sat_and, sat_typRb hD h, hΘ _ _, ev_up, ev_v0]; rfl
/-- **The formula says `MinB`.** -/
theorem sat_minRb (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (B m ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fMinRb D L B m Θ ρ) v V ↔ MinB A S (ev B v) (ev m v) Q (ev ρ v) := by
  simp only [fMinRb, sat_and, sat_all, sat_imp, sat_eq, sat_pts hD h, sat_typInRb hD h hΘ, sat_abv h, ev_up, ev_v0]; rfl
/-- **The formula says `LeaT`.** -/
theorem sat_leaRb (hD : Is V D A) (h : Is V L S) (B m t ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeaRb D L B m t ρ) v V ↔ LeaT A S (ev B v) (ev m v) (ev t v) (ev ρ v) := by
  simp only [fLeaRb, sat_and, sat_all, sat_imp, sat_pts hD h, sat_typRb hD h, sat_abv h, ev_up, ev_v0]; rfl
end

/-- **The restriction theorem for ξ ↦ β + ξ.** -/
def rebX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (.allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏
  .all (fMinRb (vCl X2) (vCl X1) v3 v2 (vCl X0) v0 ⟺ .bex (.fst v1) (fLeaRb (vCl X2) (vCl X1) v4 v3 (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X2) (vCl X1) v2 v0 ⟹ fTypInRb (vCl X2) (vCl X1) v3 (vCl X0) v0 ⟹ .bex (.fst v1) (.ex (fLeaRb (vCl X2) (vCl X1) (up v4) v4 (xent v3 v1) v0 ⋏ fAbv (vCl X1) v4 v0 v2)))))))))
def rebSent : Sentence := tr rebX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_reb : Tru 𝔐 rebSent ↔ RebB 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [rebX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_minRb (is_v _) (is_v _) (is_v _), sat_leaRb (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typInRb (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB m Θ hΘ
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB m ⟨Θ, hΘ⟩
  · intro H D L w B hB m Θ
    exact H _ _ w B hB m Θ.1 Θ.2
end

/-- **RCA₀ proves: the restriction theorem for ξ ↦ β + ξ, for all β, all well-orders and all numbers of points, iff BΣ⁰₂ and WO(ω^(ω²)).** -/
theorem reb_prv : Prv RCA (rebSent ⟺ (collSent ⋏ owqSent)) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_reb.trans (reb_iff.trans (sat_and.trans (and_congr tru_collS tru_owq)).symm))

end LogicUnity.CrossRepo.WeakBase.Syn
