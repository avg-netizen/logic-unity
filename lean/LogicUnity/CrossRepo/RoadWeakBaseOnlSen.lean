import LogicUnity.CrossRepo.RoadWeakBaseOnlTwo
import LogicUnity.CrossRepo.RoadWeakBaseRefSen
import LogicUnity.CrossRepo.RoadWeakBaseLsnSen

/-!
# WEAK BASE: ξ ↦ β + ξ: when one list serves two worlds, as sentences derivable in RCA₀

* **`same_prv`**: BΣ⁰₂ → for any two well-orders with names for β and β′ over which the same patterns have copies, for all Θ and m: a list serves the one world iff it serves the other.
* **`gaps_prv`**: for any two linear orders with names for β and β′: the same patterns have copies iff the number of terms, the equalities between them, and the sizes of all gaps agree.
* **`iff_prv`**: BΣ⁰₂ and WO(ω^(ω²)) → for β, β′ ≠ 0 with nonempty top gaps: for each Θ and two points there is one list for both worlds iff the terms and all gaps below the top gap agree.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Ref LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### The notions as formulas -/

section
variable {n k : ℕ}
/-- "The list T serves for Θ." -/
def fSrv (D L : Cl k) (B m : XTm n) (Θ : Cl k) (T : XTm n) : Fml XTm n k := .ball (.fst T) (Θ (xent (up T) v0)) ⋏
  .all (fMinRb D L (up B) (up m) Θ v0 ⟺ .bex (.fst (up T)) (fLeaRb D L (up2 B) (up2 m) (xent (up2 T) v0) v1)) ⋏
  .all (fPts D L (up m) v0 ⟹ fTypInRb D L (up B) Θ v0 ⟹ .bex (.fst (up T)) (.ex (fLeaRb D L (up3 B) (up3 m) (xent (up3 T) v1) v0 ⋏ fAbv L (up3 m) v0 v2)))
/-- "The pattern P has a copy." -/
def fHas1 (D L : Cl k) (B P : XTm n) : Fml XTm n k := .ex (fClosedB D L (up B) v0 ⋏ fDat D L (up B) (up P) v0)
def fSamP (D L : Cl k) (B : XTm n) (D' L' : Cl k) (B' : XTm n) : Fml XTm n k := .all (fHas1 D L (up B) v0 ⟺ fHas1 D' L' (up B') v0)
/-- "x lies in gap j." -/
def fGp (D L : Cl k) (B j x : XTm n) : Fml XTm n k := D x ⋏ .ball (.fst B) ((v0 ≺ up j ⟹ fLess L (up x) (xent (up B) v0)) ⋏ (∼(v0 ≺ up j) ⟹ fLess L (xent (up B) v0) (up x)))
/-- "Gap j has g elements." -/
def fMany (D L : Cl k) (B j g : XTm n) : Fml XTm n k := .ex ((fSeq v0 ⋏ .fst v0 ≐ up g) ⋏ .ball (up g) (fGp D L (up2 B) (up2 j) (xent v1 v0)) ⋏ .ball (up g) (.ball v0 (fLess L (xent v2 v1) (xent v2 v0))))
/-- "β and β′ have the same number of terms, and the same terms are equal." -/
def fSamT (B B' : XTm n) : Fml XTm n k := .fst B ≐ .fst B' ⋏ .ball (.fst B) (.ball (.fst (up B)) (xent (up2 B) v1 ≐ xent (up2 B) v0 ⟺ xent (up2 B') v1 ≐ xent (up2 B') v0))
def fLowG (D L : Cl k) (B : XTm n) (D' L' : Cl k) (B' : XTm n) : Fml XTm n k := .ball (.fst B) (.all (fMany D L (up2 B) (v1 + 1) v0 ⟺ fMany D' L' (up2 B') (v1 + 1) v0))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L D' L' Θ : Cl k} {A S A' S' Q : Set 𝔐.N}
/-- **The formula says `Srv`.** -/
theorem sat_srv (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (B m T : XTm n) (v : Fin n → 𝔐.N) : Sat (fSrv D L B m Θ T) v V ↔ Srv A S (ev B v) (ev m v) Q (ev T v) := by
  simp only [fSrv, sat_and, sat_all, sat_ex, sat_imp, sat_iff, sat_ball, sat_bex, hΘ _ _, sat_minRb hD h hΘ, sat_leaRb hD h, sat_pts hD h, sat_typInRb hD h hΘ, sat_abv h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_has1 (hD : Is V D A) (h : Is V L S) (B P : XTm n) (v : Fin n → 𝔐.N) : Sat (fHas1 D L B P) v V ↔ Has1 A S (ev B v) (ev P v) := by
  simp only [fHas1, sat_ex, sat_and, sat_closedB hD h, sat_dat hD h, ev_up, ev_v0]; rfl
theorem sat_samP (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (B B' : XTm n) (v : Fin n → 𝔐.N) : Sat (fSamP D L B D' L' B') v V ↔ SamP A S (ev B v) A' S' (ev B' v) := by
  simp only [fSamP, sat_all, sat_iff, sat_has1 hD h, sat_has1 hD' h', ev_up, ev_v0]; rfl
theorem sat_gp (hD : Is V D A) (h : Is V L S) (B j x : XTm n) (v : Fin n → 𝔐.N) : Sat (fGp D L B j x) v V ↔ Gp A S (ev B v) (ev j v) (ev x v) := by
  simp only [fGp, fLess, sat_and, sat_ball, sat_imp, sat_not, sat_lt, hD _ _, h _ _, ev_pair, ev_fst, ev_ent, ev_up, ev_v0, not_lt]; rfl
theorem sat_many (hD : Is V D A) (h : Is V L S) (B j g : XTm n) (v : Fin n → 𝔐.N) : Sat (fMany D L B j g) v V ↔ Many A S (ev B v) (ev j v) (ev g v) := by
  simp only [fMany, fLess, sat_ex, sat_and, sat_ball, sat_seq, sat_eq, sat_gp hD h, h _ _, ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_samT (B B' : XTm n) (v : Fin n → 𝔐.N) : Sat (fSamT B B' : Fml XTm n k) v V ↔ SamT (ev B v) (ev B' v) := by
  simp only [fSamT, sat_and, sat_ball, sat_iff, sat_eq, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_lowG (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (B B' : XTm n) (v : Fin n → 𝔐.N) : Sat (fLowG D L B D' L' B') v V ↔ LowG A S (ev B v) A' S' (ev B' v) := by
  simp only [fLowG, sat_all, sat_ball, sat_iff, sat_many hD h, sat_many hD' h', ev_add, ev_one, ev_fst, ev_up, ev_v0, v1_eq]; rfl
end

/-! ### The sentences -/

/-- Two well-orders X3, X2 and X1, X0 with names v1 for β and v0 for β′. -/
def twoX (F : Fml XTm 2 4) : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fWO X3 X2 ⟹ fWO X1 X0 ⟹ .all (.all (fPw (vCl X3) (vCl X2) v1 ⟹ fPw (vCl X1) (vCl X0) v0 ⟹ F))))))
/-- "If the same patterns have copies, then for all Θ, m and T: T serves the one iff it serves the other." -/
def sameX : Fml XTm 0 0 := twoX (fSamP (vCl X3) (vCl X2) v1 (vCl X1) (vCl X0) v0 ⟹
  .allS (.all (.all (fSrv (vCl X4) (vCl X3) v3 v1 (vCl X0) v0 ⟺ fSrv (vCl X2) (vCl X1) v2 v1 (vCl X0) v0))))
/-- "The same patterns have copies iff the terms and all gaps agree", for linear orders. -/
def gapsX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fLin X3 X2 ⟹ fLin X1 X0 ⟹ .all (.all (fPw (vCl X3) (vCl X2) v1 ⟹ fPw (vCl X1) (vCl X0) v0 ⟹
  (fSamP (vCl X3) (vCl X2) v1 (vCl X1) (vCl X0) v0 ⟺ (fSamT v1 v0 ⋏ .ball (.fst v1 + 1) (.all (fMany (vCl X3) (vCl X2) v3 v1 v0 ⟺ fMany (vCl X1) (vCl X0) v2 v1 v0))))))))))
/-- "For β, β′ ≠ 0 with nonempty top gaps: for each Θ and two points one list serves both worlds iff the terms and the lower gaps agree." -/
def iffX : Fml XTm 0 0 := twoX (∼(.fst v1 ≐ 0) ⟹ ∼(.fst v0 ≐ 0) ⟹ .ex (fGp (vCl X3) (vCl X2) v2 0 v0) ⟹ .ex (fGp (vCl X1) (vCl X0) v1 0 v0) ⟹
  (.allS (.ex (fSrv (vCl X4) (vCl X3) v2 (1 + 1) (vCl X0) v0 ⋏ fSrv (vCl X2) (vCl X1) v1 (1 + 1) (vCl X0) v0)) ⟺ (fSamT v1 v0 ⋏ fLowG (vCl X3) (vCl X2) v1 (vCl X1) (vCl X0) v0)))

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_same : Sat sameX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' : 𝔐.sets, WO D.1 L.1 → WO D'.1 L'.1 → ∀ B B', B ∈ Pw D.1 L.1 → B' ∈ Pw D'.1 L'.1 → SamP D.1 L.1 B D'.1 L'.1 B' →
    ∀ (Θ : 𝔐.sets) (m T : 𝔐.N), Srv D.1 L.1 B m Θ.1 T ↔ Srv D'.1 L'.1 B' m Θ.1 T := by
  simp only [sameX, twoX, sat_allS, sat_all, sat_imp, sat_iff, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_samP (is_v _) (is_v _) (is_v _) (is_v _), sat_srv (is_v _) (is_v _) (is_v _), ev_up, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val, X3_val, X4_val]
theorem tru_gaps : Sat gapsX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' : 𝔐.sets, Lin D.1 L.1 → Lin D'.1 L'.1 → ∀ B B', B ∈ Pw D.1 L.1 → B' ∈ Pw D'.1 L'.1 →
    (SamP D.1 L.1 B D'.1 L'.1 B' ↔ SamT B B' ∧ ∀ j, j < len B + 1 → ∀ g, Many D.1 L.1 B j g ↔ Many D'.1 L'.1 B' j g) := by
  simp only [gapsX, sat_allS, sat_all, sat_imp, sat_iff, sat_and, sat_ball, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_samP (is_v _) (is_v _) (is_v _) (is_v _), sat_samT, sat_many (is_v _) (is_v _), ev_add, ev_one, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val, X3_val]
  exact Iff.rfl
theorem tru_iff : Sat iffX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' : 𝔐.sets, WO D.1 L.1 → WO D'.1 L'.1 → ∀ B B', B ∈ Pw D.1 L.1 → B' ∈ Pw D'.1 L'.1 → len B ≠ 0 → len B' ≠ 0 → (∃ x, Gp D.1 L.1 B 0 x) → (∃ x, Gp D'.1 L'.1 B' 0 x) →
    ((∀ Θ : 𝔐.sets, ∃ T, Srv D.1 L.1 B (1 + 1) Θ.1 T ∧ Srv D'.1 L'.1 B' (1 + 1) Θ.1 T) ↔ SamT B B' ∧ LowG D.1 L.1 B D'.1 L'.1 B') := by
  simp only [iffX, twoX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_not, sat_eq, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_srv (is_v _) (is_v _) (is_v _), sat_samT, sat_lowG (is_v _) (is_v _) (is_v _) (is_v _), sat_gp (is_v _) (is_v _),
    ev_add, ev_one, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val, X3_val, X4_val]
  exact Iff.rfl
end

/-! ### Derivable -/

/-- **RCA₀ proves: BΣ⁰₂ implies that worlds with the same patterns have the same lists.** -/
theorem same_prv : Prv RCA (collSent ⟹ tr sameX) := rca_prv.{0} fun _ _ => sat_imp.mpr fun H => (tru_tr _).mpr (tru_same.mpr fun _ _ _ _ w w' _ _ hB hB' E Θ m T => srv_bsig2 (tru_collS.mp H) w w' hB hB' E m Θ.1 T)
/-- **RCA₀ proves: the same patterns have copies iff the terms and all gaps agree.** -/
theorem gaps_prv : Prv RCA (tr gapsX) := rca_prv_tr.{0} fun _ _ => tru_gaps.mpr fun _ _ _ _ l l' _ _ hB hB' => samP_iff l l' hB hB'
/-- **RCA₀ proves: BΣ⁰₂ and WO(ω^(ω²)) imply that one list for two points serves both worlds, for each Θ, iff the terms and the lower gaps agree.** -/
theorem iff_prv : Prv RCA ((collSent ⋏ owqSent) ⟹ tr iffX) := rca_prv.{0} fun _ _ => sat_imp.mpr fun H => (tru_tr _).mpr (tru_iff.mpr fun _ _ _ _ w w' _ _ hB hB' b b' c c' => by
  have h := sat_and.mp H
  have R := reb_iff.mpr ⟨tru_collS.mp h.1, tru_owq.mp h.2⟩
  exact ⟨fun C => (one_list_iff R w w' hB hB' b b' c c').mp fun Θ hΘ => C ⟨Θ, hΘ⟩, fun k Θ => (one_list_iff R w w' hB hB' b b' c c').mpr k Θ.1 Θ.2⟩)

end LogicUnity.CrossRepo.WeakBase.Onl
