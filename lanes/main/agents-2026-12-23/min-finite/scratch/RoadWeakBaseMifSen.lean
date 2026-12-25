import RoadWeakBaseMifFun
import LogicUnity.CrossRepo.RoadWeakBaseClrSen

/-!
# WEAK BASE: finitely many minimal copies, as sentences derivable in RCA₀

The parts, each with a theorem `tru_…` that says what it means in a model:

* `listX`: for every n there is a b such that each pattern on n > 0 places has, along every well-order, a list of all its minimal copies with at most b entries;
* `goodMinX`: along a linear order every pattern with a copy has a minimal copy iff the order is good;
* `omLX`: along ω one function gives these lists for all patterns;
* `idxX`: one function gives for every pattern pairs (E, s) such that along every infinite well-order its minimal copies are the parts at s of the least copies of the E;
* `lisFX`, equivalent to `rangeX` (ACA₀): along every well-order one function gives the lists.

**`finX_prv`**: `RCA` derives the conjunction `finSent`. **`every_prv`**: `RCA` derives `everySent`, the conjunction of `wholeSent` and these parts.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Mif
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

section
variable {n k : ℕ}
/-- s is a list of all minimal copies of D. -/
def fLisD (D' L : Cl k) (D s : XTm n) : Fml XTm n k := .all (.bex (.fst (up s)) (xent (up2 s) v0 ≐ v1) ⟺ fMinD D' L (up D) v0)
def fPck (n' s y d : XTm n) : Fml XTm n k := fSeq d ⋏ .fst d ≐ n' ⋏ .ball n' (xent (up d) v0 ≐ xent (up y) (xent (up s) v0))
def fLisI (D' L : Cl k) (D s : XTm n) : Fml XTm n k :=
  .all (fMinD D' L (up D) v0 ⟺ .bex (.fst (up s)) (.ex (fLeaD D' L (.fst (xent (up (up2 s)) v1)) v0 ⋏ fPck (.fst (up (up2 D))) (.snd (xent (up (up2 s)) v1)) v0 v2)))
def fInfO (D' L : Cl k) : Fml XTm n k := .all (.ex (fTup D' L v1 v0))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D' L : Cl k} {A S : Set 𝔐.N}
theorem sat_lisD (hD : Is V D' A) (h : Is V L S) (D s : XTm n) (v : Fin n → 𝔐.N) : Sat (fLisD D' L D s) v V ↔ LisD A S (ev D v) (ev s v) := by
  simp only [fLisD, sat_all, sat_iff, sat_bex, sat_eq, sat_minD hD h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_pck (n' s y d : XTm n) (v : Fin n → 𝔐.N) : Sat (fPck n' s y d) v V ↔ Pck (ev n' v) (ev s v) (ev y v) (ev d v) := by
  simp only [fPck, sat_and, sat_seq, sat_eq, sat_ball, ev_ent, ev_up, ev_v0]; rfl
theorem sat_lisI (hD : Is V D' A) (h : Is V L S) (D s : XTm n) (v : Fin n → 𝔐.N) : Sat (fLisI D' L D s) v V ↔ LisI A S (ev D v) (ev s v) := by
  simp only [fLisI, sat_all, sat_iff, sat_bex, sat_ex, sat_and, sat_minD hD h, sat_leaD hD h, sat_pck, ev_ent, ev_fst, ev_snd, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_infO (hD : Is V D' A) (h : Is V L S) (v : Fin n → 𝔐.N) : Sat (fInfO D' L) v V ↔ InfO A S := by
  simp only [fInfO, sat_all, sat_ex, sat_tup hD h, ev_up, ev_v0, v1_eq]; rfl
end

/-! ### The sentences -/

/-- "For each n > 0 there is b such that for each D with n places and all well-orders (D', L) there is a sequence s with at most b entries, whose entries are exactly the minimal copies of D." -/
def listX : Fml XTm 0 0 := .all (0 ≺ v0 ⟹ .ex (.all (.fst v0 ≐ v2 ⟹ .allS (.allS (fWO X1 X0 ⟹ .ex (fSeq v0 ⋏ fLe (.fst v0) v2 ⋏ fLisD (vCl X1) (vCl X0) v1 v0))))))
/-- "For all linear orders (D', L): every D with at least one place and a copy has a minimal copy iff for each m, if there is an increasing m-tuple, there is a least one." -/
def goodMinX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹
  (.all (0 ≺ .fst v0 ⟹ .ex (fCopD (vCl X1) (vCl X0) v1 v0) ⟹ .ex (fMinD (vCl X1) (vCl X0) v1 v0)) ⟺ .all (.all (fTup (vCl X1) (vCl X0) v1 v0 ⟹ .ex (fLeaT (vCl X1) (vCl X0) v2 v0))))))
def omLX : Fml XTm 0 0 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ fLisD fUniv fNLt v1 v0)))
def idxX : Fml XTm 0 0 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ .allS (.allS (fWO X1 X0 ⟹ fInfO (vCl X1) (vCl X0) ⟹ fLisI (vCl X1) (vCl X0) v1 v0)))))
def lisFX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ fLisD (vCl X2) (vCl X1) v1 v0)))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem tru_list : Sat listX (nil (α := 𝔐.N)) nil ↔ ∀ n : 𝔐.N, 0 < n → ∃ b, ∀ D, fst D = n → ∀ D' L : Set 𝔐.N, WO D' L → ∃ s, IsSeq s ∧ len s ≤ b ∧ LisD D' L D s := by
  simp only [listX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_lt, sat_le, sat_eq, sat_seq, sat_wo, sat_lisD (is_v _) (is_v _), ev_zero, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact forall_congr' fun n => imp_congr_right fun _ => exists_congr fun b => forall_congr' fun D => imp_congr_right fun _ => ⟨fun H D' L w => H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w, fun H D' L w => H _ _ w⟩
theorem tru_goodMin : Sat goodMinX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ((∀ D, 0 < fst D → (∃ c, CopD D' L D c) → ∃ d, MinD D' L D d) ↔ GoodO D' L) := by
  simp only [goodMinX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_lt, sat_lin, sat_copD (is_v _) (is_v _), sat_minD (is_v _) (is_v _), sat_tup (is_v _) (is_v _), sat_leaT (is_v _) (is_v _), ev_zero, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_omL : Sat omLX (nil (α := 𝔐.N)) nil ↔ ∃ F, ∃ f : IsFun (𝔐 := 𝔐) F, ∀ D, 0 < fst D → LisD Set.univ (NLt 𝔐) D (f.val D) := by
  simp only [omLX, sat_exS, sat_all, sat_and, sat_imp, sat_lt, sat_fun, sat_mem, sat_lisD is_univ is_nlt, ev_pair, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, X0_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F, f, fun D => h D _ (f.pair_val D)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun D y e => f.val_eq.mpr e ▸ h D⟩⟩
theorem tru_idx : Sat idxX (nil (α := 𝔐.N)) nil ↔ ∃ J, ∃ j : IsFun (𝔐 := 𝔐) J, ∀ D, 0 < fst D → ∀ D' L : Set 𝔐.N, WO D' L → InfO D' L → LisI D' L D (j.val D) := by
  simp only [idxX, sat_allS, sat_exS, sat_all, sat_and, sat_imp, sat_lt, sat_fun, sat_mem, sat_wo, sat_infO (is_v _) (is_v _), sat_lisI (is_v _) (is_v _), ev_pair, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F, f, fun D n0 D' L w => h D _ (f.pair_val D) n0 ⟨D', w.dom⟩ ⟨L, w.graph⟩ w⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun D y e n0 D' L w => f.val_eq.mpr e ▸ h D n0 _ _ w⟩⟩
theorem tru_lisF : Sat lisFX (nil (α := 𝔐.N)) nil ↔ LisF 𝔐 := by
  simp only [lisFX, sat_allS, sat_exS, sat_all, sat_and, sat_imp, sat_lt, sat_wo, sat_fun, sat_mem, sat_lisD (is_v _) (is_v _), ev_pair, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w
    exact ⟨F.1, f, fun D => h D _ (f.pair_val D)⟩
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H _ _ w
    exact ⟨⟨F, f.mem⟩, f, fun D y e => f.val_eq.mpr e ▸ h D⟩
end

/-! ### Derivable -/

/-- **RCA₀ proves: each pattern has only finitely many minimal copies along every well-order**, with a bound for each number of places. -/
theorem list_prv : Prv RCA (tr listX) := rca_prv_tr.{0} fun 𝔐 _ => tru_list.mpr fun (n : 𝔐.N) (n0 : 0 < n) => by
  obtain ⟨b, B⟩ := bnd_ex n
  refine ⟨b, fun D e D' L w => ?_⟩
  subst e; exact min_list w.toLin w.good n0 B
theorem goodMin_prv : Prv RCA (tr goodMinX) := rca_prv_tr.{0} fun _ _ => tru_goodMin.mpr fun _ _ l => good_iff_min l
theorem omL_prv : Prv RCA (tr omLX) := rca_prv_tr.{0} fun 𝔐 _ => tru_omL.mpr (om_list (𝔐 := 𝔐))
theorem idx_prv : Prv RCA (tr idxX) := rca_prv_tr.{0} fun 𝔐 _ => tru_idx.mpr (by obtain ⟨J, j, h⟩ := idx_fun (𝔐 := 𝔐); exact ⟨J, j, fun D n0 D' L w => h D n0 D' L w.toLin w.good⟩)
/-- **RCA₀ proves: ACA₀ (as one sentence) iff along every well-order one function gives the lists.** -/
theorem lisF_prv : Prv RCA (tr (rangeX ⟺ lisFX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (lisF_iff.symm.trans tru_lisF.symm))

/-- The new parts as one sentence. -/
def finX : Fml XTm 0 0 := listX ⋏ goodMinX ⋏ omLX ⋏ idxX ⋏ (rangeX ⟺ lisFX)
def finSent : Sentence := tr finX
theorem finX_prv : Prv RCA finSent := .map₂ .andI list_prv (.map₂ .andI goodMin_prv (.map₂ .andI omL_prv (.map₂ .andI idx_prv lisF_prv)))
/-- `wholeSent` with the new parts. -/
def everySent : Sentence := tr ((fullX ⋏ restX) ⋏ finX)
theorem every_prv : Prv RCA everySent := .map₂ .andI whole_prv finX_prv

end LogicUnity.CrossRepo.WeakBase.Mif
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.every_prv
