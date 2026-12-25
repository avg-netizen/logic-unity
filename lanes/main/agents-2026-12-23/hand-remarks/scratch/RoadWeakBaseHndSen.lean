import LogicUnity.CrossRepo.RoadWeakBaseMifSen
import LogicUnity.CrossRepo.RoadWeakBaseResSen
import RoadWeakBaseHndMin
import RoadWeakBaseHndNam
import RoadWeakBaseHndPla
import RoadWeakBaseHndAca

/-!
# WEAK BASE: the remarks on strength as sentences derivable in RCA₀

Single sentences:

* **`fst_prv`**: along each linear order one function gives the least copies of all closed patterns iff one function gives the first m elements for all m; **`fstL_prv`**: along each infinite good order the same holds for the lists of all minimal copies of all patterns.
* **`minB_prv`**: IΣ⁰₂ iff for ξ ↦ β + ξ, all well-orders and all β, each nonempty set of copies of a closed tuple has a minimal element.
* **`pw_prv`**, **`leaF_prv`**: ACA₀ iff ω^X is a well-order for every well-order X; ACA₀ iff for all well-orders and all β one function gives all least copies.

One sentence for each standard number k (a scheme; the induction on k is outside of RCA₀):

* **`minN_prv`**: sets of copies of closed patterns with k places have minimal elements; **`minBN_prv`**: the same for ξ ↦ β + ξ, all β, and closed tuples with k members.
* **`leaN_prv`, `cmpN_prv`, `occN_prv`, `cmpPN_prv`**: for ξ ↦ β + ξ and all β with k terms: least copies, one comparing set, one deciding set, one comparing set for data.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### The sentences -/

/-- "There is a function F such that F(m) is the least increasing m-tuple over (X1, X0), for all m." -/
def fFst : Fml XTm 0 2 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ fLeaT (vCl X2) (vCl X1) v1 v0)))
/-- "There is a function G such that G(E) is the least copy of E over (X1, X0), for all closed patterns E." -/
def fLeaF : Fml XTm 0 2 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ fAxD v1 ⟹ fLeaD (vCl X2) (vCl X1) v1 v0)))
/-- "There is a function G such that G(D) lists the minimal copies of D over (X1, X0), for all D with a place." -/
def fMinL : Fml XTm 0 2 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ fLisD (vCl X2) (vCl X1) v1 v0)))
def fstX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ (fLeaF ⟺ fFst)))
def fstLX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (fTup (vCl X1) (vCl X0) v1 v0 ⟹ .ex (fLeaT (vCl X1) (vCl X0) v2 v0))) ⟹ fInfO (vCl X1) (vCl X0) ⟹ (fMinL ⟺ fFst)))

/-- "Each nonempty set of copies of the closed tuple v0 for the name v1 over (X1, X0) has a minimal element." -/
def fMinB : Fml XTm 2 2 := .allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopB (vCl X2) (vCl X1) v2 v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLexS (vCl X1) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1)))
def minBX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (fClosedB (vCl X1) (vCl X0) v1 v0 ⟹ fMinB))))
def pwX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .allS (.allS (.all (v0 ε X1 ⟺ fPw (vCl X3) (vCl X2) v0) ⟹ .all (v0 ε X0 ⟺ fLexL (vCl X2) v0) ⟹ fWO X1 X0))))
def leaFX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ fClosedB (vCl X2) (vCl X1) v2 v1 ⟹ fLeastB (vCl X2) (vCl X1) v2 v1 v0))))))

/-- Closed patterns with k places. -/
def minNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fAxD v0 ⟹ .fst v0 ≐ numT k ⟹ .allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopD (vCl X2) (vCl X1) v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLess (fNmL (vCl X1)) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1))))))
/-- Closed tuples with k members. -/
def minBNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (fClosedB (vCl X1) (vCl X0) v1 v0 ⟹ .fst v0 ≐ numT k ⟹ fMinB))))
/-- `leaBX` for B with k terms. -/
def leaNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .fst v0 ≐ numT k ⟹ .all (fClosedB (vCl X1) (vCl X0) v1 v0 ⟹ .ex (fLeastB (vCl X1) (vCl X0) v2 v1 v0)))))
/-- `cmpBX` for B with k terms. -/
def cmpNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .fst v0 ≐ numT k ⟹ .exS (.all (.all (fClosedB (vCl X2) (vCl X1) v2 v1 ⟹ fClosedB (vCl X2) (vCl X1) v2 v0 ⟹
  .all (.all (fLeastB (vCl X2) (vCl X1) v4 v3 v1 ⟹ fLeastB (vCl X2) (vCl X1) v4 v2 v0 ⟹ .ball (.fst v3) (.ball (.fst v3) (xpair (xpair v5 v1) (xpair v4 v0) ε X0 ⟺ fLexS (vCl X1) (xent v3 v1) (xent v2 v0)))))))))))
/-- `occBX` for B with k terms. -/
def occNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .fst v0 ≐ numT k ⟹ .exS (.all (v0 ε X0 ⟺ fOcc (vCl X2) (vCl X1) v1 v0)))))
/-- `cmpPX` for B with k terms. -/
def cmpPNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .fst v0 ≐ numT k ⟹ .exS (.all (.all (.all (.all (xpair (xpair v3 v1) (xpair v2 v0) ε X0 ⟺
  .ex (.ex ((fLeaP (vCl X2) (vCl X1) (up2 v4) v5 v1 ⋏ fLeaP (vCl X2) (vCl X1) (up2 v4) v4 v0) ⋏ (v3 ≺ .fst v1 ⋏ v2 ≺ .fst v0) ⋏ ∼(fLexS (vCl X1) (xent v0 v2) (xent v1 v3))))))))))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem sat_fst (D L : 𝔐.sets) : Sat fFst (nil (α := 𝔐.N)) (cns L (cns D nil)) ↔ FstF D.1 L.1 := by
  simp only [fFst, sat_exS, sat_all, sat_and, sat_imp, sat_fun, sat_mem, sat_leaT (is_v _) (is_v _), ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F.1, f, fun m => h m _ (f.pair_val m)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun m e k => f.val_eq.mpr k ▸ h m⟩⟩
theorem sat_leaF (D L : 𝔐.sets) : Sat fLeaF (nil (α := 𝔐.N)) (cns L (cns D nil)) ↔ LeaF D.1 L.1 := by
  simp only [fLeaF, sat_exS, sat_all, sat_and, sat_imp, sat_fun, sat_mem, sat_axD, sat_leaD (is_v _) (is_v _), ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F.1, f, fun m => h m _ (f.pair_val m)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun m e k => f.val_eq.mpr k ▸ h m⟩⟩
theorem sat_minL (D L : 𝔐.sets) : Sat fMinL (nil (α := 𝔐.N)) (cns L (cns D nil)) ↔ MinL D.1 L.1 := by
  simp only [fMinL, sat_exS, sat_all, sat_and, sat_imp, sat_fun, sat_mem, sat_lt, sat_lisD (is_v _) (is_v _), ev_pair, ev_zero, ev_fst, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F.1, f, fun m => h m _ (f.pair_val m)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun m e k => f.val_eq.mpr k ▸ h m⟩⟩
theorem tru_fst : Sat fstX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → (LeaF D L ↔ FstF D L) := by
  simp only [fstX, sat_allS, sat_imp, sat_iff, sat_lin, sat_fst, sat_leaF, X0_val, X1_val]
  exact ⟨fun H D L l => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l, fun H D L l => H _ _ l⟩
theorem tru_fstL : Sat fstLX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → GoodO D L → InfO D L → (MinL D L ↔ FstF D L) := by
  simp only [fstLX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_lin, sat_fst, sat_minL, sat_infO (is_v _) (is_v _), sat_tup (is_v _) (is_v _), sat_leaT (is_v _) (is_v _), ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D L l => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l, fun H D L l => H _ _ l⟩

theorem sat_minB (D L : 𝔐.sets) (B y : 𝔐.N) : Sat fMinB (cns y (cns B nil)) (cns L (cns D nil)) ↔ ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopB D.1 L.1 B y c) →
    ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS L.1 (ent c p) (ent c' p)) → c' = c := by
  simp only [fMinB, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_mem, sat_eq, sat_copB (is_v _) (is_v _), sat_lexS (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H C hC => H ⟨C, hC⟩, fun H C => H C.1 C.2⟩
theorem tru_minB : Sat minBX (nil (α := 𝔐.N)) nil ↔ MinB 𝔐 := by
  simp only [minBX, sat_allS, sat_all, sat_imp, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_minB, ev_v0, v1_eq, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_minBN (k : ℕ) : Sat (minBNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∀ y, ClosedB D L B y → len y = (k : 𝔐.N) → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopB D L B y c) →
    ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS L (ent c p) (ent c' p)) → c' = c := by
  simp only [minBNX, sat_allS, sat_all, sat_imp, sat_wo, sat_eq, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_minB, ev_num, ev_fst, ev_v0, v1_eq, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_minN (k : ℕ) : Sat (minNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, WO D' L → ∀ D, AxD D → fst D = (k : 𝔐.N) → MinAt D' L D := by
  simp only [minNX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_wo, sat_mem, sat_eq, sat_axD, sat_copD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_num, ev_fst, ev_ent, ev_v0, v2_eq, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H D' L w D A e C hC => H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w D A e ⟨C, hC⟩, fun H D' L w D A e C => H _ _ w D A e C.1 C.2⟩

theorem tru_pw : Sat pwX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → WO (Pw D L) (LexL L) := by
  simp only [pwX, sat_allS, sat_all, sat_imp, sat_iff, sat_wo, sat_mem, ev_v0, X0_val, X1_val, is_pw (is_v _) (is_v _) _ _, is_lexL (is_v _) _ _, X2_val, X3_val]
  constructor
  · intro H D L w
    have l := pw_lin w.toLin
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro H D L w D' L' h h'
    rw [show D'.1 = _ from Set.ext h, show L'.1 = _ from Set.ext h']; exact H _ _ w
theorem tru_leaF : Sat leaFX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → LeaFB D L B := by
  simp only [leaFX, sat_allS, sat_exS, sat_all, sat_and, sat_imp, sat_wo, sat_fun, sat_mem, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_leastB (is_v _) (is_v _), ev_pair, ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB; obtain ⟨F, f, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB; exact ⟨F.1, f, fun y => h y _ (f.pair_val y)⟩
  · intro H D L w B hB; obtain ⟨F, f, h⟩ := H _ _ w B hB; exact ⟨⟨F, f.mem⟩, f, fun y c k => f.val_eq.mpr k ▸ h y⟩

theorem tru_leaN (k : ℕ) : Sat (leaNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B = (k : 𝔐.N) → LeaAt D L B := by
  simp only [leaNX, sat_allS, sat_all, sat_ex, sat_imp, sat_wo, sat_eq, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_leastB (is_v _) (is_v _), ev_num, ev_fst, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_cmpN (k : ℕ) : Sat (cmpNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B = (k : 𝔐.N) → CmpAt D L B := by
  simp only [cmpNX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_ball, sat_mem, sat_wo, sat_eq, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_leastB (is_v _) (is_v _), sat_lexS (is_v _), ev_num, ev_pair, ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB e; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB e; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB e; obtain ⟨F, hF, h⟩ := H _ _ w B hB e; exact ⟨⟨F, hF⟩, h⟩
theorem tru_occN (k : ℕ) : Sat (occNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B = (k : 𝔐.N) → OccAt D L B := by
  simp only [occNX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, sat_eq, is_pw (is_v _) (is_v _) _ _, sat_occ (is_v _) (is_v _), ev_num, ev_fst, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB e; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB e; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB e; obtain ⟨F, hF, h⟩ := H _ _ w B hB e; exact ⟨⟨F, hF⟩, h⟩
theorem tru_cmpPN (k : ℕ) : Sat (cmpPNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B = (k : 𝔐.N) → CmpPAt D L B := by
  simp only [cmpPNX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_not, sat_lt, sat_mem, sat_wo, sat_eq, is_pw (is_v _) (is_v _) _ _, sat_leaP (is_v _) (is_v _), sat_lexS (is_v _), ev_num, ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB e; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB e; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB e; obtain ⟨F, hF, h⟩ := H _ _ w B hB e; exact ⟨⟨F, hF⟩, h⟩
end

/-! ### Derivable -/

/-- **RCA₀ proves: along each linear order, one function gives all least copies iff one function gives the first m elements for all m.** -/
theorem fst_prv : Prv RCA (tr fstX) := rca_prv_tr.{0} fun _ _ => tru_fst.mpr fun _ _ l => lea_iff_fst l
/-- **RCA₀ proves the same for the lists of all minimal copies**, along each infinite good order. -/
theorem fstL_prv : Prv RCA (tr fstLX) := rca_prv_tr.{0} fun _ _ => tru_fstL.mpr fun _ _ l => lis_iff_fst l
/-- **RCA₀ proves: IΣ⁰₂ iff, for ξ ↦ β + ξ, all nonempty sets of copies of closed tuples have minimal elements.** -/
theorem minB_prv : Prv RCA (isigSent ⟺ tr minBX) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_isig.trans (minB_iff.symm.trans (tru_minB.symm.trans (tru_tr _).symm)))
/-- **RCA₀ proves: ACA₀ iff ω^X is a well-order for every well-order X.** -/
theorem pw_prv : Prv RCA (tr (rangeX ⟺ pwX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (pw_iff.symm.trans tru_pw.symm))
/-- **RCA₀ proves: ACA₀ iff, for ξ ↦ β + ξ, along every well-order and for every β one function gives all least copies.** -/
theorem leaF_prv : Prv RCA (tr (rangeX ⟺ leaFX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (leaFB_iff.symm.trans tru_leaF.symm))

/-- **For each standard k RCA₀ proves: nonempty sets of copies of a closed pattern with k places have minimal elements.** -/
theorem minN_prv (k : ℕ) : Prv RCA (tr (minNX k)) := rca_prv_tr.{0} fun _ _ => (tru_minN k).mpr fun _ _ w _ A e => min_fix k w A e
theorem minBN_prv (k : ℕ) : Prv RCA (tr (minBNX k)) := rca_prv_tr.{0} fun _ _ => (tru_minBN k).mpr fun _ _ w _ hB _ hy e _ hC ne sub => minB_fix k w hB hy e hC ne sub
/-- **For each standard k RCA₀ proves, for β with k terms: every closed tuple has a least copy**, -/
theorem leaN_prv (k : ℕ) : Prv RCA (tr (leaNX k)) := rca_prv_tr.{0} fun _ _ => (tru_leaN k).mpr fun _ _ w _ hB e => lea_fix k w hB e
/-- **one set compares all least copies**, -/
theorem cmpN_prv (k : ℕ) : Prv RCA (tr (cmpNX k)) := rca_prv_tr.{0} fun _ _ => (tru_cmpN k).mpr fun _ _ w _ hB e => cmp_fix k w hB e
/-- **one set decides which data occur**, -/
theorem occN_prv (k : ℕ) : Prv RCA (tr (occNX k)) := rca_prv_tr.{0} fun _ _ => (tru_occN k).mpr fun _ _ w _ hB e => occ_fix k w hB e
/-- **one set compares the least copies of all data.** -/
theorem cmpPN_prv (k : ℕ) : Prv RCA (tr (cmpPNX k)) := rca_prv_tr.{0} fun _ _ => (tru_cmpPN k).mpr fun _ _ w _ hB e => cmpP_fix k w hB e

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.fst_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.minB_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.pw_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.cmpPN_prv
