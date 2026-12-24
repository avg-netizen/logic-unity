import LogicUnity.CrossRepo.RoadWeakBaseOmrAca
import LogicUnity.CrossRepo.RoadWeakBaseOmrIso

/-!
# WEAK BASE: one function to all least copies, isomorphism and representation, as sentences derivable in RCA₀

* **`leaFM_prv`**: "the range of every injective function exists" (that is ACA₀) iff over every well-order Y one function gives the least copies of all closed tuples, for the map ω·ξ over ω + Y. **`fstM_prv`**: for each infinite linear order Y one function gives all least copies iff one function gives the first m elements of Y for all m.
* **`isoM_prv`, `isoB_prv`**: two closed tuples, over two linear orders, have a common datum iff there is an isomorphism between them; for ω·ξ, and for ξ ↦ β + ξ and ξ ↦ β′ + ξ.
* **`repM_prv`**: one set O, for all linear orders Y: an increasing tuple of names over ω + Y is closed iff its datum is in O; and O is the set of the data that occur over ω + ω. **`repB_prv`**: for ξ ↦ β + ξ: an increasing tuple is closed iff its datum is the datum of a closed tuple over the numbers, for some β₀.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Hnd LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### The notions as formulas -/

section
variable {n k : ℕ}
/-- "One function gives the least copies of all closed tuples over ω + (X1, X0)." -/
def fLeaFM : Fml XTm 0 2 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ fClosedM (vCl X2) (vCl X1) v1 ⟹ fLeastM (vCl X2) (vCl X1) v1 v0)))
/-- "h is an order isomorphism of the places of y and c." -/
def fIsoP (y c h : XTm n) : Fml XTm n k := (fSeq h ⋏ .fst h ≐ .fst y) ⋏ .ball (.fst y) (xent (up h) v0 ≺ .fst (up c)) ⋏ .ball (.fst c) (.bex (.fst (up y)) (xent (up2 h) v0 ≐ v1)) ⋏
  .ball (.fst y) (.ball v0 (xent (up2 h) v0 ≺ xent (up2 h) v1))
/-- "h keeps the two relations without the map." -/
def fIsoR (D L D' L' : Cl k) (y c h : XTm n) : Fml XTm n k :=
  .ball (.fst y) (.ball (.fst (up y)) (.ball (.fst (up2 y)) (.ball (.fst (up3 y)) (∼(v2 ≺ v3) ⟹ ∼(v0 ≺ v1) ⟹
    (fEas D L (xent (up (up3 y)) v3) (xent (up (up3 y)) v2) (xent (up (up3 y)) v1) (xent (up (up3 y)) v0) ⟺
      fEas D' L' (xent (up (up3 c)) (xent (up (up3 h)) v3)) (xent (up (up3 c)) (xent (up (up3 h)) v2)) (xent (up (up3 c)) (xent (up (up3 h)) v1)) (xent (up (up3 c)) (xent (up (up3 h)) v0))))))) ⋏
  .ball (.fst y) (.ball (.fst (up y)) (v1 ≺ v0 ⟹ (fTig D L (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fTig D' L' (xent (up2 c) (xent (up2 h) v1)) (xent (up2 c) (xent (up2 h) v0)))))
/-- "h is an isomorphism for ξ ↦ B + ξ and ξ ↦ B' + ξ." -/
def fIsoB (D L : Cl k) (B : XTm n) (D' L' : Cl k) (B' y c h : XTm n) : Fml XTm n k := fIsoP y c h ⋏ fIsoR D L D' L' y c h ⋏
  .ball (.fst y) (.ball (.fst (up y)) (fAddR L (up2 B) (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fAddR L' (up2 B') (xent (up2 c) (xent (up2 h) v1)) (xent (up2 c) (xent (up2 h) v0))))
/-- "h is an isomorphism for ω·ξ." -/
def fIsoM (D L D' L' : Cl k) (y c h : XTm n) : Fml XTm n k := fIsoP y c h ⋏ fIsoR (fFD D) (fFL L) (fFD D') (fFL L') y c h ⋏
  .ball (.fst y) (.ball (.fst (up y)) (fSh (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fSh (xent (up2 c) (xent (up2 h) v1)) (xent (up2 c) (xent (up2 h) v0))))
/-- "P is the datum of a closed tuple over the numbers, for some β₀." -/
def fPatB (P : XTm n) : Fml XTm n k := .ex (fPw fUniv fNLt v0 ⋏ fOcc fUniv fNLt v0 (up P))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L D' L' : Cl k} {A S A' S' : Set 𝔐.N}
theorem isoP_def {y c h : 𝔐.N} : IsoP y c h ↔ (IsSeq h ∧ len h = len y) ∧ (∀ p, p < len y → ent h p < len c) ∧ (∀ q, q < len c → ∃ p, p < len y ∧ ent h p = q) ∧ ∀ p, p < len y → ∀ q, q < p → ent h q < ent h p :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
theorem sat_isoP (y c h : XTm n) (v : Fin n → 𝔐.N) : Sat (fIsoP y c h : Fml XTm n k) v V ↔ IsoP (ev y v) (ev c v) (ev h v) := by
  rw [isoP_def]
  simp only [fIsoP, sat_and, sat_ball, sat_bex, sat_seq, sat_eq, sat_lt, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_isoR (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (y c g : XTm n) (v : Fin n → 𝔐.N) : Sat (fIsoR D L D' L' y c g) v V ↔ IsoR A S A' S' (ev y v) (ev c v) (ev g v) := by
  simp only [fIsoR, sat_and, sat_ball, sat_imp, sat_iff, sat_not, sat_lt, sat_eas hD h, sat_eas hD' h', sat_tig hD h, sat_tig hD' h', ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, not_lt]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
/-- **The formula says `IsoB`.** -/
theorem sat_isoB (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (B B' y c g : XTm n) (v : Fin n → 𝔐.N) : Sat (fIsoB D L B D' L' B' y c g) v V ↔ IsoB A S (ev B v) A' S' (ev B' v) (ev y v) (ev c v) (ev g v) := by
  simp only [fIsoB, sat_and, sat_ball, sat_iff, sat_isoP, sat_isoR hD h hD' h', sat_addR h, sat_addR h', ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
/-- **The formula says `IsoM`.** -/
theorem sat_isoM (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (y c g : XTm n) (v : Fin n → 𝔐.N) : Sat (fIsoM D L D' L' y c g) v V ↔ IsoM A S A' S' (ev y v) (ev c v) (ev g v) := by
  simp only [fIsoM, sat_and, sat_ball, sat_iff, sat_isoP, sat_isoR (is_fd hD) (is_fl h) (is_fd hD') (is_fl h'), sat_sh, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_patB (P : XTm n) (v : Fin n → 𝔐.N) : Sat (fPatB P : Fml XTm n k) v V ↔ PatB (ev P v) := by
  simp only [fPatB, sat_ex, sat_and, is_pw is_univ is_nlt _ _, sat_occ is_univ is_nlt, ev_up, ev_v0]; rfl
theorem sat_leaFM (D L : 𝔐.sets) : Sat fLeaFM (nil (α := 𝔐.N)) (cns L (cns D nil)) ↔ LeaFM D.1 L.1 := by
  simp only [fLeaFM, sat_exS, sat_all, sat_and, sat_imp, sat_fun, sat_mem, sat_closedM (is_v _) (is_v _), sat_leastM (is_v _) (is_v _), ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F.1, f, fun m => h m _ (f.pair_val m)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun m e k => f.val_eq.mpr k ▸ h m⟩⟩
end

/-! ### The sentences -/

/-- "For all well-orders (X1, X0) one function gives the least copies of all closed tuples over ω + (X1, X0)." -/
def leaFMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ fLeaFM))
/-- "For all infinite linear orders (X1, X0): there is such a function iff one function gives the first m elements for all m." -/
def fstMX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ fInfO (vCl X1) (vCl X0) ⟹ (fLeaFM ⟺ fFst)))
/-- "For all linear orders (X3, X2) and (X1, X0) and closed tuples v1 over ω + (X3, X2) and v0 over ω + (X1, X0): they have a common datum iff there is an isomorphism." -/
def isoMX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fLin X3 X2 ⟹ fLin X1 X0 ⟹ .all (.all (fClosedM (vCl X3) (vCl X2) v1 ⟹ fClosedM (vCl X1) (vCl X0) v0 ⟹
  (.ex (fDatM (vCl X3) (vCl X2) v0 v2 ⋏ fDatM (vCl X1) (vCl X0) v0 v1) ⟺ .ex (fIsoM (vCl X3) (vCl X2) (vCl X1) (vCl X0) v2 v1 v0))))))))
/-- The same for ξ ↦ v3 + ξ over (X3, X2) and ξ ↦ v2 + ξ over (X1, X0). -/
def isoBX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fLin X3 X2 ⟹ .all (.all (.all (.all (fPw (vCl X3) (vCl X2) v3 ⟹ fClosedB (vCl X3) (vCl X2) v3 v1 ⟹ fClosedB (vCl X1) (vCl X0) v2 v0 ⟹
  (.ex (fDat (vCl X3) (vCl X2) v4 v0 v2 ⋏ fDat (vCl X1) (vCl X0) v3 v0 v1) ⟺ .ex (fIsoB (vCl X3) (vCl X2) v4 (vCl X1) (vCl X0) v3 v2 v1 v0))))))))))
/-- "There is a set X0, the set of the data that occur over ω + ω, such that for all linear orders an increasing tuple of names is closed iff its datum is in this set." -/
def repMX : Fml XTm 0 0 := .exS (.all (v0 ε X0 ⟺ fOccM fUniv fNLt v0) ⋏ .allS (.allS (fLin X1 X0 ⟹ .all (fNmT (fFD (vCl X1)) (fFL (vCl X0)) v0 ⟹
  (fClosedM (vCl X1) (vCl X0) v0 ⟺ .ex (v0 ε X2 ⋏ fDatM (vCl X1) (vCl X0) v0 v1))))))
/-- "For all linear orders (X1, X0), names v1 and increasing tuples v0 of names: v0 is closed for ξ ↦ v1 + ξ iff its datum is a pattern." -/
def repBX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (fPw (vCl X1) (vCl X0) v1 ⟹ fNmT (vCl X1) (vCl X0) v0 ⟹
  (fClosedB (vCl X1) (vCl X0) v1 v0 ⟺ .ex (fPatB v0 ⋏ fDat (vCl X1) (vCl X0) v2 v0 v1))))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_leaFM : Sat leaFMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → LeaFM D L := by
  simp only [leaFMX, sat_allS, sat_imp, sat_wo, sat_leaFM, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_fstM : Sat fstMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → InfO D L → (LeaFM D L ↔ FstF D L) := by
  simp only [fstMX, sat_allS, sat_imp, sat_iff, sat_lin, sat_leaFM, sat_fst, sat_infO (is_v _) (is_v _), X0_val, X1_val]
  exact ⟨fun H D L l => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l, fun H D L l => H _ _ l⟩
theorem tru_isoM : Sat isoMX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' : Set 𝔐.N, Lin D L → Lin D' L' → ∀ y c, ClosedM D L y → ClosedM D' L' c → ((∃ P, DatM D L P y ∧ DatM D' L' P c) ↔ ∃ h, IsoM D L D' L' y c h) := by
  simp only [isoMX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_lin, sat_closedM (is_v _) (is_v _), sat_datM (is_v _) (is_v _), sat_isoM (is_v _) (is_v _) (is_v _) (is_v _), ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val, X3_val]
  exact ⟨fun H D L D' L' l l' => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ ⟨D', l'.dom⟩ ⟨L', l'.graph⟩ l l', fun H D L D' L' l l' => H _ _ _ _ l l'⟩
theorem tru_isoB : Sat isoBX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' : 𝔐.sets, Lin D.1 L.1 → ∀ B B' y c, B ∈ Pw D.1 L.1 → ClosedB D.1 L.1 B y → ClosedB D'.1 L'.1 B' c →
    ((∃ P, DatB D.1 L.1 B P y ∧ DatB D'.1 L'.1 B' P c) ↔ ∃ h, IsoB D.1 L.1 B D'.1 L'.1 B' y c h) := by
  simp only [isoBX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_dat (is_v _) (is_v _), sat_isoB (is_v _) (is_v _) (is_v _) (is_v _), ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val, X3_val]
  exact Iff.rfl
theorem tru_repM : Sat repMX (nil (α := 𝔐.N)) nil ↔ ∃ O : Set 𝔐.N, O ∈ 𝔐.sets ∧ (∀ P, P ∈ O ↔ OccM Set.univ (NLt 𝔐) P) ∧
    ∀ D L : Set 𝔐.N, Lin D L → ∀ y, Tup (Pw (FD D) (FL L)) (LexL (FL L)) (len y) y → (ClosedM D L y ↔ ∃ P, P ∈ O ∧ DatM D L P y) := by
  simp only [repMX, sat_exS, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_lin, sat_mem, sat_occM is_univ is_nlt, sat_nmT (is_fd (is_v _)) (is_fl (is_v _)), sat_closedM (is_v _) (is_v _), sat_datM (is_v _) (is_v _), ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · rintro ⟨O, h1, h⟩; exact ⟨O.1, O.2, h1, fun D L l => h ⟨D, l.dom⟩ ⟨L, l.graph⟩ l⟩
  · rintro ⟨O, hO, h1, h⟩; exact ⟨⟨O, hO⟩, h1, fun D L l => h _ _ l⟩
theorem tru_repB : Sat repBX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → ∀ B y, B ∈ Pw D L → Tup (Pw D L) (LexL L) (len y) y → (ClosedB D L B y ↔ ∃ P, PatB P ∧ DatB D L B P y) := by
  simp only [repBX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_nmT (is_v _) (is_v _), sat_closedB (is_v _) (is_v _), sat_patB, sat_dat (is_v _) (is_v _), ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D L l => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l, fun H D L l => H _ _ l⟩
end

/-! ### Derivable -/

/-- **RCA₀ proves: ACA₀ iff over every well-order Y one function gives the least copies of all closed tuples, for ω·ξ over ω + Y.** ACA₀ is written as "the range of every injective function exists". -/
theorem leaFM_prv : Prv RCA (tr (rangeX ⟺ leaFMX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (leaFM_iff.symm.trans tru_leaFM.symm))
/-- **RCA₀ proves: for each infinite linear order Y one function gives all least copies iff one function gives the first m elements for all m.** -/
theorem fstM_prv : Prv RCA (tr fstMX) := rca_prv_tr.{0} fun _ _ => tru_fstM.mpr fun _ _ l I => leaFM_iff_fst l I
/-- **RCA₀ proves the isomorphism theorem for ω·ξ**, -/
theorem isoM_prv : Prv RCA (tr isoMX) := rca_prv_tr.{0} fun _ _ => tru_isoM.mpr fun _ _ _ _ l l' _ _ hy hc => isoM_iff l l' hy hc
/-- **and for ξ ↦ β + ξ.** -/
theorem isoB_prv : Prv RCA (tr isoBX) := rca_prv_tr.{0} fun _ _ => tru_isoB.mpr fun _ _ _ _ l _ _ _ _ hB hy hc => isoB_iff l hB hy hc
/-- **RCA₀ proves the representation theorem for ω·ξ, with one set of patterns for all linear orders Y**, -/
theorem repM_prv : Prv RCA (tr repMX) := rca_prv_tr.{0} fun _ _ => tru_repM.mpr rep_mul
/-- **and the representation theorem for ξ ↦ β + ξ.** -/
theorem repB_prv : Prv RCA (tr repBX) := rca_prv_tr.{0} fun _ _ => tru_repB.mpr fun _ _ l _ _ hB hy => rep_add l hB hy

end LogicUnity.CrossRepo.WeakBase.Omr
