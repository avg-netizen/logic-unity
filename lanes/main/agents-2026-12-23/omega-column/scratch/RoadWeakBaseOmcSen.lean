import RoadWeakBaseOmcNam
import RoadWeakBaseOmcBel
import RoadWeakBaseOmcMin
import RoadWeakBaseOmcRec
import LogicUnity.CrossRepo.RoadWeakBaseResMulSen
import LogicUnity.CrossRepo.RoadWeakBaseHndSen

/-!
# WEAK BASE: the level with the map ω·ξ over ω + Y, as sentences derivable in RCA₀

Each sentence speaks of all well-orders Y (or linear orders, where this is said) and of the names over ω + Y.

* **`supM_prv`**: each finite set of names has a least finite closed superset (Y linear).
* **`leaM_prv`, `cmpM_prv`, `occM_prv`, `cmpPM_prv`**: each closed tuple has a least copy; one set compares all least copies; one set decides which data occur; one set compares the least copies of all data. **`cmpAll_prv`, `occAll_prv`**: one comparing set for all Y at once; one set O and one function R such that, for all linear Y, a datum P occurs iff P is in O and Y has R(P) elements.
* **`belM_prv`**: for each name a over ω + Y one set decides which data occur below a.
* **`minM_prv`**: IΣ⁰₂ iff each nonempty set of copies of a closed tuple has a minimal element. `minMN_prv k`: for closed tuples with k members, for each standard k.
* **`recM_prv`, `recB_prv`**: a function between names keeps all patterns iff it comes from an increasing function between the orders; for ω·ξ, and for ξ ↦ β + ξ.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### The notions as formulas -/

section
variable {n k : ℕ}
/-- "x is a value of ω·ξ." -/
def fValM (D L : Cl k) (x : XTm n) : Fml XTm n k := .ex (fPw (fFD D) (fFL L) v0 ⋏ fSh v0 (up x))
/-- "c is a copy of y." -/
def fCopM (D L : Cl k) (y c : XTm n) : Fml XTm n k :=
  fCopB (fFD D) (fFL L) 0 y c ⋏ .ball (.fst y) (.ball (.fst (up y)) (fSh (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fSh (xent (up2 c) v1) (xent (up2 c) v0))) ⋏
  .ball (.fst y) (fValM D L (xent (up y) v0) ⟺ fValM D L (xent (up c) v0))
/-- "c is the least copy of y." -/
def fLeastM (D L : Cl k) (y c : XTm n) : Fml XTm n k := fCopM D L y c ⋏ .all (fCopM D L (up y) v0 ⟹ .ball (.fst (up y)) ∼(fLexS (fFL L) (xent v1 v0) (xent (up2 c) v0)))
/-- "The datum P occurs." -/
def fOccM (D L : Cl k) (P : XTm n) : Fml XTm n k := .ex (fClosedM D L v0 ⋏ fDatM D L (up P) v0)
/-- "The datum P occurs below the name a." -/
def fOccLt (D L : Cl k) (a P : XTm n) : Fml XTm n k := .ex ((fClosedM D L v0 ⋏ fDatM D L (up P) v0) ⋏ .ball (.fst v0) (fLexS (fFL L) (xent v1 v0) (up2 a)))
/-- "c is the least closed tuple with the datum P." -/
def fLeaPM (D L : Cl k) (P c : XTm n) : Fml XTm n k :=
  (fClosedM D L c ⋏ fDatM D L P c) ⋏ .all (fClosedM D L v0 ⟹ fDatM D L (up P) v0 ⟹ .ball (.fst (up c)) ∼(fLexS (fFL L) (xent v1 v0) (xent (up2 c) v0)))
/-- "c is an increasing tuple of names over (D, L)." -/
def fNmT (D L : Cl k) (c : XTm n) : Fml XTm n k := fTup (fPw D L) (fLexL L) (.fst c) c
/-- "G keeps all patterns of the level with ω·ξ." -/
def fKeepM (D L D' L' G : Fin k) : Fml XTm n k := .all (.all (.all (fClosedM (vCl D) (vCl L) v2 ⟹ fDatM (vCl D) (vCl L) v1 v2 ⟹ fSeq v0 ⟹ .fst v0 ≐ .fst v2 ⟹ .ball (.fst v2) (xpair (xent v3 v0) (xent v1 v0) ε G) ⟹
  fNmT (fFD (vCl D')) (fFL (vCl L')) v0 ⋏ fDatM (vCl D') (vCl L') v1 v0)))
/-- "G keeps all patterns of the levels with ξ ↦ B + ξ and ξ ↦ B' + ξ." -/
def fKeepB (D L D' L' G : Fin k) (B B' : XTm n) : Fml XTm n k := .all (.all (.all (fClosedB (vCl D) (vCl L) (up3 B) v2 ⟹ fDat (vCl D) (vCl L) (up3 B) v1 v2 ⟹ fSeq v0 ⟹ .fst v0 ≐ .fst v2 ⟹
  .ball (.fst v2) (xpair (xent v3 v0) (xent v1 v0) ε G) ⟹ fNmT (vCl D') (vCl L') v0 ⋏ fDat (vCl D') (vCl L') (up3 B') v1 v0)))
/-- "z is x with F applied to each exponent." -/
def fApB (D F : Fin k) (x z : XTm n) : Fml XTm n k := fSeqR (fun s t => s ε D ⋏ xpair s t ε F) x z
/-- "z is x with F applied to the exponents in Y, the finite ones unchanged." -/
def fApM (D F : Fin k) (x z : XTm n) : Fml XTm n k :=
  fSeqR (fun s t => (s ≐ xpair 0 (.snd s) ⋏ t ≐ s) ⋎ (s ≐ xpair 1 (.snd s) ⋏ t ≐ xpair 1 (.snd t) ⋏ (.snd s ε D ⋏ xpair (.snd s) (.snd t) ε F))) x z
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L : Cl k} {A S : Set 𝔐.N}
theorem sat_valM (hD : Is V D A) (h : Is V L S) (x : XTm n) (v : Fin n → 𝔐.N) : Sat (fValM D L x) v V ↔ ValM A S (ev x v) := by
  simp only [fValM, sat_ex, sat_and, is_pw (is_fd hD) (is_fl h) _ _, sat_sh, ev_up, ev_v0]; rfl
/-- **The formula says `CopM`.** -/
theorem sat_copM (hD : Is V D A) (h : Is V L S) (y c : XTm n) (v : Fin n → 𝔐.N) : Sat (fCopM D L y c) v V ↔ CopM A S (ev y v) (ev c v) := by
  simp only [fCopM, sat_and, sat_iff, sat_ball, sat_copB (is_fd hD) (is_fl h), sat_valM hD h, sat_sh, ev_zero, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
theorem sat_leastM (hD : Is V D A) (h : Is V L S) (y c : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeastM D L y c) v V ↔ LeastM A S (ev y v) (ev c v) := by
  simp only [fLeastM, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_copM hD h, sat_lexS (is_fl h), ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_occM (hD : Is V D A) (h : Is V L S) (P : XTm n) (v : Fin n → 𝔐.N) : Sat (fOccM D L P) v V ↔ OccM A S (ev P v) := by
  simp only [fOccM, sat_ex, sat_and, sat_closedM hD h, sat_datM hD h, ev_up, ev_v0]; rfl
theorem sat_occLt (hD : Is V D A) (h : Is V L S) (a P : XTm n) (v : Fin n → 𝔐.N) : Sat (fOccLt D L a P) v V ↔ OccLt A S (ev a v) (ev P v) := by
  simp only [fOccLt, sat_ex, sat_and, sat_ball, sat_closedM hD h, sat_datM hD h, sat_lexS (is_fl h), ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_leaPM (hD : Is V D A) (h : Is V L S) (P c : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeaPM D L P c) v V ↔ LeaPM A S (ev P v) (ev c v) := by
  simp only [fLeaPM, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_closedM hD h, sat_datM hD h, sat_lexS (is_fl h), ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_nmT (hD : Is V D A) (h : Is V L S) (c : XTm n) (v : Fin n → 𝔐.N) : Sat (fNmT D L c) v V ↔ Tup (Pw A S) (LexL S) (len (ev c v)) (ev c v) := sat_tup (is_pw hD h) (is_lexL h) _ _ v
/-- **The formula says `KeepM`.** -/
theorem sat_keepM (D L D' L' G : Fin k) (g : IsFun (V G).1) (v : Fin n → 𝔐.N) : Sat (fKeepM D L D' L' G) v V ↔ KeepM (V D).1 (V L).1 (V D').1 (V L').1 g.val := by
  simp only [fKeepM, sat_and, sat_all, sat_imp, sat_seq, sat_eq, sat_ball, sat_mem, sat_closedM (is_v _) (is_v _), sat_datM (is_v _) (is_v _), sat_nmT (is_fd (is_v _)) (is_fl (is_v _)), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, ← g.val_eq]
  simp only [KeepM, eq_comm (b := g.val _)]; rfl
/-- **The formula says `KeepB`.** -/
theorem sat_keepB (D L D' L' G : Fin k) (g : IsFun (V G).1) (B B' : XTm n) (v : Fin n → 𝔐.N) : Sat (fKeepB D L D' L' G B B') v V ↔ KeepB (V D).1 (V L).1 (ev B v) (V D').1 (V L').1 (ev B' v) g.val := by
  simp only [fKeepB, sat_and, sat_all, sat_imp, sat_seq, sat_eq, sat_ball, sat_mem, sat_closedB (is_v _) (is_v _), sat_dat (is_v _) (is_v _), sat_nmT (is_v _) (is_v _), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, ← g.val_eq]
  simp only [KeepB, eq_comm (b := g.val _)]; rfl
theorem sat_apB (D F : Fin k) (f : IsFun (V F).1) (x z : XTm n) (v : Fin n → 𝔐.N) : Sat (fApB D F x z) v V ↔ SeqR (Ap (V D).1 f) (ev x v) (ev z v) :=
  sat_seqR (fun s t v => by simp only [sat_and, sat_mem, ev_pair, ← f.val_eq]; rfl) x z v
theorem sat_apM (D F : Fin k) (f : IsFun (V F).1) (x z : XTm n) (v : Fin n → 𝔐.N) : Sat (fApM D F x z) v V ↔ SeqR (RM (Ap (V D).1 f)) (ev x v) (ev z v) :=
  sat_seqR (fun s t v => by simp only [sat_or, sat_and, sat_eq, sat_mem, ev_pair, ev_snd, ev_zero, ev_one, ← f.val_eq]; rfl) x z v
end

/-! ### The sentences -/

/-- "For all linear orders (X1, X0) and each sequence v0 of names over ω + (X1, X0) there is a least closed superset." -/
def supMX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.ball (.fst v0) (fPw (fFD (vCl X1)) (fFL (vCl X0)) (xent v1 v0)) ⟹ .ex (fHullM (vCl X1) (vCl X0) v1 v0))))
def leaMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fClosedM (vCl X1) (vCl X0) v0 ⟹ .ex (fLeastM (vCl X1) (vCl X0) v1 v0))))
def cmpMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (.all (.all (fClosedM (vCl X2) (vCl X1) v1 ⟹ fClosedM (vCl X2) (vCl X1) v0 ⟹
  .all (.all (fLeastM (vCl X2) (vCl X1) v3 v1 ⟹ fLeastM (vCl X2) (vCl X1) v2 v0 ⟹ .ball (.fst v3) (.ball (.fst v3) (xpair (xpair v5 v1) (xpair v4 v0) ε X0 ⟺ fLexS (fFL (vCl X1)) (xent v3 v1) (xent v2 v0))))))))))
def occMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (.all (v0 ε X0 ⟺ fOccM (vCl X2) (vCl X1) v0))))
def belMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (fFD (vCl X1)) (fFL (vCl X0)) v0 ⟹ .exS (.all (v0 ε X0 ⟺ fOccLt (vCl X2) (vCl X1) v1 v0)))))
def cmpPMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (.all (.all (.all (.all (xpair (xpair v3 v1) (xpair v2 v0) ε X0 ⟺
  .ex (.ex ((fLeaPM (vCl X2) (vCl X1) v5 v1 ⋏ fLeaPM (vCl X2) (vCl X1) v4 v0) ⋏ (v3 ≺ .fst v1 ⋏ v2 ≺ .fst v0) ⋏ ∼(fLexS (fFL (vCl X1)) (xent v0 v2) (xent v1 v3)))))))))))
/-- "There is one set X2 such that for all well-orders (X1, X0) and all data v3, v2 with least copies v1, v0 the set X2 gives the order of their members." -/
def cmpAllX : Fml XTm 0 0 := .exS (.allS (.allS (fWO X1 X0 ⟹ .all (.all (.all (.all (fLeaPM (vCl X1) (vCl X0) v3 v1 ⟹ fLeaPM (vCl X1) (vCl X0) v2 v0 ⟹
  .ball (.fst v1) (.ball (.fst v1) (xpair (xpair v5 v1) (xpair v4 v0) ε X2 ⟺ fLexS (fFL (vCl X0)) (xent v3 v1) (xent v2 v0))))))))))
/-- "There are a set X3 and a function X2 such that for all linear orders (X1, X0) a datum v0 occurs iff it is in X3 and there is an increasing tuple of (X1, X0) whose length is the value of X2 at v0." -/
def occAllX : Fml XTm 0 0 := .exS (.exS (fFun X0 ⋏ .allS (.allS (fLin X1 X0 ⟹ .all (fOccM (vCl X1) (vCl X0) v0 ⟺ v0 ε X3 ⋏ .ex (xpair v1 v0 ε X2 ⋏ .ex (fTup (vCl X1) (vCl X0) v1 v0)))))))
/-- "Each nonempty set of copies of v0 has a minimal element." -/
def fMinM : Fml XTm 1 2 := .allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopM (vCl X2) (vCl X1) v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLexS (fFL (vCl X1)) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1)))
def minMX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fClosedM (vCl X1) (vCl X0) v0 ⟹ fMinM)))
/-- For closed tuples with k members. -/
def minMNX (k : ℕ) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fClosedM (vCl X1) (vCl X0) v0 ⟹ .fst v0 ≐ numT k ⟹ fMinM)))
/-- "For linear orders (X4, X3), (X2, X1) and a function X0: X0 keeps all patterns for ω·ξ iff it comes from an increasing function." -/
def recMX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (.allS (fLin X4 X3 ⟹ fLin X2 X1 ⟹ fFun X0 ⟹
  (fKeepM X4 X3 X2 X1 X0 ⟺ .exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fPw (fFD (vCl X4.succ)) (fFL (vCl X4)) v1 ⟹ xpair v1 v0 ε X1 ⟹ fApM X4.succ X0 v1 v0)))))))))
/-- The same for ξ ↦ v1 + ξ over (X4, X3) and ξ ↦ v0 + ξ over (X2, X1). -/
def recBX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (.allS (fLin X4 X3 ⟹ fLin X2 X1 ⟹ fFun X0 ⟹ .all (.all (fPw (vCl X4) (vCl X3) v1 ⟹
  (fKeepB X4 X3 X2 X1 X0 v1 v0 ⟺ .exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fPw (vCl X4.succ) (vCl X4) v1 ⟹ xpair v1 v0 ε X1 ⟹ fApB X4.succ X0 v1 v0)) ⋏ fApB X4.succ X0 v1 v0)))))))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem tru_supM : Sat supMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → ∀ s, (∀ i, i < len s → ent s i ∈ Pw (FD D) (FL L)) → ∃ y, HullM D L s y := by
  simp only [supMX, sat_allS, sat_all, sat_ex, sat_imp, sat_ball, sat_lin, is_pw (is_fd (is_v _)) (is_fl (is_v _)) _ _, sat_hullM (is_v _) (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, ev_up, X0_val, X1_val]
  exact ⟨fun H D L l => H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l, fun H D L l => H _ _ l⟩
theorem tru_leaMX : Sat leaMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → LeaAtM D L := by
  simp only [leaMX, sat_allS, sat_all, sat_ex, sat_imp, sat_wo, sat_closedM (is_v _) (is_v _), sat_leastM (is_v _) (is_v _), ev_v0, v1_eq, ev_up, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_cmpM : Sat cmpMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → CmpAtM D L := by
  simp only [cmpMX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_ball, sat_mem, sat_wo, sat_closedM (is_v _) (is_v _), sat_leastM (is_v _) (is_v _), sat_lexS (is_fl (is_v _)), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w; exact ⟨F.1, F.2, h⟩
  · intro H D L w; obtain ⟨F, hF, h⟩ := H _ _ w; exact ⟨⟨F, hF⟩, h⟩
theorem tru_occM : Sat occMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → OccAtM D L := by
  simp only [occMX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, sat_occM (is_v _) (is_v _), ev_v0, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w; exact ⟨F.1, F.2, h⟩
  · intro H D L w; obtain ⟨F, hF, h⟩ := H _ _ w; exact ⟨⟨F, hF⟩, h⟩
theorem tru_belM : Sat belMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ a, a ∈ Pw (FD D) (FL L) → ∃ F, F ∈ 𝔐.sets ∧ ∀ P, P ∈ F ↔ OccLt D L a P := by
  simp only [belMX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, is_pw (is_fd (is_v _)) (is_fl (is_v _)) _ _, sat_occLt (is_v _) (is_v _), ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w a ha; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w a ha; exact ⟨F.1, F.2, h⟩
  · intro H D L w a ha; obtain ⟨F, hF, h⟩ := H _ _ w a ha; exact ⟨⟨F, hF⟩, h⟩
theorem tru_cmpPM : Sat cmpPMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → CmpPAtM D L := by
  simp only [cmpPMX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_not, sat_lt, sat_mem, sat_wo, sat_leaPM (is_v _) (is_v _), sat_lexS (is_fl (is_v _)), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w; exact ⟨F.1, F.2, h⟩
  · intro H D L w; obtain ⟨F, hF, h⟩ := H _ _ w; exact ⟨⟨F, hF⟩, h⟩
theorem tru_cmpAll : Sat cmpAllX (nil (α := 𝔐.N)) nil ↔ ∃ F, F ∈ 𝔐.sets ∧ ∀ D L : Set 𝔐.N, WO D L → ∀ P Q c c', LeaPM D L P c → LeaPM D L Q c' → ∀ p, p < len c → ∀ q, q < len c' → (RCA0.pair (RCA0.pair P p) (RCA0.pair Q q) ∈ F ↔ LexS (FL L) (ent c p) (ent c' q)) := by
  simp only [cmpAllX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_ball, sat_mem, sat_wo, sat_leaPM (is_v _) (is_v _), sat_lexS (is_fl (is_v _)), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · rintro ⟨F, H⟩; exact ⟨F.1, F.2, fun D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · rintro ⟨F, hF, H⟩; exact ⟨⟨F, hF⟩, fun D L w => H _ _ w⟩
theorem tru_occAll : Sat occAllX (nil (α := 𝔐.N)) nil ↔ ∃ O, O ∈ 𝔐.sets ∧ ∃ R, ∃ ρ : IsFun R, ∀ D L : Set 𝔐.N, Lin D L → ∀ P, OccM D L P ↔ P ∈ O ∧ ∃ e, Tup D L (ρ.val P) e := by
  simp only [occAllX, sat_allS, sat_exS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_mem, sat_fun, sat_lin, sat_occM (is_v _) (is_v _), sat_tup (is_v _) (is_v _), ev_pair, ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val, X3_val]
  constructor
  · rintro ⟨O, R, ρ, H⟩
    refine ⟨O.1, O.2, R.1, ρ, fun D L l P => (H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l P).trans (and_congr_right fun _ => ⟨fun ⟨r, h, e⟩ => ?_, fun e => ⟨_, ρ.pair_val P, e⟩⟩)⟩
    rw [ρ.val_eq.mpr h]; exact e
  · rintro ⟨O, hO, R, ρ, H⟩
    refine ⟨⟨O, hO⟩, ⟨R, ρ.mem⟩, ρ, fun D L l P => (H _ _ l P).trans (and_congr_right fun _ => ⟨fun e => ⟨_, ρ.pair_val P, e⟩, fun ⟨r, h, e⟩ => ?_⟩)⟩
    rw [ρ.val_eq.mpr h]; exact e

theorem sat_minM (D L : 𝔐.sets) (y : 𝔐.N) : Sat fMinM (cns y nil) (cns L (cns D nil)) ↔ ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopM D.1 L.1 y c) →
    ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS (FL L.1) (ent c p) (ent c' p)) → c' = c := by
  simp only [fMinM, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_mem, sat_eq, sat_copM (is_v _) (is_v _), sat_lexS (is_fl (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H C hC => H ⟨C, hC⟩, fun H C => H C.1 C.2⟩
theorem tru_minM : Sat minMX (nil (α := 𝔐.N)) nil ↔ MinM 𝔐 := by
  simp only [minMX, sat_allS, sat_all, sat_imp, sat_wo, sat_closedM (is_v _) (is_v _), sat_minM, ev_v0, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_minMN (k : ℕ) : Sat (minMNX k) (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ y, ClosedM D L y → len y = (k : 𝔐.N) → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopM D L y c) →
    ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS (FL L) (ent c p) (ent c' p)) → c' = c := by
  simp only [minMNX, sat_allS, sat_all, sat_imp, sat_wo, sat_eq, sat_closedM (is_v _) (is_v _), sat_minM, ev_num, ev_fst, ev_v0, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩

theorem tru_recM : Sat recMX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' G : Set 𝔐.N, Lin D L → Lin D' L' → ∀ g : IsFun G,
    (KeepM D L D' L' g.val ↔ ∃ F, ∃ σ : IsFun F, Inc D L D' L' σ ∧ ∀ x, x ∈ Pw (FD D) (FL L) → SeqR (RM (Ap D σ)) x (g.val x)) := by
  have key (D L D' L' G : 𝔐.sets) (g : IsFun G.1) : Sat (n := 0) (.exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fPw (fFD (vCl X4.succ)) (fFL (vCl X4)) v1 ⟹ xpair v1 v0 ε X1 ⟹ fApM X4.succ X0 v1 v0))) : Fml XTm 0 5) nil
      (cns G (cns L' (cns D' (cns L (cns D nil))))) ↔ ∃ F, ∃ σ : IsFun F, Inc D.1 L.1 D'.1 L'.1 σ ∧ ∀ x, x ∈ Pw (FD D.1) (FL L.1) → SeqR (RM (Ap D.1 σ)) x (g.val x) := by
    rw [sat_exS]
    constructor
    · rintro ⟨F, h⟩
      rw [sat_and, sat_fun, sat_and] at h
      obtain ⟨f, h1, h2⟩ := h
      refine ⟨F.1, f, (sat_inc _ _ _ _ _ f _).mp h1, fun x hx => ?_⟩
      have := h2 x (g.val x)
      rw [sat_imp, sat_imp] at this
      exact (sat_apM _ _ f _ _ _).mp (this ((is_pw (is_fd (is_v _)) (is_fl (is_v _)) _ _).mpr hx) (g.pair_val x))
    · rintro ⟨F, f, h1, h2⟩
      refine ⟨⟨F, f.mem⟩, ?_⟩
      rw [sat_and, sat_fun, sat_and]
      refine ⟨f, (sat_inc _ _ _ _ _ f _).mpr h1, fun x y => ?_⟩
      rw [sat_imp, sat_imp]
      intro hx hy
      have hy : RCA0.pair x y ∈ G.1 := hy
      refine (sat_apM _ _ f _ _ _).mpr ?_
      have := h2 x ((is_pw (is_fd (is_v _)) (is_fl (is_v _)) _ _).mp hx)
      rwa [g.val_eq.mpr hy] at this
  simp only [recMX, sat_allS, sat_imp, sat_iff, sat_lin, sat_fun, X0_val, X1_val, X2_val, X3_val, X4_val]
  constructor
  · intro H D L D' L' G l l' g
    have := H ⟨D, l.dom⟩ ⟨L, l.graph⟩ ⟨D', l'.dom⟩ ⟨L', l'.graph⟩ ⟨G, g.mem⟩ l l' g
    exact (sat_keepM _ _ _ _ _ g _).symm.trans (this.trans (key ..))
  · intro H D L D' L' G l l' g
    exact (sat_keepM _ _ _ _ _ g _).trans ((H _ _ _ _ _ l l' g).trans (key ..).symm)

theorem tru_recB : Sat recBX (nil (α := 𝔐.N)) nil ↔ ∀ D L D' L' G : Set 𝔐.N, Lin D L → Lin D' L' → ∀ g : IsFun G, ∀ B B', B ∈ Pw D L →
    (KeepB D L B D' L' B' g.val ↔ ∃ F, ∃ σ : IsFun F, Inc D L D' L' σ ∧ (∀ x, x ∈ Pw D L → SeqR (Ap D σ) x (g.val x)) ∧ SeqR (Ap D σ) B B') := by
  have key (D L D' L' G : 𝔐.sets) (g : IsFun G.1) (B B' : 𝔐.N) : Sat (n := 2) (.exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fPw (vCl X4.succ) (vCl X4) v1 ⟹ xpair v1 v0 ε X1 ⟹ fApB X4.succ X0 v1 v0)) ⋏ fApB X4.succ X0 v1 v0) : Fml XTm 2 5) (cns B' (cns B nil))
      (cns G (cns L' (cns D' (cns L (cns D nil))))) ↔ ∃ F, ∃ σ : IsFun F, Inc D.1 L.1 D'.1 L'.1 σ ∧ (∀ x, x ∈ Pw D.1 L.1 → SeqR (Ap D.1 σ) x (g.val x)) ∧ SeqR (Ap D.1 σ) B B' := by
    rw [sat_exS]
    constructor
    · rintro ⟨F, h⟩
      rw [sat_and, sat_fun, sat_and, sat_and] at h
      obtain ⟨f, h1, h2, h3⟩ := h
      refine ⟨F.1, f, (sat_inc _ _ _ _ _ f _).mp h1, fun x hx => ?_, (sat_apB _ _ f _ _ _).mp h3⟩
      have := h2 x (g.val x)
      rw [sat_imp, sat_imp] at this
      exact (sat_apB _ _ f _ _ _).mp (this ((is_pw (is_v _) (is_v _) _ _).mpr hx) (g.pair_val x))
    · rintro ⟨F, f, h1, h2, h3⟩
      refine ⟨⟨F, f.mem⟩, ?_⟩
      rw [sat_and, sat_fun, sat_and, sat_and]
      refine ⟨f, (sat_inc _ _ _ _ _ f _).mpr h1, fun x y => ?_, (sat_apB _ _ f _ _ _).mpr h3⟩
      rw [sat_imp, sat_imp]
      intro hx hy
      have hy : RCA0.pair x y ∈ G.1 := hy
      refine (sat_apB _ _ f _ _ _).mpr ?_
      have := h2 x ((is_pw (is_v _) (is_v _) _ _).mp hx)
      rwa [g.val_eq.mpr hy] at this
  simp only [recBX, sat_allS, sat_all, sat_imp, sat_iff, sat_lin, sat_fun, is_pw (is_v _) (is_v _) _ _, X0_val, X1_val, X2_val, X3_val, X4_val]
  constructor
  · intro H D L D' L' G l l' g B B' hB
    have := H ⟨D, l.dom⟩ ⟨L, l.graph⟩ ⟨D', l'.dom⟩ ⟨L', l'.graph⟩ ⟨G, g.mem⟩ l l' g B B' hB
    exact (sat_keepB _ _ _ _ _ g _ _ _).symm.trans (this.trans (key ..))
  · intro H D L D' L' G l l' g B B' hB
    exact (sat_keepB _ _ _ _ _ g _ _ _).trans ((H _ _ _ _ _ l l' g B B' hB).trans (key ..).symm)
end

/-! ### Derivable -/

/-- **RCA₀ proves: for every linear order Y each finite set of names over ω + Y has a least finite closed superset.** -/
theorem supM_prv : Prv RCA (tr supMX) := rca_prv_tr.{0} fun _ _ => tru_supM.mpr fun _ _ l _ hs => sup_ex l hs
/-- **RCA₀ proves: for every well-order Y each closed tuple has a least copy**, -/
theorem leaM_prv : Prv RCA (tr leaMX) := rca_prv_tr.{0} fun _ _ => tru_leaMX.mpr fun _ _ w => lea_mul w
/-- **one set compares all least copies**, -/
theorem cmpM_prv : Prv RCA (tr cmpMX) := rca_prv_tr.{0} fun _ _ => tru_cmpM.mpr fun _ _ w => cmp_mul w
/-- **one set decides which data occur**, -/
theorem occM_prv : Prv RCA (tr occMX) := rca_prv_tr.{0} fun _ _ => tru_occM.mpr fun _ _ w => occ_mul w
/-- **one set compares the least copies of all data.** -/
theorem cmpPM_prv : Prv RCA (tr cmpPMX) := rca_prv_tr.{0} fun _ _ => tru_cmpPM.mpr fun _ _ w => cmpP_mul w
/-- **RCA₀ proves: for every well-order Y and every name a one set decides which data occur below a.** -/
theorem belM_prv : Prv RCA (tr belMX) := rca_prv_tr.{0} fun _ _ => tru_belM.mpr fun _ _ w _ ha => occ_below w ha
/-- **RCA₀ proves: one set compares the least copies of all data for all well-orders Y.** -/
theorem cmpAll_prv : Prv RCA (tr cmpAllX) := rca_prv_tr.{0} fun _ _ => tru_cmpAll.mpr cmp_all
/-- **RCA₀ proves: one set and one function decide occurrence for all linear orders Y**, from the number of elements of Y. -/
theorem occAll_prv : Prv RCA (tr occAllX) := rca_prv_tr.{0} fun 𝔐 _ => tru_occAll.mpr (by
  obtain ⟨O, hO, ρ, hρ, h⟩ := occ_all (𝔐 := 𝔐)
  obtain ⟨R, r, e⟩ := fn_fun hρ
  exact ⟨O, hO, R, r, fun D L l P => by rw [e]; exact h D L l P⟩)
/-- **RCA₀ proves: IΣ⁰₂ iff over every well-order Y all nonempty sets of copies of closed tuples have minimal elements.** -/
theorem minM_prv : Prv RCA (isigSent ⟺ tr minMX) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_isig.trans (minM_iff.symm.trans (tru_minM.symm.trans (tru_tr _).symm)))
/-- For closed tuples with k members RCA₀ proves it, for each standard k. -/
theorem minMN_prv (k : ℕ) : Prv RCA (tr (minMNX k)) := rca_prv_tr.{0} fun _ _ => (tru_minMN k).mpr fun _ _ w _ hy e _ hC ne sub => minM_fix k w hy e hC ne sub
/-- **RCA₀ proves the recovery for ω·ξ.** -/
theorem recM_prv : Prv RCA (tr recMX) := rca_prv_tr.{0} fun _ _ => tru_recM.mpr fun _ _ _ _ _ l l' g => rec_mul l l' g
/-- **RCA₀ proves the recovery for ξ ↦ β + ξ.** -/
theorem recB_prv : Prv RCA (tr recBX) := rca_prv_tr.{0} fun _ _ => tru_recB.mpr fun _ _ _ _ _ l l' g _ _ hB => rec_add l l' hB g

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.recB_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.minM_prv
