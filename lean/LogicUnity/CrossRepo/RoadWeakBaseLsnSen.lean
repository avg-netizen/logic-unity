import LogicUnity.CrossRepo.RoadWeakBaseLsnLie
import LogicUnity.CrossRepo.RoadWeakBaseOmrSen

/-!
# WEAK BASE: the set of patterns for ξ ↦ β + ξ, `Lies` and `Few`, as sentences derivable in RCA₀

* **`repS_prv`**: there is a set O, the set of the patterns for ξ ↦ β + ξ, such that over every linear order, for every β, an increasing tuple of names is closed iff its datum is in O.
* **`liesM_prv`, `liesB_prv`**: each list of names lies in a closed tuple y, and every closed tuple with the datum of y, in any world, looks the same as y.
* **`fewM_prv`, `fewB_prv`**: for each n one number lists the data of all closed tuples with n members, over all linear orders, and for all β.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Lsn
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Hnd LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### The notions as formulas -/

section
variable {n k : ℕ}
/-- "c lists the members of y at the places u." -/
def fSub (y u c : XTm n) : Fml XTm n k := fSeq c ⋏ .fst c ≐ .fst u ⋏ .ball (.fst u) (xent (up u) v0 ≺ .fst (up y) ⋏ xent (up c) v0 ≐ xent (up y) (xent (up u) v0))
/-- "y and y′ look the same", for ω·ξ. -/
def fLookM (D L D' L' : Cl k) (y y' : XTm n) : Fml XTm n k := .fst y' ≐ .fst y ⋏ .all (.all (.all (.all (fSub (up (up3 y)) v3 v2 ⟹ fSub (up (up3 y')) v3 v1 ⟹
  ((fClosedM D L v2 ⋏ fDatM D L v0 v2) ⟺ (fClosedM D' L' v1 ⋏ fDatM D' L' v0 v1))))))
/-- "y and y′ look the same", for ξ ↦ B + ξ and ξ ↦ B′ + ξ. -/
def fLookB (D L : Cl k) (B : XTm n) (D' L' : Cl k) (B' y y' : XTm n) : Fml XTm n k := .fst y' ≐ .fst y ⋏ .all (.all (.all (.all (fSub (up (up3 y)) v3 v2 ⟹ fSub (up (up3 y')) v3 v1 ⟹
  ((fClosedB D L (up (up3 B)) v2 ⋏ fDat D L (up (up3 B)) v0 v2) ⟺ (fClosedB D' L' (up (up3 B')) v1 ⋏ fDat D' L' (up (up3 B')) v0 v1))))))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L D' L' : Cl k} {A S A' S' : Set 𝔐.N}
theorem sat_sub (y u c : XTm n) (v : Fin n → 𝔐.N) : Sat (fSub y u c : Fml XTm n k) v V ↔ Sub (ev y v) (ev u v) (ev c v) := by
  simp only [fSub, sat_and, sat_ball, sat_seq, sat_eq, sat_lt, ev_fst, ev_ent, ev_up, ev_v0]; rfl
/-- **The formula says `LookM`.** -/
theorem sat_lookM (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (y y' : XTm n) (v : Fin n → 𝔐.N) : Sat (fLookM D L D' L' y y') v V ↔ LookM A S A' S' (ev y v) (ev y' v) := by
  simp only [fLookM, sat_and, sat_all, sat_imp, sat_iff, sat_eq, sat_sub, sat_closedM hD h, sat_closedM hD' h', sat_datM hD h, sat_datM hD' h', ev_fst, ev_up, ev_v0, v1_eq, v2_eq, v3_eq]; rfl
/-- **The formula says `LookB`.** -/
theorem sat_lookB (hD : Is V D A) (h : Is V L S) (hD' : Is V D' A') (h' : Is V L' S') (B B' y y' : XTm n) (v : Fin n → 𝔐.N) : Sat (fLookB D L B D' L' B' y y') v V ↔ LookB A S (ev B v) A' S' (ev B' v) (ev y v) (ev y' v) := by
  simp only [fLookB, sat_and, sat_all, sat_imp, sat_iff, sat_eq, sat_sub, sat_closedB hD h, sat_closedB hD' h', sat_dat hD h, sat_dat hD' h', ev_fst, ev_up, ev_v0, v1_eq, v2_eq, v3_eq]; rfl
end

/-! ### The sentences -/

/-- "There is a set X0, the set of the patterns for ξ ↦ β + ξ, such that for all linear orders and all β an increasing tuple of names is closed iff its datum is in this set." -/
def repSX : Fml XTm 0 0 := .exS (.all (v0 ε X0 ⟺ fPatB v0) ⋏ .allS (.allS (fLin X1 X0 ⟹ .all (.all (fPw (vCl X1) (vCl X0) v1 ⟹ fNmT (vCl X1) (vCl X0) v0 ⟹
  (fClosedB (vCl X1) (vCl X0) v1 v0 ⟺ .ex (v0 ε X2 ⋏ fDat (vCl X1) (vCl X0) v2 v0 v1)))))))
/-- "For each linear order and each list v0 of names over ω + Y there are a datum, a closed tuple with this datum, and places of the names in it, such that every closed tuple with this datum looks the same." -/
def liesMX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.ball (.fst v0) (fPw (fFD (vCl X1)) (fFL (vCl X0)) (xent v1 v0)) ⟹
  .ex (.ex (.ex ((fClosedM (vCl X1) (vCl X0) v1 ⋏ fDatM (vCl X1) (vCl X0) v2 v1 ⋏ fPlc v1 v3 v0) ⋏
    .allS (.allS (fLin X1 X0 ⟹ .all (fClosedM (vCl X1) (vCl X0) v0 ⟹ fDatM (vCl X1) (vCl X0) v3 v0 ⟹ fLookM (vCl X3) (vCl X2) (vCl X1) (vCl X0) v2 v0)))))))))
/-- The same for ξ ↦ β + ξ, with β = v1 in the first world and β′ in the second. -/
def liesBX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (fPw (vCl X1) (vCl X0) v1 ⟹ .ball (.fst v0) (fPw (vCl X1) (vCl X0) (xent v1 v0)) ⟹
  .ex (.ex (.ex ((fClosedB (vCl X1) (vCl X0) v4 v1 ⋏ fDat (vCl X1) (vCl X0) v4 v2 v1 ⋏ fPlc v1 v3 v0) ⋏
    .allS (.allS (fLin X1 X0 ⟹ .all (.all (fPw (vCl X1) (vCl X0) v1 ⟹ fClosedB (vCl X1) (vCl X0) v1 v0 ⟹ fDat (vCl X1) (vCl X0) v1 v4 v0 ⟹
      fLookB (vCl X3) (vCl X2) (up (up v4)) (vCl X1) (vCl X0) v1 v3 v0)))))))))))
/-- "For each n there is a list v0 of the data of all closed tuples with n members, over all linear orders." -/
def fewMX : Fml XTm 0 0 := .all (.ex (fSeq v0 ⋏ .all (.bex (.fst v1) (xent v2 v0 ≐ v1) ⟺ .exS (.exS (fLin X1 X0 ⋏ .ex (fClosedM (vCl X1) (vCl X0) v0 ⋏ fDatM (vCl X1) (vCl X0) v1 v0 ⋏ .fst v0 ≐ v3))))))
/-- The same for ξ ↦ β + ξ, over all linear orders and for all β. -/
def fewBX : Fml XTm 0 0 := .all (.ex (fSeq v0 ⋏ .all (.bex (.fst v1) (xent v2 v0 ≐ v1) ⟺ .exS (.exS (fLin X1 X0 ⋏ .ex (.ex (fPw (vCl X1) (vCl X0) v1 ⋏ fClosedB (vCl X1) (vCl X0) v1 v0 ⋏ fDat (vCl X1) (vCl X0) v1 v2 v0 ⋏ .fst v0 ≐ v4)))))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_repS : Sat repSX (nil (α := 𝔐.N)) nil ↔ ∃ O : Set 𝔐.N, O ∈ 𝔐.sets ∧ (∀ P, P ∈ O ↔ PatB P) ∧
    ∀ D L : Set 𝔐.N, Lin D L → ∀ B y, B ∈ Pw D L → Tup (Pw D L) (LexL L) (len y) y → (ClosedB D L B y ↔ ∃ P, P ∈ O ∧ DatB D L B P y) := by
  simp only [repSX, sat_exS, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_lin, sat_mem, sat_patB, is_pw (is_v _) (is_v _) _ _, sat_nmT (is_v _) (is_v _), sat_closedB (is_v _) (is_v _), sat_dat (is_v _) (is_v _), ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val]
  constructor
  · rintro ⟨O, h1, h⟩; exact ⟨O.1, O.2, h1, fun D L l => h ⟨D, l.dom⟩ ⟨L, l.graph⟩ l⟩
  · rintro ⟨O, hO, h1, h⟩; exact ⟨⟨O, hO⟩, h1, fun D L l => h _ _ l⟩
theorem tru_liesM : Sat liesMX (nil (α := 𝔐.N)) nil ↔ ∀ D L : 𝔐.sets, Lin D.1 L.1 → ∀ s, (∀ i, i < len s → ent s i ∈ Pw (FD D.1) (FL L.1)) → ∃ P y σ, (ClosedM D.1 L.1 y ∧ DatM D.1 L.1 P y ∧ Plc y s σ) ∧
    ∀ D' L' : 𝔐.sets, Lin D'.1 L'.1 → ∀ y', ClosedM D'.1 L'.1 y' → DatM D'.1 L'.1 P y' → LookM D.1 L.1 D'.1 L'.1 y y' := by
  simp only [liesMX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_ball, sat_lin, is_pw (is_fd (is_v _)) (is_fl (is_v _)) _ _, sat_closedM (is_v _) (is_v _), sat_datM (is_v _) (is_v _), sat_plc, sat_lookM (is_v _) (is_v _) (is_v _) (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val, X3_val]
  exact Iff.rfl
theorem tru_liesB : Sat liesBX (nil (α := 𝔐.N)) nil ↔ ∀ D L : 𝔐.sets, Lin D.1 L.1 → ∀ B s, B ∈ Pw D.1 L.1 → (∀ i, i < len s → ent s i ∈ Pw D.1 L.1) → ∃ P y σ, (ClosedB D.1 L.1 B y ∧ DatB D.1 L.1 B P y ∧ Plc y s σ) ∧
    ∀ D' L' : 𝔐.sets, Lin D'.1 L'.1 → ∀ B' y', B' ∈ Pw D'.1 L'.1 → ClosedB D'.1 L'.1 B' y' → DatB D'.1 L'.1 B' P y' → LookB D.1 L.1 B D'.1 L'.1 B' y y' := by
  simp only [liesBX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_ball, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_dat (is_v _) (is_v _), sat_plc, sat_lookB (is_v _) (is_v _) (is_v _) (is_v _), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val, X3_val]
  exact Iff.rfl
theorem tru_fewM : Sat fewMX (nil (α := 𝔐.N)) nil ↔ ∀ n : 𝔐.N, ∃ T, IsSeq T ∧ ∀ P, (∃ a, a < len T ∧ ent T a = P) ↔ ∃ D L : Set 𝔐.N, Lin D L ∧ ∃ y, ClosedM D L y ∧ DatM D L P y ∧ len y = n := by
  simp only [fewMX, sat_exS, sat_all, sat_ex, sat_and, sat_iff, sat_bex, sat_seq, sat_eq, sat_lin, sat_closedM (is_v _) (is_v _), sat_datM (is_v _) (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val]
  exact forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => iff_congr Iff.rfl ⟨fun ⟨D, L, h⟩ => ⟨D.1, L.1, h⟩, fun ⟨D, L, h⟩ => ⟨⟨D, h.1.dom⟩, ⟨L, h.1.graph⟩, h⟩⟩
theorem tru_fewB : Sat fewBX (nil (α := 𝔐.N)) nil ↔ ∀ n : 𝔐.N, ∃ T, IsSeq T ∧ ∀ P, (∃ a, a < len T ∧ ent T a = P) ↔ ∃ D L : Set 𝔐.N, Lin D L ∧ ∃ B y, B ∈ Pw D L ∧ ClosedB D L B y ∧ DatB D L B P y ∧ len y = n := by
  simp only [fewBX, sat_exS, sat_all, sat_ex, sat_and, sat_iff, sat_bex, sat_seq, sat_eq, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_dat (is_v _) (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, v4_eq, X0_val, X1_val]
  exact forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => iff_congr Iff.rfl ⟨fun ⟨D, L, h⟩ => ⟨D.1, L.1, h⟩, fun ⟨D, L, h⟩ => ⟨⟨D, h.1.dom⟩, ⟨L, h.1.graph⟩, h⟩⟩
end

/-! ### Derivable -/

/-- **RCA₀ proves the representation theorem for ξ ↦ β + ξ, with one set of patterns for all linear orders and all β.** -/
theorem repS_prv : Prv RCA (tr repSX) := rca_prv_tr.{0} fun _ _ => tru_repS.mpr rep_all
/-- **RCA₀ proves `Lies` for ω·ξ**, -/
theorem liesM_prv : Prv RCA (tr liesMX) := rca_prv_tr.{0} fun _ _ => tru_liesM.mpr fun _ _ l _ hs => by
  obtain ⟨P, y, σ, a, b⟩ := lies_mul l hs; exact ⟨P, y, σ, a, fun D' L' => b D'.1 L'.1⟩
/-- **and for ξ ↦ β + ξ.** -/
theorem liesB_prv : Prv RCA (tr liesBX) := rca_prv_tr.{0} fun _ _ => tru_liesB.mpr fun _ _ l _ _ hB hs => by
  obtain ⟨P, y, σ, a, b⟩ := lies_add l hB hs; exact ⟨P, y, σ, a, fun D' L' => b D'.1 L'.1⟩
/-- **RCA₀ proves `Few` for ω·ξ**, -/
theorem fewM_prv : Prv RCA (tr fewMX) := rca_prv_tr.{0} fun _ _ => tru_fewM.mpr few_mul
/-- **and for ξ ↦ β + ξ.** -/
theorem fewB_prv : Prv RCA (tr fewBX) := rca_prv_tr.{0} fun _ _ => tru_fewB.mpr few_add

end LogicUnity.CrossRepo.WeakBase.Lsn
