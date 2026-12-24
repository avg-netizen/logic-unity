import LogicUnity.CrossRepo.RoadWeakBaseResLow
import LogicUnity.CrossRepo.RoadWeakBaseOccSen

/-!
# WEAK BASE: the restriction theorem without named maps, as sentences derivable in RCA₀

* `fPts`, `fTyp`, `fMinP`, `fLea`, …: the notions of `RoadWeakBaseRes{Typ,Up}` as formulas, each with a theorem `sat_…`.
* `resSent m`, for each number m: "for every set Θ there is a finite list T of elements of Θ such that over every well-order the minimal tuples of m points with type in Θ are the least tuples of the types in T, and each tuple of m points with type in Θ is above one of these". The numeral of m stands in the sentence.
* `owoSent`: "the names over the numbers, in their order, are a well-order": WO(ω^ω).
* **`res_prv`**: for each m ≠ 0, RCA₀ proves `owoSent ↔ resSent m`. So RCA₀ proves that the sentences `resSent m`, m ≠ 0, are equivalent to each other (`res_prv_two`).

The derivations exist by the completeness theorem; they are not written down. There is one for each m; nothing is said about one derivation for all m.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res

set_option autoImplicit false

section
variable {n k : ℕ}
/-- The numeral of m. -/
def numT : ℕ → XTm n
  | 0 => 0
  | m + 1 => numT m + 1
def fPts (D L : Cl k) (m s : XTm n) : Fml XTm n k := fSeq s ⋏ .fst s ≐ m ⋏ .ball m (fPw D L (xent (up s) v0))
def fHas (y s : XTm n) : Fml XTm n k := .ball (.fst s) (.bex (.fst (up y)) (xent (up2 y) v0 ≐ xent (up2 s) v1))
def fHull (D L : Cl k) (s y : XTm n) : Fml XTm n k :=
  (fClosedB D L 0 y ⋏ fHas y s) ⋏ .all (fClosedB D L 0 v0 ⟹ fHas v0 (up s) ⟹ .ball (.fst (up y)) (.bex (.fst v1) (xent v2 v0 ≐ xent (up3 y) v1)))
def fPlc (y s σ : XTm n) : Fml XTm n k := fSeq σ ⋏ .fst σ ≐ .fst s ⋏ .ball (.fst s) (xent (up σ) v0 ≺ .fst (up y) ⋏ xent (up y) (xent (up σ) v0) ≐ xent (up s) v0)
/-- t is the type of s. -/
def fTyp (D L : Cl k) (s t : XTm n) : Fml XTm n k := .ex (fHull D L (up s) v0 ⋏ (up t ≐ xpair (.fst (up t)) (.snd (up t)) ⋏ fDat D L 0 (.fst (up t)) v0 ⋏ fPlc v0 (up s) (.snd (up t))))
def fAbv (L : Cl k) (m ρ s : XTm n) : Fml XTm n k := .ball m ∼(fLexS L (xent (up s) v0) (xent (up ρ) v0))
def fTypIn (D L Θ : Cl k) (s : XTm n) : Fml XTm n k := .ex (Θ v0 ⋏ fTyp D L (up s) v0)
/-- ρ is a minimal tuple with type in Θ. -/
def fMinP (D L : Cl k) (m : XTm n) (Θ : Cl k) (ρ : XTm n) : Fml XTm n k :=
  (fPts D L m ρ ⋏ fTypIn D L Θ ρ) ⋏ .all (fPts D L (up m) v0 ⟹ fTypIn D L Θ v0 ⟹ fAbv L (up m) v0 (up ρ) ⟹ v0 ≐ up ρ)
/-- ρ is the least tuple of the type t. -/
def fLea (D L : Cl k) (m t ρ : XTm n) : Fml XTm n k := (fPts D L m ρ ⋏ fTyp D L ρ t) ⋏ .all (fPts D L (up m) v0 ⟹ fTyp D L v0 (up t) ⟹ fAbv L (up m) (up ρ) v0)
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L Θ : Cl k} {A S Q : Set 𝔐.N}
theorem ev_num : ∀ (m : ℕ) (v : Fin n → 𝔐.N), ev (numT m) v = (m : 𝔐.N)
  | 0, v => by simp only [numT, ev_zero, Nat.cast_zero]
  | m + 1, v => by simp only [numT, ev_add, ev_one, ev_num m v, Nat.cast_succ]
theorem sat_pts (hD : Is V D A) (h : Is V L S) (m s : XTm n) (v : Fin n → 𝔐.N) : Sat (fPts D L m s) v V ↔ Pts A S (ev m v) (ev s v) := by
  simp only [fPts, sat_and, sat_seq, sat_eq, sat_ball, is_pw hD h _ _, ev_fst, ev_ent, ev_up, ev_v0]; rfl
theorem sat_has (y s : XTm n) (v : Fin n → 𝔐.N) : Sat (fHas y s : Fml XTm n k) v V ↔ Has (ev y v) (ev s v) := by
  simp only [fHas, sat_eq, sat_ball, sat_bex, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_hull (hD : Is V D A) (h : Is V L S) (s y : XTm n) (v : Fin n → 𝔐.N) : Sat (fHull D L s y) v V ↔ Hull A S (ev s v) (ev y v) := by
  simp only [fHull, sat_and, sat_all, sat_imp, sat_eq, sat_ball, sat_bex, sat_has, sat_closedB hD h, ev_zero, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_plc (y s σ : XTm n) (v : Fin n → 𝔐.N) : Sat (fPlc y s σ : Fml XTm n k) v V ↔ Plc (ev y v) (ev s v) (ev σ v) := by
  simp only [fPlc, sat_and, sat_seq, sat_eq, sat_lt, sat_ball, ev_fst, ev_ent, ev_up, ev_v0]; rfl
/-- **The formula says `Typ`.** -/
theorem sat_typ (hD : Is V D A) (h : Is V L S) (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fTyp D L s t) v V ↔ Typ A S (ev s v) (ev t v) := by
  simp only [fTyp, sat_ex, sat_and, sat_eq, sat_hull hD h, sat_dat hD h, sat_plc, ev_zero, ev_pair, ev_fst, ev_snd, ev_up, ev_v0]; rfl
theorem sat_abv (h : Is V L S) (m ρ s : XTm n) (v : Fin n → 𝔐.N) : Sat (fAbv L m ρ s) v V ↔ Abv S (ev m v) (ev ρ v) (ev s v) := by
  simp only [fAbv, sat_ball, sat_not, sat_lexS h, ev_ent, ev_up, ev_v0]; rfl
theorem sat_typIn (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (s : XTm n) (v : Fin n → 𝔐.N) : Sat (fTypIn D L Θ s) v V ↔ TypIn A S Q (ev s v) := by
  simp only [fTypIn, sat_ex, sat_and, sat_typ hD h, hΘ _ _, ev_up, ev_v0]; rfl
/-- **The formula says `MinP`.** -/
theorem sat_minP (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (m ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fMinP D L m Θ ρ) v V ↔ MinP A S (ev m v) Q (ev ρ v) := by
  simp only [fMinP, sat_and, sat_all, sat_imp, sat_eq, sat_pts hD h, sat_typIn hD h hΘ, sat_abv h, ev_up, ev_v0]; rfl
/-- **The formula says `Lea`.** -/
theorem sat_lea (hD : Is V D A) (h : Is V L S) (m t ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fLea D L m t ρ) v V ↔ Lea A S (ev m v) (ev t v) (ev ρ v) := by
  simp only [fLea, sat_and, sat_all, sat_imp, sat_pts hD h, sat_typ hD h, sat_abv h, ev_up, ev_v0]; rfl
end

/-- **The restriction theorem for m points, without named maps.** -/
def resX (m : ℕ) : Fml XTm 0 0 := .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinP (vCl X1) (vCl X0) (numT m) (vCl X2) v0 ⟺ .bex (.fst v1) (fLea (vCl X1) (vCl X0) (numT m) (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X1) (vCl X0) (numT m) v0 ⟹ fTypIn (vCl X1) (vCl X0) (vCl X2) v0 ⟹ .bex (.fst v1) (.ex (fLea (vCl X1) (vCl X0) (numT m) (xent v3 v1) v0 ⋏ fAbv (vCl X0) (numT m) v0 v2)))))))
/-- "For all D, L that consist of the names over the numbers and of the pairs in their order: L is a well-order on D." -/
def owoX : Fml XTm 0 0 := .allS (.allS (.all (v0 ε X1 ⟺ fPw fUniv fNLt v0) ⟹ .all (v0 ε X0 ⟺ fLexL fNLt v0) ⟹ fWO X1 X0))
def resSent (m : ℕ) : Sentence := tr (resX m)
def owoSent : Sentence := tr owoX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_res (m : ℕ) : Tru 𝔐 (resSent m) ↔ ResB 𝔐 (m : 𝔐.N) := by
  refine (tru_tr _).trans ?_
  simp only [resX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minP (is_v _) (is_v _) (is_v _), sat_lea (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typIn (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_num, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem tru_owo : Tru 𝔐 owoSent ↔ WO (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐)) := by
  refine (tru_tr _).trans ?_
  simp only [owoX, sat_allS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, is_pw is_univ is_nlt _ _, is_lexL is_nlt _ _, ev_v0, X0_val, X1_val]
  constructor
  · intro H
    have l := pw_lin (nlt_lin (𝔐 := 𝔐))
    exact H ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w D L h1 h2
    rw [Set.ext h1, Set.ext h2]; exact w
end

/-- **RCA₀ proves, for each m ≠ 0: WO(ω^ω) iff the restriction theorem for m points without named maps.** -/
theorem res_prv {m : ℕ} (hm : m ≠ 0) : Prv RCA (owoSent ⟺ resSent m) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_owo.trans ((res_iff hm).symm.trans (tru_res m).symm))
theorem res_prv_two {m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) : Prv RCA (resSent m ⟺ resSent m') := rca_prv.{0} fun _ _ => sat_iff.mpr ((tru_res m).trans ((res_iff hm).trans ((res_iff hm').symm.trans (tru_res m').symm)))

end LogicUnity.CrossRepo.WeakBase.Syn
