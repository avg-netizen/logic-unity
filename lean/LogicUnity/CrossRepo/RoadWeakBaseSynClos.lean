import LogicUnity.CrossRepo.RoadWeakBaseSynWo

/-!
# WEAK BASE: closed sets, data and copies as formulas

The definitions behind "D is a pattern of a closed set given by the list" (`AxD`), "c is a copy of D over (D', L)" (`CopD`) and "c is the least copy" (`LeaD`), written as formulas of the readable layer.
For each there is a theorem `sat_…`: in every model of RCA₀ the formula says the same as the notion. The formulas for the list of conditions follow `Axm` line by line, in the same order.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### Blocks of bounded quantifiers -/

section
variable {n k : ℕ}
abbrev up2 (t : XTm n) : XTm (n+2) := up (up t)
abbrev up3 (t : XTm n) : XTm (n+3) := up (up2 t)
abbrev up4 (t : XTm n) : XTm (n+4) := up (up3 t)
abbrev up5 (t : XTm n) : XTm (n+5) := up (up4 t)
abbrev up6 (t : XTm n) : XTm (n+6) := up (up5 t)
/-- `∀ x₁ < t … ∀ x_j < t`. The first variable has the greatest number. -/
abbrev bl1 (t : XTm n) (φ : Fml XTm (n+1) k) : Fml XTm n k := .ball t φ
abbrev bl2 (t : XTm n) (φ : Fml XTm (n+2) k) : Fml XTm n k := .ball t (.ball (up t) φ)
abbrev bl3 (t : XTm n) (φ : Fml XTm (n+3) k) : Fml XTm n k := bl2 t (.ball (up2 t) φ)
abbrev bl4 (t : XTm n) (φ : Fml XTm (n+4) k) : Fml XTm n k := bl3 t (.ball (up3 t) φ)
abbrev bl5 (t : XTm n) (φ : Fml XTm (n+5) k) : Fml XTm n k := bl4 t (.ball (up4 t) φ)
abbrev bl6 (t : XTm n) (φ : Fml XTm (n+6) k) : Fml XTm n k := bl5 t (.ball (up5 t) φ)

/-! ### Relations between names -/

/-- e is an increasing sequence of length m in (D, L). -/
def fTup (D L : Cl k) (m e : XTm n) : Fml XTm n k :=
  fSeq e ⋏ .fst e ≐ m ⋏ bl1 m (D (xent (up e) v0)) ⋏ .ball m (.ball v0 (fLess L (xent (up2 e) v0) (xent (up2 e) v1)))
def fCut (L : Cl k) (a t c : XTm n) : Fml XTm n k :=
  fLe c (.fst a) ⋏ .ball c ∼(fLess L (xent (up a) v0) (up t)) ⋏ .ball (.fst a) (fLe (up c) v0 ⟹ fLess L (xent (up a) v0) (up t))
def fAddR (L : Cl k) (a b c : XTm n) : Fml XTm n k :=
  (.fst b ≐ 0 ⋏ c ≐ a) ⋎ (∼(.fst b ≐ 0) ⋏ .bex (.fst a + 1) (fCut L (up a) (xent (up b) 0) v0 ⋏ .fst (up c) ≐ v0 + .fst (up b) ⋏ .ball v0 (xent (up2 c) v0 ≐ xent (up2 a) v0) ⋏
    .ball (.fst (up b)) (xent (up2 c) (v1 + v0) ≐ xent (up2 b) v0)))
def fPutR (L : Cl k) (a j c : XTm n) : Fml XTm n k :=
  .bex (.fst a + 1) (fCut L (up a) (up j) v0 ⋏ .fst (up c) ≐ v0 + 1 ⋏ .ball v0 (xent (up2 c) v0 ≐ xent (up2 a) v0) ⋏ xent (up c) v0 ≐ up j)
def fOne (x : XTm n) : Fml XTm n k := .fst x ≐ 1 ⋏ .fst (xent x 0) ≐ 0 ⋏ .fst (.snd (xent x 0)) ≐ 0
def fClP (x : XTm n) : Fml XTm n k := .fst x ≐ 0 ⋎ (.fst x ≐ 1 ⋏ .fst (.snd (xent x 0)) ≐ 0)
def fMrk (j x : XTm n) : Fml XTm n k := .fst x ≐ 1 ⋏ .fst (xent x 0) ≐ 0 ⋏ .fst (.snd (xent x 0)) ≐ 1 ⋏ xent (.snd (xent x 0)) 0 ≐ j
def fIsM (x : XTm n) : Fml XTm n k := .bex (x + 1) (fMrk v0 (up x))
def fMulR (j a c : XTm n) : Fml XTm n k :=
  (.fst a ≐ 0 ⋏ .fst c ≐ 0) ⋎ (∼(.fst a ≐ 0) ⋏ .fst c ≐ 1 ⋏ .fst (xent c 0) ≐ .fst (xent a 0) ⋏ fPutR fNLt (.snd (xent a 0)) j (.snd (xent c 0)))
def fTimesR (a x c : XTm n) : Fml XTm n k := .bex (x + 1) (fMrk v0 (up x) ⋏ fMulR v0 (up a) (up c))
def fNxt (a b : XTm n) : Fml XTm n k := (fOne a ⋏ fMrk 0 b) ⋎ .bex (a + 1) (fMrk v0 (up a) ⋏ fMrk (v0 + 1) (up b))
end

/-! ### Structures on places -/

/-- Formulas for the seven relations; the first term is the object that gives the relations. -/
structure RB (k : ℕ) where
  S : {n : ℕ} → XTm n → XTm n → XTm n → XTm n → Fml XTm n k
  C : {n : ℕ} → XTm n → XTm n → Fml XTm n k
  O : {n : ℕ} → XTm n → XTm n → Fml XTm n k
  I : {n : ℕ} → XTm n → XTm n → Fml XTm n k
  T : {n : ℕ} → XTm n → XTm n → XTm n → XTm n → Fml XTm n k
  M : {n : ℕ} → XTm n → XTm n → Fml XTm n k
  X : {n : ℕ} → XTm n → XTm n → XTm n → Fml XTm n k

namespace RB
variable {n k : ℕ}
def N (B : RB k) (D a b c : XTm n) : Fml XTm n k := B.S D a b c ⋏ B.I D b ⋏ .ball a ∼(B.S (up D) v0 (up b) (up c))
def P (B : RB k) (D x m y : XTm n) : Fml XTm n k := B.I D y ⋏ B.T D x m y ⋏ .ball x ∼(B.T (up D) v0 (up m) (up y))
end RB

section
variable {n k : ℕ}
def xtri (a b c : XTm n) : XTm n := xpair a (xpair b c)
/-- The seven tables of a datum. -/
def x1 (D : XTm n) : XTm n := .fst (.snd D)
def x2 (D : XTm n) : XTm n := .fst (.snd (.snd D))
def x3 (D : XTm n) : XTm n := .fst (.snd (.snd (.snd D)))
def x4 (D : XTm n) : XTm n := .fst (.snd (.snd (.snd (.snd D))))
def x5 (D : XTm n) : XTm n := .fst (.snd (.snd (.snd (.snd (.snd D)))))
def x6 (D : XTm n) : XTm n := .fst (.snd (.snd (.snd (.snd (.snd (.snd D))))))
def x7 (D : XTm n) : XTm n := .snd (.snd (.snd (.snd (.snd (.snd (.snd D))))))
end
/-- The relations of a datum. -/
def bDat {k : ℕ} : RB k where
  S D a b c := xent (x1 D) (xtri a b c) ≐ 1
  T D a b c := xent (x2 D) (xtri a b c) ≐ 1
  C D a := xent (x3 D) (xtri a 0 0) ≐ 1
  O D a := xent (x4 D) (xtri a 0 0) ≐ 1
  I D a := xent (x5 D) (xtri a 0 0) ≐ 1
  M D a := xent (x6 D) (xtri a 0 0) ≐ 1
  X D a b := xent (x7 D) (xtri a b 0) ≐ 1
/-- The relations between the entries of a tuple of names. -/
def bRel {k : ℕ} (L : Cl k) : RB k where
  S x a b c := fAddR (fTL L) (xent x a) (xent x b) (xent x c)
  C x p := fClP (xent x p)
  O x p := fOne (xent x p)
  I x p := .fst (xent x p) ≐ 1
  T x a m c := fTimesR (xent x a) (xent x m) (xent x c)
  M x p := fIsM (xent x p)
  X x a b := fNxt (xent x a) (xent x b)

section
variable {n k : ℕ}

/-- **The conditions**, in the order of `Axm`. D gives the relations, m is the number of places. -/
def fAxm (B : RB k) (D m : XTm n) : Fml XTm n k :=
  1 ≺ m ⋏
  bl1 m (B.O (up D) v0 ⟺ v0 ≐ 1) ⋏
  B.I D 1 ⋏ ∼(B.I D 0) ⋏ B.C D 0 ⋏ B.C D 1 ⋏
  -- cut, cut1, cutL, cI, fac, fac1, facL
  bl1 m (∼(v0 ≐ 0) ⟹ .bex (up m) (.bex (up2 m) (B.N (up3 D) v1 v0 v2))) ⋏
  bl5 m (B.N (up5 D) v3 v2 v4 ⟹ B.N (up5 D) v1 v0 v4 ⟹ v3 ≐ v1 ⋏ v2 ≐ v0) ⋏
  bl3 m (B.N (up3 D) v1 v0 v2 ⟹ v1 ≺ v2 ⋏ fLe v0 v2) ⋏
  bl1 m (B.C (up D) v0 ⟹ v0 ≐ 0 ⋎ B.I (up D) v0) ⋏
  bl1 m (B.I (up D) v0 ⟹ (∼(B.C (up D) v0) ⟺ .bex (up m) (.bex (up2 m) (B.P (up3 D) v1 v0 v2)))) ⋏
  bl5 m (B.P (up5 D) v3 v2 v4 ⟹ B.P (up5 D) v1 v0 v4 ⟹ v3 ≐ v1 ⋏ v2 ≐ v0) ⋏
  bl3 m (B.P (up3 D) v1 v0 v2 ⟹ v1 ≺ v2 ⋏ fLe v0 v2) ⋏
  -- sumL, sumE, mulL, mulE, mulC
  bl6 m (B.N (up6 D) v3 v2 v5 ⟹ B.N (up6 D) v1 v0 v4 ⟹ v3 ≺ v1 ⟹ (v5 ≺ v4 ⟺ fLe v5 v1)) ⋏
  bl5 m (B.N (up5 D) v2 v1 v4 ⟹ B.N (up5 D) v2 v0 v3 ⟹ (v4 ≺ v3 ⟺ v1 ≺ v0)) ⋏
  bl6 m (B.P (up6 D) v3 v2 v5 ⟹ B.P (up6 D) v1 v0 v4 ⟹ v3 ≺ v1 ⟹ (v5 ≺ v4 ⟺ fLe v5 v1)) ⋏
  bl5 m (B.P (up5 D) v2 v1 v4 ⟹ B.P (up5 D) v2 v0 v3 ⟹ (v4 ≺ v3 ⟺ v1 ≺ v0)) ⋏
  bl4 m (B.P (up4 D) v1 v0 v3 ⟹ B.C (up4 D) v2 ⟹ ∼(v2 ≐ 0) ⟹ (v3 ≺ v2 ⟺ v1 ≺ v2)) ⋏
  -- s0, s1, s2, s3, s4
  bl2 m (B.S (up2 D) v1 0 v0 ⟺ v0 ≐ v1) ⋏
  bl2 m (B.I (up2 D) v1 ⟹ (B.S (up2 D) 0 v1 v0 ⟺ v0 ≐ v1)) ⋏
  bl5 m (B.I (up5 D) v3 ⟹ B.N (up5 D) v1 v0 v4 ⟹ v0 ≺ v3 ⟹ (B.S (up5 D) v4 v3 v2 ⟺ B.S (up5 D) v1 v3 v2)) ⋏
  bl5 m (B.I (up5 D) v3 ⟹ B.N (up5 D) v1 v0 v4 ⟹ fLe v3 v0 ⟹ (B.S (up5 D) v4 v3 v2 ⟺ B.N (up5 D) v4 v3 v2)) ⋏
  bl5 m (B.N (up5 D) v1 v0 v3 ⟹ ∼(v1 ≐ 0) ⟹ (B.S (up5 D) v4 v3 v2 ⟺ .bex (up5 m) (B.N (up6 D) v0 v1 v3 ⋏ B.S (up6 D) v5 v2 v0))) ⋏
  -- tM, t0, t1, t2, t3, t4
  bl3 m (B.T (up3 D) v2 v1 v0 ⟹ B.M (up3 D) v1) ⋏
  bl2 m (B.M (up2 D) v1 ⟹ (B.T (up2 D) 0 v1 v0 ⟺ v0 ≐ 0)) ⋏
  bl5 m (B.M (up5 D) v3 ⟹ B.N (up5 D) v1 v0 v4 ⟹ ∼(v1 ≐ 0) ⟹ (B.T (up5 D) v4 v3 v2 ⟺ B.T (up5 D) v1 v3 v2)) ⋏
  bl3 m (B.M (up3 D) v1 ⟹ B.I (up3 D) v2 ⟹ B.C (up3 D) v2 ⟹ (B.T (up3 D) v2 v1 v0 ⟺ B.P (up3 D) v2 v1 v0)) ⋏
  bl5 m (B.M (up5 D) v3 ⟹ B.P (up5 D) v1 v0 v4 ⟹ v0 ≺ v3 ⟹ (B.T (up5 D) v4 v3 v2 ⟺ B.T (up5 D) v1 v3 v2)) ⋏
  bl5 m (B.M (up5 D) v3 ⟹ B.P (up5 D) v1 v0 v4 ⟹ fLe v3 v0 ⟹ (B.T (up5 D) v4 v3 v2 ⟺ B.P (up5 D) v4 v3 v2)) ⋏
  -- mark, nx
  bl1 m (B.M (up D) v0 ⟹ B.P (up D) 1 v0 v0) ⋏
  bl2 m (B.X (up2 D) v1 v0 ⟹ (v1 ≐ 1 ⋎ B.M (up2 D) v1) ⋏ B.M (up2 D) v0 ⋏ v1 ≺ v0 ⋏ .ball (up2 m) (B.M (up3 D) v0 ⟹ v2 ≺ v0 ⟹ ∼(v0 ≺ v1)))

/-- The relations of D and of E agree on the places below m. -/
def fAgree (B B' : RB k) (m D E : XTm n) : Fml XTm n k :=
  bl3 m (B.S (up3 D) v2 v1 v0 ⟺ B'.S (up3 E) v2 v1 v0) ⋏
  bl1 m (B.C (up D) v0 ⟺ B'.C (up E) v0) ⋏
  bl1 m (B.O (up D) v0 ⟺ B'.O (up E) v0) ⋏
  bl1 m (B.I (up D) v0 ⟺ B'.I (up E) v0) ⋏
  bl3 m (B.T (up3 D) v2 v1 v0 ⟺ B'.T (up3 E) v2 v1 v0) ⋏
  bl1 m (B.M (up D) v0 ⟺ B'.M (up E) v0) ⋏
  bl2 m (B.X (up2 D) v1 v0 ⟺ B'.X (up2 E) v1 v0)

/-- s is a 0/1-sequence for triples below m. -/
def fChr (m s : XTm n) : Fml XTm n k :=
  fSeq s ⋏ .fst s ≐ xtri m m m + 1 ⋏ .ball (.fst s) (xent (up s) v0 ≐ 0 ⋎ (xent (up s) v0 ≐ 1 ⋏ .bex (up m) (.bex (up2 m) (.bex (up3 m) (v3 ≐ xtri v2 v1 v0)))))
def fUz (m s : XTm n) : Fml XTm n k := bl3 m (xent (up3 s) (xtri v2 v1 v0) ≐ 1 ⟹ v0 ≐ 0)
def fUy (m s : XTm n) : Fml XTm n k := bl3 m (xent (up3 s) (xtri v2 v1 v0) ≐ 1 ⟹ v1 ≐ 0)
/-- D is a datum in the standard form. -/
def fFm (D : XTm n) : Fml XTm n k :=
  0 ≺ .fst D ⋏ D ≐ xpair (.fst D) (xpair (x1 D) (xpair (x2 D) (xpair (x3 D) (xpair (x4 D) (xpair (x5 D) (xpair (x6 D) (x7 D))))))) ⋏
  (fChr (.fst D) (x1 D) ⋏ fChr (.fst D) (x2 D) ⋏ fChr (.fst D) (x3 D) ⋏ fChr (.fst D) (x4 D) ⋏ fChr (.fst D) (x5 D) ⋏ fChr (.fst D) (x6 D) ⋏ fChr (.fst D) (x7 D)) ⋏
  (fUz (.fst D) (x3 D) ⋏ fUz (.fst D) (x4 D) ⋏ fUz (.fst D) (x5 D) ⋏ fUz (.fst D) (x6 D) ⋏ fUz (.fst D) (x7 D)) ⋏
  (fUy (.fst D) (x3 D) ⋏ fUy (.fst D) (x4 D) ⋏ fUy (.fst D) (x5 D) ⋏ fUy (.fst D) (x6 D))
/-- **D is a datum that satisfies the list.** -/
def fAxD (D : XTm n) : Fml XTm n k := fFm D ⋏ fAxm bDat D (.fst D)
/-- **c is a copy of D over (D', L).** -/
def fCopD (D' L : Cl k) (D c : XTm n) : Fml XTm n k := fTup (fNmD D' L) (fNmL L) (.fst D) c ⋏ fAgree bDat (bRel L) (.fst D) D c
/-- **c is the least copy of D**: at each place at most every other copy. -/
def fLeaD (D' L : Cl k) (D c : XTm n) : Fml XTm n k := fCopD D' L D c ⋏ .all (fCopD D' L (up D) v0 ⟹ .ball (.fst (up D)) ∼(fLess (fNmL L) (xent v1 v0) (xent (up2 c) v0)))
end

/-! ### The formulas say what the notions say -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}

theorem sat_tup {D L : Cl k} {A S : Set 𝔐.N} (hD : Is V D A) (h : Is V L S) (m e : XTm n) (v : Fin n → 𝔐.N) : Sat (fTup D L m e) v V ↔ Tup A S (ev m v) (ev e v) := by
  simp only [fTup, sat_and, sat_seq, sat_eq, ev_fst, sat_ball, hD _ _, ev_ent, ev_up, ev_v0, v1_eq, is_less h]
  exact tup_iff.symm
theorem sat_cut {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (a t c : XTm n) (v : Fin n → 𝔐.N) : Sat (fCut L a t c) v V ↔ Cut S (ev a v) (ev t v) (ev c v) := by
  simp only [fCut, sat_and, sat_le, sat_not, sat_imp, ev_fst, sat_ball, ev_ent, ev_up, ev_v0, is_less h]; rfl
theorem sat_addR {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (a b c : XTm n) (v : Fin n → 𝔐.N) : Sat (fAddR L a b c) v V ↔ AddR S (ev a v) (ev b v) (ev c v) := by
  simp only [fAddR, sat_and, sat_or, sat_not, sat_eq, ev_zero, ev_one, ev_add, ev_fst, sat_ball, sat_bex, ev_ent, ev_up, ev_v0, v1_eq, sat_cut h]; rfl
theorem sat_putR {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (a j c : XTm n) (v : Fin n → 𝔐.N) : Sat (fPutR L a j c) v V ↔ PutR S (ev a v) (ev j v) (ev c v) := by
  simp only [fPutR, sat_and, sat_eq, ev_one, ev_add, ev_fst, sat_ball, sat_bex, ev_ent, ev_up, ev_v0, sat_cut h]; rfl
@[simp] theorem sat_one (x : XTm n) (v : Fin n → 𝔐.N) : Sat (fOne x) v V ↔ One (ev x v) := by
  simp only [fOne, sat_and, sat_eq, ev_zero, ev_one, ev_fst, ev_snd, ev_ent]; rfl
@[simp] theorem sat_clP (x : XTm n) (v : Fin n → 𝔐.N) : Sat (fClP x) v V ↔ ClP (ev x v) := by
  simp only [fClP, sat_and, sat_or, sat_eq, ev_zero, ev_one, ev_fst, ev_snd, ev_ent]; rfl
@[simp] theorem sat_mrk (j x : XTm n) (v : Fin n → 𝔐.N) : Sat (fMrk j x) v V ↔ Mrk (ev j v) (ev x v) := by
  simp only [fMrk, sat_and, sat_eq, ev_zero, ev_one, ev_fst, ev_snd, ev_ent]; rfl
@[simp] theorem sat_isM (x : XTm n) (v : Fin n → 𝔐.N) : Sat (fIsM x) v V ↔ IsM (ev x v) := by
  simp only [fIsM, sat_bex, sat_mrk, ev_one, ev_add, ev_up, ev_v0]; rfl
@[simp] theorem sat_mulR (j a c : XTm n) (v : Fin n → 𝔐.N) : Sat (fMulR j a c) v V ↔ MulR (ev j v) (ev a v) (ev c v) := by
  simp only [fMulR, sat_and, sat_or, sat_not, sat_eq, ev_zero, ev_one, ev_fst, ev_snd, ev_ent, sat_putR is_nlt]; rfl
@[simp] theorem sat_timesR (a x c : XTm n) (v : Fin n → 𝔐.N) : Sat (fTimesR a x c) v V ↔ TimesR (ev a v) (ev x v) (ev c v) := by
  simp only [fTimesR, sat_bex, sat_and, sat_mrk, sat_mulR, ev_one, ev_add, ev_up, ev_v0]; rfl
@[simp] theorem sat_nxt (a b : XTm n) (v : Fin n → 𝔐.N) : Sat (fNxt a b) v V ↔ Nxt (ev a v) (ev b v) := by
  simp only [fNxt, sat_bex, sat_and, sat_or, sat_one, sat_mrk, ev_zero, ev_one, ev_add, ev_up, ev_v0]; rfl

/-- B gives the relations R(a), for the value a of its first term. -/
structure IsR (V : Fin k → 𝔐.sets) (B : RB k) (R : 𝔐.N → RS 𝔐) : Prop where
  S : ∀ {n : ℕ} (D a b c : XTm n) (v : Fin n → 𝔐.N), Sat (B.S D a b c) v V ↔ (R (ev D v)).S (ev a v) (ev b v) (ev c v)
  C : ∀ {n : ℕ} (D a : XTm n) (v : Fin n → 𝔐.N), Sat (B.C D a) v V ↔ (R (ev D v)).C (ev a v)
  O : ∀ {n : ℕ} (D a : XTm n) (v : Fin n → 𝔐.N), Sat (B.O D a) v V ↔ (R (ev D v)).O (ev a v)
  I : ∀ {n : ℕ} (D a : XTm n) (v : Fin n → 𝔐.N), Sat (B.I D a) v V ↔ (R (ev D v)).I (ev a v)
  T : ∀ {n : ℕ} (D a b c : XTm n) (v : Fin n → 𝔐.N), Sat (B.T D a b c) v V ↔ (R (ev D v)).T (ev a v) (ev b v) (ev c v)
  M : ∀ {n : ℕ} (D a : XTm n) (v : Fin n → 𝔐.N), Sat (B.M D a) v V ↔ (R (ev D v)).M (ev a v)
  X : ∀ {n : ℕ} (D a b : XTm n) (v : Fin n → 𝔐.N), Sat (B.X D a b) v V ↔ (R (ev D v)).X (ev a v) (ev b v)

theorem isR_dat : IsR V bDat (datR (𝔐 := 𝔐)) := ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
theorem isR_rel {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) : IsR V (bRel L) (relT S) :=
  ⟨fun _ _ _ _ _ => sat_addR (is_tl h) _ _ _ _, fun _ _ _ => sat_clP _ _, fun _ _ _ => sat_one _ _, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => sat_timesR _ _ _ _, fun _ _ _ => sat_isM _ _, fun _ _ _ _ => sat_nxt _ _ _⟩

variable {B B' : RB k} {R R' : 𝔐.N → RS 𝔐}
theorem IsR.N (h : IsR V B R) (D a b c : XTm n) (v : Fin n → 𝔐.N) : Sat (B.N D a b c) v V ↔ (R (ev D v)).N (ev a v) (ev b v) (ev c v) := by
  simp only [RB.N, sat_and, h.S, h.I, sat_ball, sat_not, ev_up, ev_v0]; rfl
theorem IsR.P (h : IsR V B R) (D a b c : XTm n) (v : Fin n → 𝔐.N) : Sat (B.P D a b c) v V ↔ (R (ev D v)).P (ev a v) (ev b v) (ev c v) := by
  simp only [RB.P, sat_and, h.T, h.I, sat_ball, sat_not, ev_up, ev_v0]; rfl

/-- **The formula of the conditions says `Axm`.** -/
theorem sat_axm (h : IsR V B R) (D m : XTm n) (v : Fin n → 𝔐.N) : Sat (fAxm B D m) v V ↔ Axm (R (ev D v)) (ev m v) := by
  simp only [fAxm, sat_and, sat_or, sat_not, sat_imp, sat_iff, sat_eq, sat_lt, sat_le, sat_ball, sat_bex, h.S, h.C, h.O, h.I, h.T, h.M, h.X, h.N, h.P, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, ev_zero, ev_one]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
theorem sat_agree (h : IsR V B R) (h' : IsR V B' R') (m D E : XTm n) (v : Fin n → 𝔐.N) : Sat (fAgree B B' m D E) v V ↔ Agree (ev m v) (R (ev D v)) (R' (ev E v)) := by
  simp only [fAgree, sat_and, sat_iff, sat_ball, h.S, h.C, h.O, h.I, h.T, h.M, h.X, h'.S, h'.C, h'.O, h'.I, h'.T, h'.M, h'.X, ev_up, ev_v0, v1_eq, v2_eq]
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩, fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩

@[simp] theorem sat_chr (m s : XTm n) (v : Fin n → 𝔐.N) : Sat (fChr m s) v V ↔ Chr (ev m v) (ev s v) := by
  simp only [fChr, xtri, sat_and, sat_or, sat_eq, sat_seq, sat_ball, sat_bex, ev_pair, ev_fst, ev_ent, ev_up, ev_add, ev_zero, ev_one, ev_v0, v1_eq, v2_eq, v3_eq]; rfl
@[simp] theorem sat_uz (m s : XTm n) (v : Fin n → 𝔐.N) : Sat (fUz m s) v V ↔ Uz (ev m v) (ev s v) := by
  simp only [fUz, xtri, sat_imp, sat_eq, sat_ball, ev_pair, ev_ent, ev_up, ev_zero, ev_one, ev_v0, v1_eq, v2_eq]; rfl
@[simp] theorem sat_uy (m s : XTm n) (v : Fin n → 𝔐.N) : Sat (fUy m s) v V ↔ Uy (ev m v) (ev s v) := by
  simp only [fUy, xtri, sat_imp, sat_eq, sat_ball, ev_pair, ev_ent, ev_up, ev_zero, ev_one, ev_v0, v1_eq, v2_eq]; rfl
@[simp] theorem sat_fm (D : XTm n) (v : Fin n → 𝔐.N) : Sat (fFm D) v V ↔ Fm (ev D v) := by
  simp only [fFm, sat_and, sat_eq, sat_lt, sat_chr, sat_uz, sat_uy, ev_pair, ev_fst, ev_zero]; rfl
/-- **The formula says `AxD`.** -/
@[simp] theorem sat_axD (D : XTm n) (v : Fin n → 𝔐.N) : Sat (fAxD D) v V ↔ AxD (ev D v) := by
  simp only [fAxD, sat_and, sat_fm, sat_axm isR_dat]; rfl
/-- **The formula says `CopD`.** -/
theorem sat_copD {D' L : Cl k} {A S : Set 𝔐.N} (hD : Is V D' A) (h : Is V L S) (D c : XTm n) (v : Fin n → 𝔐.N) : Sat (fCopD D' L D c) v V ↔ CopD A S (ev D v) (ev c v) := by
  simp only [fCopD, sat_and, sat_tup (is_nmD hD h) (is_nmL h), sat_agree isR_dat (isR_rel h)]; rfl
/-- **The formula says `LeaD`.** -/
theorem sat_leaD {D' L : Cl k} {A S : Set 𝔐.N} (hD : Is V D' A) (h : Is V L S) (D c : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeaD D' L D c) v V ↔ LeaD A S (ev D v) (ev c v) := by
  simp only [fLeaD, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_copD hD h, is_less (is_nmL h), ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
end
#print axioms sat_leaD
end LogicUnity.CrossRepo.WeakBase.Syn
