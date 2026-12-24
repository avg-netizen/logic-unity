import LogicUnity.CrossRepo.RoadWeakBaseSynExt
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd

/-!
# WEAK BASE: "N(X) is a well-order for every well-order X" as a sentence, equivalent to ACA₀ over RCA₀

* The notions sequence, linear order, well-order, name, order of names as formulas, each with a theorem `sat_…`: the formula says the same as the notion of the modules `RoadWeakBaseClos*`.
* `rangeSent`: "the range of every injective function is a set". **`aca_range`**: over RCA₀ this one sentence gives all axioms of ACA₀ and follows from them.
* `woSent`: "for all D, L: if L is a well-order on D, then the names over (D, L), with their order, are a well-order".
* **`wo_sentence`**: `RCA ⊢* rangeSent ↔ woSent`, one sentence. `wo_of_aca`, `aca_of_wo`: the same with the scheme: ACA entails `woSent`, and RCA with `woSent` entails each axiom of ACA.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-- A formula in one place, for each number of variables: a class of numbers. -/
abbrev Cl (k : ℕ) : Type := {n : ℕ} → XTm n → Fml XTm n k
/-- The class of the elements of a set variable. -/
def vCl {k : ℕ} (X : Fin k) : Cl k := fun t => t ε X
/-- (s, t) is in the class L. -/
def fLess {n k : ℕ} (L : Cl k) (s t : XTm n) : Fml XTm n k := L (xpair s t)
def fLe {n k : ℕ} (s t : XTm n) : Fml XTm n k := ∼(t ≺ s)
/-- The pairs (x, y) with R x y. -/
def fRel {k : ℕ} (R : {n : ℕ} → XTm n → XTm n → Fml XTm n k) : Cl k := fun p => .ex (.ex (up (up p) ≐ xpair v1 v0 ⋏ R v1 v0))

section
variable {n k : ℕ}

/-- s is the code of a sequence, the least one. -/
def fSeq (s : XTm n) : Fml XTm n k := .ball s ∼(.fst v0 ≐ .fst (up s) ⋏ .ball (.fst (up s)) (xent v1 v0 ≐ xent (up (up s)) v0))
/-- The lexicographic order of sequences. -/
def fLexS (L : Cl k) (s t : XTm n) : Fml XTm n k :=
  .bex (.fst t) (fLe v0 (.fst (up s)) ⋏ .ball v0 (xent (up (up s)) v0 ≐ xent (up (up t)) v0) ⋏ (v0 ≐ .fst (up s) ⋎ (v0 ≺ .fst (up s) ⋏ fLess L (xent (up s) v0) (xent (up t) v0))))
def fLexL (L : Cl k) : Cl k := fRel (fLexS L)
/-- The nonincreasing sequences over D. -/
def fPw (D L : Cl k) : Cl k := fun s =>
  fSeq s ⋏ .ball (.fst s) (D (xent (up s) v0)) ⋏ .ball (.fst s) (.ball v0 ∼(fLess L (xent (up (up s)) v0) (xent (up (up s)) v1)))
def fUniv : Cl k := fun t => t ≐ t
def fNLt : Cl k := fRel fun s t => s ≺ t
/-- 0, or x + 1 with x in D. -/
def fODom (D : Cl k) (a : XTm n) : Fml XTm n k := a ≐ 0 ⋎ .bex a (up a ≐ v0 + 1 ⋏ D v0)
def fOLt (L : Cl k) (a b : XTm n) : Fml XTm n k := (a ≐ 0 ⋏ ∼(b ≐ 0)) ⋎ .bex a (.bex (up b) (up (up a) ≐ v1 + 1 ⋏ up (up b) ≐ v0 + 1 ⋏ fLess L v1 v0))
/-- The terms: a seed of D or none, and a nonincreasing sequence of numbers. -/
def fTD (D : Cl k) : Cl k := fun t => t ≐ xpair (.fst t) (.snd t) ⋏ fODom D (.fst t) ⋏ fPw fUniv fNLt (.snd t)
def fTL (L : Cl k) : Cl k := fRel fun t t' => fOLt L (.fst t) (.fst t') ⋎ (.fst t ≐ .fst t' ⋏ fLess (fLexL fNLt) (.snd t) (.snd t'))
/-- **The names over (D, L)**: nonincreasing sequences of terms. -/
def fNmD (D L : Cl k) : Cl k := fPw (fTD D) (fTL L)
/-- **Their order.** -/
def fNmL (L : Cl k) : Cl k := fLexL (fTL L)

/-- F is a function. -/
def fFun (F : Fin k) : Fml XTm n k := .all (.ex (xpair v1 v0 ε F)) ⋏ .all (.all (.all (xpair v2 v1 ε F ⟹ xpair v2 v0 ε F ⟹ v1 ≐ v0)))
/-- L is a linear order on D. -/
def fLin (D L : Fin k) : Fml XTm n k :=
  .all (v0 ε D ⟹ ∼(xpair v0 v0 ε L)) ⋏
  .all (.all (.all (v2 ε D ⟹ v1 ε D ⟹ v0 ε D ⟹ xpair v2 v1 ε L ⟹ xpair v1 v0 ε L ⟹ xpair v2 v0 ε L))) ⋏
  .all (.all (v1 ε D ⟹ v0 ε D ⟹ xpair v1 v0 ε L ⋎ v1 ≐ v0 ⋎ xpair v0 v1 ε L))
/-- **L is a well-order on D**: a linear order, and no function F has values in D with F(n+1) below F(n) for all n. -/
def fWO (D L : Fin k) : Fml XTm n k :=
  fLin D L ⋏ ∼(.exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ v0 ε D.succ)) ⋏ .all (.all (.all (xpair (v2 + 1) v1 ε X0 ⟹ xpair v2 v0 ε X0 ⟹ xpair v1 v0 ε L.succ)))))
end

/-! ### The formulas say what the notions say -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}

/-- The class C defines the set S. -/
def Is (V : Fin k → 𝔐.sets) (C : Cl k) (S : Set 𝔐.N) : Prop := ∀ {n : ℕ} (t : XTm n) (v : Fin n → 𝔐.N), Sat (C t) v V ↔ ev t v ∈ S

theorem is_v (X : Fin k) : Is V (vCl X) (V X).1 := fun _ _ => Iff.rfl
theorem is_less {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fLess L s t) v V ↔ Less S (ev s v) (ev t v) := h _ _
@[simp] theorem sat_le (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fLe s t) v V ↔ ev s v ≤ ev t v := by simp [fLe]
theorem is_rel {R : {n : ℕ} → XTm n → XTm n → Fml XTm n k} {Q : 𝔐.N → 𝔐.N → Prop} (h : ∀ {n : ℕ} (s t : XTm n) (v : Fin n → 𝔐.N), Sat (R s t) v V ↔ Q (ev s v) (ev t v)) : Is V (fRel R) (relSet Q) := fun p v => by
  simp only [fRel, sat_ex, sat_and, sat_eq, ev_up, ev_pair, v1_eq, ev_v0, h]; rfl
@[simp] theorem sat_seq (s : XTm n) (v : Fin n → 𝔐.N) : Sat (fSeq s) v V ↔ IsSeq (ev s v) := by
  simp only [fSeq, sat_ball, sat_not, sat_and, sat_eq, ev_up, ev_fst, ev_ent, v1_eq, ev_v0]; rfl
theorem sat_lexS {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fLexS L s t) v V ↔ LexS S (ev s v) (ev t v) := by
  simp only [fLexS, sat_bex, sat_ball, sat_and, sat_or, sat_eq, sat_lt, sat_le, ev_up, ev_fst, ev_ent, ev_v0, is_less h]; rfl
theorem is_lexL {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) : Is V (fLexL L) (LexL S) := is_rel (sat_lexS h)
theorem is_pw {D L : Cl k} {A S : Set 𝔐.N} (hD : Is V D A) (h : Is V L S) : Is V (fPw D L) (Pw A S) := fun s v => by
  simp only [fPw, sat_ball, sat_and, sat_not, sat_seq, ev_up, ev_fst, ev_ent, v1_eq, ev_v0, is_less h, hD _ _]; rfl
theorem is_univ : Is V fUniv (Set.univ : Set 𝔐.N) := fun _ _ => iff_of_true rfl trivial
theorem is_nlt : Is V fNLt (NLt 𝔐) := is_rel fun _ _ _ => Iff.rfl
theorem sat_oDom {D : Cl k} {A : Set 𝔐.N} (hD : Is V D A) (a : XTm n) (v : Fin n → 𝔐.N) : Sat (fODom D a) v V ↔ ODom A (ev a v) := by
  simp only [fODom, sat_bex, sat_and, sat_or, sat_eq, ev_up, ev_add, ev_zero, ev_one, ev_v0, hD _ _]; rfl
theorem sat_oLt {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) (a b : XTm n) (v : Fin n → 𝔐.N) : Sat (fOLt L a b) v V ↔ OLt S (ev a v) (ev b v) := by
  simp only [fOLt, sat_bex, sat_and, sat_or, sat_not, sat_eq, ev_up, ev_add, ev_zero, ev_one, v1_eq, ev_v0, is_less h]; rfl
theorem is_td {D : Cl k} {A : Set 𝔐.N} (hD : Is V D A) : Is V (fTD D) (TD A) := fun t v => by
  simp only [fTD, sat_and, sat_eq, ev_pair, ev_fst, ev_snd, sat_oDom hD, is_pw is_univ is_nlt _ _]; rfl
theorem is_tl {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) : Is V (fTL L) (TL S) := is_rel fun s t v => by
  simp only [sat_and, sat_or, sat_eq, ev_fst, ev_snd, sat_oLt h, is_less (is_lexL is_nlt)]; rfl
theorem is_nmD {D L : Cl k} {A S : Set 𝔐.N} (hD : Is V D A) (h : Is V L S) : Is V (fNmD D L) (NmD A S) := is_pw (is_td hD) (is_tl h)
theorem is_nmL {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) : Is V (fNmL L) (NmL S) := is_lexL (is_tl h)

@[simp] theorem sat_fun (F : Fin k) (v : Fin n → 𝔐.N) : Sat (fFun F) v V ↔ IsFun (V F).1 := by
  simp only [fFun, sat_and, sat_all, sat_ex, sat_imp, sat_mem, sat_eq, ev_pair, v2_eq, v1_eq, ev_up, ev_v0]
  exact ⟨fun h => ⟨(V F).2, h.1, h.2⟩, fun h => ⟨h.2, h.3⟩⟩
@[simp] theorem sat_lin (D L : Fin k) (v : Fin n → 𝔐.N) : Sat (fLin D L) v V ↔ Lin (V D).1 (V L).1 := by
  simp only [fLin, sat_and, sat_or, sat_not, sat_all, sat_imp, sat_mem, sat_eq, ev_pair, v2_eq, v1_eq, ev_up, ev_v0]
  exact ⟨fun h => ⟨(V D).2, (V L).2, h.1, h.2.1, h.2.2⟩, fun h => ⟨h.3, h.4, h.5⟩⟩
@[simp] theorem sat_wo (D L : Fin k) (v : Fin n → 𝔐.N) : Sat (fWO D L) v V ↔ WO (V D).1 (V L).1 := by
  have e (F : 𝔐.sets) (X : Fin k) : (cns F V X.succ : 𝔐.sets) = V X := rfl
  simp only [fWO, sat_and, sat_not, sat_lin, sat_exS, sat_fun, sat_all, sat_imp, sat_mem, ev_pair, ev_add, ev_one, v2_eq, v1_eq, ev_up, ev_v0, X0_val, e]
  constructor
  · rintro ⟨l, h⟩
    refine ⟨l, fun ⟨F, f, d, c⟩ => h ⟨⟨F, f.mem⟩, f, fun n y hy => f.val_eq.mpr hy ▸ d n, fun n y z hy hz => ?_⟩⟩
    rw [← f.val_eq.mpr hy, ← f.val_eq.mpr hz]; exact c n
  · rintro w
    exact ⟨w.toLin, fun ⟨F, f, d, c⟩ => w.nd ⟨F.1, f, fun n => d n _ (f.pair_val n), fun n => c n _ _ (f.pair_val _) (f.pair_val _)⟩⟩
end

/-! ### The sentences -/

/-- "The range of every injective function is a set." -/
def rangeX : Fml XTm 0 0 := .allS (fFun X0 ⟹ .all (.all (.all (xpair v2 v0 ε X0 ⟹ xpair v1 v0 ε X0 ⟹ v2 ≐ v1))) ⟹ .exS (.all (v0 ε X0 ⟺ .ex (xpair v0 v1 ε X1))))
/-- "For all D, L with L a well-order on D, and all D', L' that consist of the names over (D, L) and of the pairs in their order: L' is a well-order on D'." -/
def woX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .allS (.allS (.all (v0 ε X1 ⟺ fNmD (vCl X3) (vCl X2) v0) ⟹ .all (v0 ε X0 ⟺ fNmL (vCl X2) v0) ⟹ fWO X1 X0))))
/-- The same in the pure language. -/
def rangeSent : Sentence := tr rangeX
def woSent : Sentence := tr woX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem tru_range : Tru 𝔐 rangeSent ↔ SigmaCA 𝔐 := by
  refine (tru_tr _).trans (.trans ?_ ca_iff_ranges.symm)
  simp only [rangeX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_iff, sat_fun, sat_mem, sat_eq, ev_pair, v2_eq, v1_eq, ev_up, ev_v0, X0_val, X1_val]
  constructor
  · intro H F f inj
    obtain ⟨Y, h⟩ := H ⟨F, f.mem⟩ f fun x x' y a b => inj ((f.val_eq.mpr a).trans (f.val_eq.mpr b).symm)
    exact (Set.ext fun y => (h y).trans (exists_congr fun x => f.val_eq.symm) : Y.1 = _) ▸ Y.2
  · intro H F f inj
    have := H F.1 f fun x x' e => inj x x' _ (f.pair_val x) (e ▸ f.pair_val x')
    exact ⟨⟨_, this⟩, fun y => exists_congr fun x => f.val_eq⟩

/-- **The sentence says that the names over every well-order are a well-order.** -/
theorem tru_wo : Tru 𝔐 woSent ↔ ∀ D L : Set 𝔐.N, WO D L → WO (NmD D L) (NmL L) := by
  refine (tru_tr _).trans ?_
  simp only [woX, sat_allS, sat_all, sat_imp, sat_iff, sat_wo, sat_mem, ev_v0, X0_val, X1_val, is_nmD (is_v _) (is_v _) _ _, is_nmL (is_v _) _ _, X2_val, X3_val]
  constructor
  · intro H D L w
    have l := names_lin w.toLin
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro H D L w D' L' h h'
    rw [show D'.1 = _ from Set.ext h, show L'.1 = _ from Set.ext h']; exact H _ _ w
end

/-! ### The results on RCA₀ -/

theorem mod_union {𝔐 : Model.{u}} {T U : Set Sentence} : Mod 𝔐 (T ∪ U) ↔ Mod 𝔐 T ∧ Mod 𝔐 U := ⟨fun h => ⟨fun φ k => h φ (.inl k), fun φ k => h φ (.inr k)⟩, fun h φ k => k.elim (h.1 φ) (h.2 φ)⟩
theorem mod_one {𝔐 : Model.{u}} {φ : Sentence} : Mod 𝔐 {φ} ↔ Tru 𝔐 φ := ⟨fun h => h φ rfl, fun h ψ k => by rw [Set.mem_singleton_iff.mp k]; exact h⟩

/-- **ACA₀ is given by one sentence over RCA₀**: the models of ACA are the models of RCA with `rangeSent`. -/
theorem aca_range {𝔐 : Model.{u}} : Mod 𝔐 ACA ↔ Mod 𝔐 (RCA ∪ {rangeSent}) := by
  rw [aca_iff, mod_union, mod_one, rca_iff]
  exact and_congr_right fun _ => tru_range.symm

/-- **RCA₀ ⊨ (ACA₀ ↔ the names over every well-order are a well-order).** -/
theorem wo_sentence : Ent.{u} RCA (rangeSent ⟺ woSent) := fun 𝔐 h => by
  have := rca_iff.mp h
  exact sat_iff.mpr (tru_range.trans (wo_iff.symm.trans tru_wo.symm))
theorem wo_of_aca : Ent.{u} ACA woSent := fun 𝔐 h => by
  obtain ⟨_, A⟩ := aca_iff.mp h
  exact tru_wo.mpr (wo_iff.mpr A)
theorem aca_of_wo : ∀ φ ∈ ACA, Ent.{u} (RCA ∪ {woSent}) φ := fun φ hφ 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact aca_iff.mpr ⟨this, wo_iff.mp (tru_wo.mp (mod_one.mp w))⟩ φ hφ

#print axioms aca_range
#print axioms wo_sentence
#print axioms aca_of_wo
end LogicUnity.CrossRepo.WeakBase.Syn
