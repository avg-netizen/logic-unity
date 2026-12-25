import LogicUnity.CrossRepo.RoadWeakBaseDrvRca
import LogicUnity.CrossRepo.RoadWeakBaseNamStd

/-!
# WEAK BASE: the strength of the level with one named map, as sentences derivable in RCA₀

The world is ω^X, X = (D, L): the names are the nonincreasing sequences over D in the lexicographic order. The maps are ξ ↦ β + ξ, β given by a name B, and ω·ξ.

* `fEas`, `fTig`, `fStop`, `fVal`, `fClosedB`, `fCopB`, `fLeastB`, `fMulF`: the notions of `RoadWeakBaseNam{Rel,Low,Mul}` as formulas, each with a theorem `sat_…`.
* `leaBX`: "for all D, L with L a well-order on D, all B and all closed y there is a least copy of y". **`lea_prv`**: RCA₀ proves that this is equivalent to `collSent` (BΣ⁰₂).
* `cmpBX`: "for all D, L with L a well-order on D and all B there is one set that compares all entries of least copies". **`cmp_prv`**: equivalent to `isigSent`.
* `IS2`: RCA₀ with induction for all Σ⁰₂ formulas; `isigSent`: Σ⁰₂ induction for one formula with a set parameter. `is2_iff`, `is2_isig`: they agree.
* `mulX`: "for each infinite well-order there is a function that is ω·ξ on the names". **`mul_prv`**: equivalent to `rangeSent` (ACA₀).
* `copB_class`, `leastB_class`: copies and least copies do not depend on which copy represents the pattern.

A pattern is given by a closed tuple of the same world.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐] {D L : Set 𝔐.N} {B y c c' : 𝔐.N}
/-- If c is a copy of y, then y and c have the same copies. -/
theorem copB_class (h : CopB D L B y c) : CopB D L B y c' ↔ CopB D L B c c' := by
  have e : len c = len y := h.tup.len
  constructor
  · intro k
    refine ⟨e ▸ k.tup, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
    · exact fun p hp => (h.zero p hp).symm.trans (k.zero p hp)
    · exact fun p hp p' hp' q hq q' hq' a b => (h.eas p hp p' hp' q hq q' hq' a b).symm.trans (k.eas p hp p' hp' q hq q' hq' a b)
    · exact fun p hp q hq a => (h.tig p hp q hq a).symm.trans (k.tig p hp q hq a)
    · exact fun p hp q hq => (h.map p hp q hq).symm.trans (k.map p hp q hq)
    · exact fun q hq => (h.val q hq).symm.trans (k.val q hq)
  · intro k
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
    rw [e] at k1 k2 k3 k4 k5 k6
    exact ⟨k1, fun p hp => (h.zero p hp).trans (k2 p hp), fun p hp p' hp' q hq q' hq' a b => (h.eas p hp p' hp' q hq q' hq' a b).trans (k3 p hp p' hp' q hq q' hq' a b),
      fun p hp q hq a => (h.tig p hp q hq a).trans (k4 p hp q hq a), fun p hp q hq => (h.map p hp q hq).trans (k5 p hp q hq), fun q hq => (h.val q hq).trans (k6 q hq)⟩
/-- Then they also have the same least copy. So `LeaB` and `CmpB` speak about patterns, not about the tuples that represent them. -/
theorem leastB_class (h : CopB D L B y c) : LeastB D L B y c' ↔ LeastB D L B c c' := by
  unfold LeastB
  rw [h.tup.len]
  exact and_congr (copB_class h) (forall_congr' fun _ => imp_congr_left (copB_class h))
end LogicUnity.CrossRepo.WeakBase

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### The notions as formulas -/

section
variable {n k : ℕ}
/-- x′ − x ≤ y′ − y. -/
def fEas (D L : Cl k) (x x' y y' : XTm n) : Fml XTm n k :=
  .ex (.ex (fPw D L v1 ⋏ fPw D L v0 ⋏ fAddR L (up2 x) v1 (up2 x') ⋏ fAddR L (up2 y) v0 (up2 y') ⋏ ∼(fLexS L v0 v1)))
/-- y = x + ω^e for some e. -/
def fTig (D L : Cl k) (x y : XTm n) : Fml XTm n k := .ex (fPw D L v0 ⋏ .fst v0 ≐ 1 ⋏ fAddR L (up x) v0 (up y))
/-- y = B + z for some z. -/
def fVal (D L : Cl k) (B y : XTm n) : Fml XTm n k := .ex (fPw D L v0 ⋏ fAddR L (up B) v0 (up y))
/-- z is x and the first term of y − x. -/
def fStop (D L : Cl k) (x y z : XTm n) : Fml XTm n k :=
  .ex (.ex (fPw D L v1 ⋏ ∼(.fst v1 ≐ 0) ⋏ fAddR L (up2 x) v1 (up2 y) ⋏ fPw D L v0 ⋏ .fst v0 ≐ 1 ⋏ xent v0 0 ≐ xent v1 0 ⋏ fAddR L (up2 x) v0 (up2 z)))
/-- **y is a closed tuple.** -/
def fClosedB (D L : Cl k) (B y : XTm n) : Fml XTm n k :=
  fTup (fPw D L) (fLexL L) (.fst y) y ⋏ .bex (.fst y) (.fst (xent (up y) v0) ≐ 0) ⋏
  bl2 (.fst y) (.all (fPw D L v0 ⟹ fStop D L (xent (up3 y) v2) (xent (up3 y) v1) v0 ⟹ .bex (.fst (up3 y)) (xent (up4 y) v0 ≐ v1))) ⋏
  .all (fPw D L v0 ⟹ .ball (.fst (up y)) (fAddR L (up2 B) v1 (xent (up2 y) v0) ⟹ .bex (.fst (up2 y)) (xent (up3 y) v0 ≐ v2)))
/-- **c is a copy of y.** -/
def fCopB (D L : Cl k) (B y c : XTm n) : Fml XTm n k :=
  fTup (fPw D L) (fLexL L) (.fst y) c ⋏ bl1 (.fst y) (.fst (xent (up y) v0) ≐ 0 ⟺ .fst (xent (up c) v0) ≐ 0) ⋏
  bl4 (.fst y) (fLe v3 v2 ⟹ fLe v1 v0 ⟹ (fEas D L (xent (up4 y) v3) (xent (up4 y) v2) (xent (up4 y) v1) (xent (up4 y) v0) ⟺ fEas D L (xent (up4 c) v3) (xent (up4 c) v2) (xent (up4 c) v1) (xent (up4 c) v0))) ⋏
  bl2 (.fst y) (v1 ≺ v0 ⟹ (fTig D L (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fTig D L (xent (up2 c) v1) (xent (up2 c) v0))) ⋏
  bl2 (.fst y) (fAddR L (up2 B) (xent (up2 y) v1) (xent (up2 y) v0) ⟺ fAddR L (up2 B) (xent (up2 c) v1) (xent (up2 c) v0)) ⋏
  bl1 (.fst y) (fVal D L (up B) (xent (up y) v0) ⟺ fVal D L (up B) (xent (up c) v0))
/-- **c is the least copy of y**, at each place. -/
def fLeastB (D L : Cl k) (B y c : XTm n) : Fml XTm n k := fCopB D L B y c ⋏ .all (fCopB D L (up B) (up y) v0 ⟹ .ball (.fst (up y)) ∼(fLexS L (xent v1 v0) (xent (up2 c) v0)))
/-- **G is ω·ξ on the names over (D, L).** -/
def fMulF (D L G : Fin k) : Fml XTm n k :=
  .all (.all (fPw (vCl D) (vCl L) v1 ⟹ xpair v1 v0 ε G ⟹ fPw (vCl D) (vCl L) v0)) ⋏
  .all (.all (.all (.all (.all (.all (fPw (vCl D) (vCl L) v5 ⟹ fPw (vCl D) (vCl L) v4 ⟹ fPw (vCl D) (vCl L) v3 ⟹ fAddR (vCl L) v5 v4 v3 ⟹
    xpair v5 v2 ε G ⟹ xpair v4 v1 ε G ⟹ xpair v3 v0 ε G ⟹ fAddR (vCl L) v2 v1 v0)))))) ⋏
  .all (.all (.all (.all (fPw (vCl D) (vCl L) v3 ⟹ fPw (vCl D) (vCl L) v2 ⟹ fLexS (vCl L) v3 v2 ⟹ xpair v3 v1 ε G ⟹ xpair v2 v0 ε G ⟹ fLexS (vCl L) v1 v0)))) ⋏
  .all (fPw (vCl D) (vCl L) v0 ⟹ (.ex (fPw (vCl D) (vCl L) v0 ⋏ xpair v0 v1 ε G) ⟺ .ball (.fst v0) (.ex (v0 ε D ⋏ fLess (vCl L) v0 (xent v2 v1)))))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L : Cl k} {A S : Set 𝔐.N}

theorem sat_eas (hD : Is V D A) (h : Is V L S) (x x' y y' : XTm n) (v : Fin n → 𝔐.N) : Sat (fEas D L x x' y y') v V ↔ EasR A S (ev x v) (ev x' v) (ev y v) (ev y' v) := by
  simp only [fEas, sat_ex, sat_and, sat_not, is_pw hD h _ _, sat_addR h, sat_lexS h, ev_up, ev_v0, v1_eq]; rfl
theorem sat_tig (hD : Is V D A) (h : Is V L S) (x y : XTm n) (v : Fin n → 𝔐.N) : Sat (fTig D L x y) v V ↔ TigR A S (ev x v) (ev y v) := by
  simp only [fTig, sat_ex, sat_and, sat_eq, is_pw hD h _ _, sat_addR h, ev_fst, ev_one, ev_up, ev_v0]; rfl
theorem sat_val (hD : Is V D A) (h : Is V L S) (B y : XTm n) (v : Fin n → 𝔐.N) : Sat (fVal D L B y) v V ↔ ValR A S (ev B v) (ev y v) := by
  simp only [fVal, sat_ex, sat_and, is_pw hD h _ _, sat_addR h, ev_up, ev_v0]; rfl
theorem sat_stop (hD : Is V D A) (h : Is V L S) (x y z : XTm n) (v : Fin n → 𝔐.N) : Sat (fStop D L x y z) v V ↔ StopR A S (ev x v) (ev y v) (ev z v) := by
  simp only [fStop, sat_ex, sat_and, sat_not, sat_eq, is_pw hD h _ _, sat_addR h, ev_fst, ev_ent, ev_zero, ev_one, ev_up, ev_v0, v1_eq]; rfl
/-- **The formula says `ClosedB`.** -/
theorem sat_closedB (hD : Is V D A) (h : Is V L S) (B y : XTm n) (v : Fin n → 𝔐.N) : Sat (fClosedB D L B y) v V ↔ ClosedB A S (ev B v) (ev y v) := by
  simp only [fClosedB, sat_and, sat_all, sat_imp, sat_ball, sat_bex, sat_eq, sat_tup (is_pw hD h) (is_lexL h), is_pw hD h _ _, sat_stop hD h, sat_addR h, ev_fst, ev_ent, ev_zero, ev_up, ev_v0, v1_eq, v2_eq]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
/-- **The formula says `CopB`.** -/
theorem sat_copB (hD : Is V D A) (h : Is V L S) (B y c : XTm n) (v : Fin n → 𝔐.N) : Sat (fCopB D L B y c) v V ↔ CopB A S (ev B v) (ev y v) (ev c v) := by
  simp only [fCopB, sat_and, sat_imp, sat_iff, sat_ball, sat_eq, sat_lt, sat_le, sat_tup (is_pw hD h) (is_lexL h), sat_eas hD h, sat_tig hD h, sat_val hD h, sat_addR h, ev_fst, ev_ent, ev_zero, ev_up, ev_v0, v1_eq, v2_eq, v3_eq]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
/-- **The formula says `LeastB`.** -/
theorem sat_leastB (hD : Is V D A) (h : Is V L S) (B y c : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeastB D L B y c) v V ↔ LeastB A S (ev B v) (ev y v) (ev c v) := by
  simp only [fLeastB, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_copB hD h, sat_lexS h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
/-- **The formula says `MulF`.** -/
theorem sat_mulF (D L G : Fin k) (g : IsFun (V G).1) (v : Fin n → 𝔐.N) : Sat (fMulF D L G) v V ↔ MulF (V D).1 (V L).1 g.val := by
  simp only [fMulF, sat_and, sat_all, sat_ex, sat_imp, sat_iff, sat_ball, sat_mem, is_pw (is_v _) (is_v _) _ _, is_less (is_v _), sat_addR (is_v _), sat_lexS (is_v _), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, ← g.val_eq]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨fun x hx => a x _ hx rfl, fun x y z hx hy hz h => b x y z _ _ _ hx hy hz h rfl rfl rfl, fun x y hx hy h => c x y _ _ hx hy h rfl rfl, d⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨?_, ?_, ?_, d⟩
    · rintro x _ hx rfl; exact a x hx
    · rintro x y z _ _ _ hx hy hz h rfl rfl rfl; exact b x y z hx hy hz h
    · rintro x y _ _ hx hy h rfl rfl; exact c x y hx hy h
end

/-! ### The sentences -/

/-- "For all D, L with L a well-order on D, all names B over (D, L) and all closed tuples y there is a least copy of y." -/
def leaBX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (fClosedB (vCl X1) (vCl X0) v1 v0 ⟹ .ex (fLeastB (vCl X1) (vCl X0) v2 v1 v0)))))
/-- "For all D, L with L a well-order on D and all names B over (D, L) there is a set F such that for all closed y, y' with least copies c, c' and all places p, q: ((y, p), (y', q)) ∈ F iff c_p < c'_q." -/
def cmpBX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .exS (.all (.all (fClosedB (vCl X2) (vCl X1) v2 v1 ⟹ fClosedB (vCl X2) (vCl X1) v2 v0 ⟹
  .all (.all (fLeastB (vCl X2) (vCl X1) v4 v3 v1 ⟹ fLeastB (vCl X2) (vCl X1) v4 v2 v0 ⟹ .ball (.fst v3) (.ball (.fst v3) (xpair (xpair v5 v1) (xpair v4 v0) ε X0 ⟺ fLexS (vCl X1) (xent v3 v1) (xent v2 v0)))))))))))
/-- "For all D, L with L a well-order on D: if there are increasing tuples of every length, there is a function that is ω·ξ on the names over (D, L)." -/
def mulX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (.ex (fTup (vCl X1) (vCl X0) v1 v0)) ⟹ .exS (fFun X0 ⋏ fMulF X2 X1 X0)))
/-- "For every set X: induction on x for: there is y with (x, (y, w)) ∈ X for all w." -/
def isigX : Fml XTm 0 0 := .allS (.ex (.all (xpair 0 (xpair v1 v0) ε X0)) ⟹ .all (.ex (.all (xpair v2 (xpair v1 v0) ε X0)) ⟹ .ex (.all (xpair (v2 + 1) (xpair v1 v0) ε X0))) ⟹ .all (.ex (.all (xpair v2 (xpair v1 v0) ε X0))))
def leaSent : Sentence := tr leaBX
def cmpSent : Sentence := tr cmpBX
def mulSent : Sentence := tr mulX
def isigSent : Sentence := tr isigX
/-- **RCA₀ + IΣ⁰₂**: induction for all formulas `∃y ∀z θ` with θ bounded. -/
def IS2 : Set Sentence := RCA ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+3) k, Bdd θ ∧ χ = indAx θ.all.ex}

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_leaB : Tru 𝔐 leaSent ↔ LeaB 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [leaBX, sat_allS, sat_all, sat_ex, sat_imp, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_leastB (is_v _) (is_v _), ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
theorem tru_cmpB : Tru 𝔐 cmpSent ↔ CmpB 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [cmpBX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_ball, sat_mem, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), sat_leastB (is_v _) (is_v _), sat_lexS (is_v _), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB; obtain ⟨F, hF, h⟩ := H _ _ w B hB; exact ⟨⟨F, hF⟩, h⟩
theorem tru_mul : Tru 𝔐 mulSent ↔ ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ G, ∃ g : IsFun G, MulF D L g.val := by
  refine (tru_tr _).trans ?_
  simp only [mulX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_and, sat_wo, sat_fun, sat_tup (is_v _) (is_v _), ev_up, ev_v0, v1_eq, X0_val, X1_val]
  constructor
  · intro H D L w t
    obtain ⟨G, g, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w t
    exact ⟨G.1, g, (sat_mulF (V := cns G (cns ⟨L, w.graph⟩ (cns ⟨D, w.dom⟩ nil))) X2 X1 X0 g _).mp h⟩
  · intro H D L w t
    obtain ⟨G, g, h⟩ := H _ _ w t
    exact ⟨⟨G, g.mem⟩, g, (sat_mulF (V := cns ⟨G, g.mem⟩ (cns L (cns D nil))) X2 X1 X0 g _).mpr h⟩
theorem tru_isig : Tru 𝔐 isigSent ↔ ISig2 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [isigX, sat_allS, sat_all, sat_ex, sat_imp, sat_mem, ev_pair, ev_add, ev_zero, ev_one, ev_up, ev_v0, v2_eq, v1_eq, X0_val]
  constructor
  · intro H R hR
    have s : {t : 𝔐.N | R (fst t) (fst (snd t)) (snd (snd t))} ∈ 𝔐.sets := set0 (by bdd [hR.app3, Fn0.fst, Fn0.snd])
    simpa only [Set.mem_setOf_eq, fst_pair, snd_pair] using H ⟨_, s⟩
  · intro H X
    exact H (fun x y w => RCA0.pair x (RCA0.pair y w) ∈ X.1) (by have := X.2; bdd)
end

/-- **The models of `IS2`** are the models of RCA₀ with `ISig2`. -/
theorem is2_iff {𝔐 : Model.{u}} : Mod 𝔐 IS2 ↔ RCA0 𝔐 ∧ ISig2 𝔐 := by
  constructor
  · intro H
    refine ⟨rca_iff.mp fun φ h => H φ (.inl h), fun R hR => ?_⟩
    have r : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => (fun _ x y z => R x y z : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop) (v 0) (v 1) (v 2) (v 3) :=
      hR.subst (σ := fun i v => (![v 1, v 2, v 3] : Fin 3 → 𝔐.N) i) fun i => by fin_cases i <;> exact .var _
    -- the first variable of the relation is not used; it becomes a parameter with the value 0
    obtain ⟨m, k, θ, hθ, p, V, e⟩ := isF_four (R := fun _ x y z => R x y z) r
    have := (tru_ind _).mp (H _ (.inr ⟨m+1, k, θ, hθ, rfl⟩)) V (cns 0 p)
    simp only [sat_ex, sat_all] at this
    simpa only [← e 0] using this
  · rintro ⟨r, I⟩ φ (h | ⟨m, k, θ, hθ, rfl⟩)
    · exact rca_iff.mpr r φ h
    · refine (tru_ind _).mpr fun V p => ?_
      have s : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Sat θ (cns (v 2) (cns (v 1) (cns (v 0) p))) V :=
        (hθ.sig0 V).subst (σ := fun i v => (cns (v 2) (cns (v 1) (cns (v 0) p)) : Fin (m+3) → 𝔐.N) i) fun i =>
          Fin.cases (.var 2) (fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun i => .const _) i) i) i
      simpa only [sat_ex, sat_all] using I (fun x y z => Sat θ (cns z (cns y (cns x p))) V) s
/-- **IΣ⁰₂ is given by one sentence over RCA₀.** -/
theorem is2_isig {𝔐 : Model.{u}} : Mod 𝔐 IS2 ↔ Mod 𝔐 (RCA ∪ {isigSent}) := by
  rw [is2_iff, mod_union, mod_one, rca_iff]
  exact and_congr_right fun _ => tru_isig.symm

/-! ### Derivable -/

/-- **RCA₀ proves: BΣ⁰₂ iff, for ξ ↦ β + ξ with every β, every closed tuple has a least copy.** -/
theorem lea_prv : Prv RCA (collSent ⟺ leaSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_collS.trans (lea_iff.symm.trans tru_leaB.symm))
/-- **RCA₀ proves: IΣ⁰₂ iff, for ξ ↦ β + ξ with every β, one set compares the least copies of all closed tuples.** -/
theorem cmp_prv : Prv RCA (isigSent ⟺ cmpSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_isig.trans (cmp_iff.symm.trans tru_cmpB.symm))
/-- **RCA₀ proves: ACA₀ iff over every infinite well-order the map ω·ξ exists on the names.** -/
theorem mul_prv : Prv RCA (rangeSent ⟺ mulSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_range.trans (ca_iff_mul.trans tru_mul.symm))

/-! The forms with the schemes. -/
theorem lea_prv_bs2 : Prv BS2 leaSent := bs2_prv.{0} fun _ _ h => tru_leaB.mpr (lea_iff.mpr h)
theorem bs2_prv_lea : ∀ φ ∈ BS2, Prv (RCA ∪ {leaSent}) φ := fun φ hφ => prv_iff.{0}.mpr fun 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact bs2_iff.mpr ⟨this, lea_iff.mp (tru_leaB.mp (mod_one.mp w))⟩ φ hφ
theorem isig_prv : Prv IS2 isigSent := prv_iff.{0}.mpr fun _ m => mod_one.mp (mod_union.mp (is2_isig.mp m)).2
theorem is2_prv_isig : ∀ φ ∈ IS2, Prv (RCA ∪ {isigSent}) φ := fun φ h => prv_iff.{0}.mpr fun _ m => is2_isig.mpr m φ h
theorem cmp_prv_is2 : Prv IS2 cmpSent := prv_iff.{0}.mpr fun _ m => by
  obtain ⟨_, h⟩ := is2_iff.mp m
  exact tru_cmpB.mpr (cmp_iff.mpr h)
theorem is2_prv_cmp : ∀ φ ∈ IS2, Prv (RCA ∪ {cmpSent}) φ := fun φ hφ => prv_iff.{0}.mpr fun 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact is2_iff.mpr ⟨this, cmp_iff.mp (tru_cmpB.mp (mod_one.mp w))⟩ φ hφ
theorem mul_prv_aca : Prv ACA mulSent := aca_prv.{0} fun _ _ h => tru_mul.mpr (ca_iff_mul.mp h)
theorem aca_prv_mul : ∀ φ ∈ ACA, Prv (RCA ∪ {mulSent}) φ := fun φ hφ => prv_iff.{0}.mpr fun 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact aca_iff.mpr ⟨this, ca_iff_mul.mpr (tru_mul.mp (mod_one.mp w))⟩ φ hφ

#print axioms leastB_class
#print axioms lea_prv
#print axioms cmp_prv
#print axioms mul_prv
#print axioms is2_isig
#print axioms bs2_prv_lea
#print axioms is2_prv_cmp
#print axioms aca_prv_mul
end LogicUnity.CrossRepo.WeakBase.Syn
