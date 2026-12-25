import RoadWeakBaseClrAny
import RoadWeakBaseClrSee
import RoadWeakBaseClrOrd
import LogicUnity.CrossRepo.RoadWeakBaseSenClo

/-!
# WEAK BASE: given seeds, patterns that are not closed, and the order of the names, as one sentence derivable in RCA₀

The parts, each with a theorem `tru_…` that says what it means in a model:

* `seedX`: for a datum D with the list e of its seed places and an increasing tuple t of elements of a linear order, there is a least copy of D with the seeds t;
* `lowX`: along every well-order, below every copy of a pattern, closed or not, there is a minimal copy;
* `omX`: along ω one function gives a minimal copy of every pattern that has a copy;
* `zeroX`, `succX`, `initX`, `limX`: the order of the names over X, for X empty, X with a greatest element, and the initial parts of X;
* `anyX`, `any1X`, `minFunX`, each equivalent to `rangeX` (ACA₀): every nonempty set of copies of a pattern has a minimal element; the same for the patterns with one place; one function to minimal copies along each well-order.

**`rest_prv`**: `RCA` derives `restSent`, the conjunction. **`whole_prv`**: `RCA` derives `wholeSent`, the conjunction of `fullSent` and these parts.

Not contained: points of iterates; that one place is enough for one named pattern (`one_iff`) is proved in the models only.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-! ### Formulas -/

section
variable {n k : ℕ}
/-- e is the increasing list of the seed places of D, and m is its length. -/
def fSdL (D m e : XTm n) : Fml XTm n k :=
  fTup fUniv fNLt m e ⋏ .ball (.fst D + e + 1) (.bex (up m) (xent (up2 e) v0 ≐ v1) ⟺ v0 ≺ .fst (up D) ⋏ bDat.C (up D) v0 ⋏ bDat.I (up D) v0 ⋏ ∼(v0 ≐ 1))
/-- c is a copy of D with the seeds t at the places e. -/
def fSdC (D' L : Cl k) (D m e t c : XTm n) : Fml XTm n k := fCopD D' L D c ⋏ .ball m (fSeedAt (xent (up t) v0) (xent (up c) (xent (up e) v0)))
/-- c is a minimal copy of D. -/
def fMinD (D' L : Cl k) (D c : XTm n) : Fml XTm n k :=
  fCopD D' L D c ⋏ .all (fCopD D' L (up D) v0 ⟹ .ball (.fst (up D)) ∼(fLess (fNmL L) (xent (up2 c) v0) (xent v1 v0)) ⟹ v0 ≐ up c)
def fEmp : Cl k := fun t => ∼(t ≐ t)
def fPrD (D E : Cl k) : Cl k := fun p => p ≐ xpair (.fst p) (.snd p) ⋏ D (.fst p) ⋏ E (.snd p)
def fPrL (L M : Cl k) : Cl k := fRel fun p q => fLess L (.fst p) (.fst q) ⋎ (.fst p ≐ .fst q ⋏ fLess M (.snd p) (.snd q))
/-- F is an isomorphism of (D, L) onto (E, M). -/
def fIso (D L E M : Cl k) (F : Fin k) : Fml XTm n k :=
  fFun F ⋏ .all (.all (D v1 ⟹ xpair v1 v0 ε F ⟹ E v0)) ⋏ .all (E v0 ⟹ .ex (D v0 ⋏ xpair v0 v1 ε F)) ⋏
  .all (.all (.all (.all (D v3 ⟹ D v2 ⟹ xpair v3 v1 ε F ⟹ xpair v2 v0 ε F ⟹ (fLess L v3 v2 ⟺ fLess M v1 v0)))))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}
theorem sat_sdL (D m e : XTm n) (v : Fin n → 𝔐.N) : Sat (fSdL D m e) v V ↔ SdL (ev D v) (ev m v) (ev e v) := by
  simp only [fSdL, sat_and, sat_iff, sat_not, sat_ball, sat_bex, sat_tup is_univ is_nlt, sat_eq, sat_lt, isR_dat.C, isR_dat.I, ev_add, ev_one, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_sdC {D' L : Cl k} {A S : Set 𝔐.N} (hD : Is V D' A) (h : Is V L S) (D m e t c : XTm n) (v : Fin n → 𝔐.N) : Sat (fSdC D' L D m e t c) v V ↔ SdC A S (ev D v) (ev m v) (ev e v) (ev t v) (ev c v) := by
  simp only [fSdC, sat_and, sat_ball, sat_copD hD h, sat_seedAt, ev_ent, ev_up, ev_v0]; rfl
theorem sat_minD {D' L : Cl k} {A S : Set 𝔐.N} (hD : Is V D' A) (h : Is V L S) (D c : XTm n) (v : Fin n → 𝔐.N) : Sat (fMinD D' L D c) v V ↔ MinD A S (ev D v) (ev c v) := by
  simp only [fMinD, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_eq, sat_copD hD h, is_less (is_nmL h), ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem is_emp : Is V fEmp (∅ : Set 𝔐.N) := fun _ _ => ⟨fun h => (sat_not.mp h (sat_eq.mpr rfl)).elim, fun h => (no_seed _ h).elim⟩
theorem is_prD {D E : Cl k} {A B : Set 𝔐.N} (hD : Is V D A) (hE : Is V E B) : Is V (fPrD D E) (PrD A B) := fun p v => by
  simp only [fPrD, sat_and, sat_eq, ev_pair, ev_fst, ev_snd, hD _ _, hE _ _]; rfl
theorem is_prL {L M : Cl k} {S T : Set 𝔐.N} (h : Is V L S) (h' : Is V M T) : Is V (fPrL L M) (PrL S T) := is_rel fun p q v => by
  simp only [sat_or, sat_and, sat_eq, is_less h, is_less h', ev_fst, ev_snd]
theorem sat_iso {D L E M : Cl k} {A S B T : Set 𝔐.N} (hD : Is V D A) (hL : Is V L S) (hE : Is V E B) (hM : Is V M T) (F : Fin k) (v : Fin n → 𝔐.N) : Sat (fIso D L E M F) v V ↔ Iso A S B T (V F).1 := by
  simp only [fIso, sat_and, sat_all, sat_ex, sat_imp, sat_iff, sat_fun, sat_mem, hD _ _, hE _ _, is_less hL, is_less hM, ev_pair, ev_up, ev_v0, v1_eq, v2_eq, v3_eq]
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, fun x hx => h1 x _ hx (f.pair_val x), fun y hy => by obtain ⟨x, hx, e⟩ := h2 y hy; exact ⟨x, hx, f.val_eq.mpr e⟩, fun x hx y hy => h3 x y _ _ hx hy (f.pair_val x) (f.pair_val y)⟩
  · rintro ⟨f, h1, h2, h3⟩
    refine ⟨f, fun x y hx e => f.val_eq.mpr e ▸ h1 x hx, fun y hy => ?_, fun x x' y y' hx hx' e e' => ?_⟩
    · obtain ⟨x, hx, e⟩ := h2 y hy; exact ⟨x, hx, f.val_eq.mp e⟩
    · rw [← f.val_eq.mpr e, ← f.val_eq.mpr e']; exact h3 x hx x' hx'
end

/-! ### The sentences -/

/-- "For all linear orders (D', L), data D, m, e, t: if e is the list of the m seed places of D and t is an increasing m-tuple of (D', L), then there is a copy c of D with the seeds t such that no copy with these seeds is below c at any place." -/
def seedX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (.all (.all (fAxD v3 ⟹ fSdL v3 v2 v1 ⟹ fTup (vCl X1) (vCl X0) v2 v0 ⟹
  .ex (fSdC (vCl X1) (vCl X0) v4 v3 v2 v1 v0 ⋏ .all (fSdC (vCl X1) (vCl X0) v5 v4 v3 v2 v0 ⟹ .ball (.fst v5) ∼(fLess (fNmL (vCl X0)) (xent v1 v0) (xent v2 v0))))))))))
/-- "For all well-orders (D', L), each D with at least one place and each copy c of D there is a minimal copy that is at no place above c." -/
def lowX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (.all (0 ≺ .fst v1 ⟹ fCopD (vCl X1) (vCl X0) v1 v0 ⟹
  .ex (fMinD (vCl X1) (vCl X0) v2 v0 ⋏ .ball (.fst v2) ∼(fLess (fNmL (vCl X0)) (xent v2 v0) (xent v1 v0)))))))
/-- "There is a function F such that for each D with at least one place and a copy along ω, F(D) is a minimal copy of D along ω." -/
def omX : Fml XTm 0 0 := .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ .ex (fCopD fUniv fNLt v2 v0) ⟹ fMinD fUniv fNLt v1 v0)))
/-- "The names without seeds are isomorphic to ω^(ω^ω)", the sequences of sequences of numbers. -/
def zeroX : Fml XTm 0 0 := .allS (.exS (fIso (fNmD fEmp (vCl X1)) (fNmL (vCl X1)) (fPw (fPw fUniv fNLt) (fLexL fNLt)) (fLexL (fLexL fNLt)) X0))
/-- "If z is the greatest element of the linear order (D, L), and D₀ is D without z, then the names over (D, L) are isomorphic to the product of the names without seeds and the names over (D₀, L), ordered by the first place first." -/
def succX : Fml XTm 0 0 := .allS (.allS (.allS (fLin X2 X1 ⟹ .all (v0 ε X2 ⟹ .all (v0 ε X2 ⟹ ∼(xpair v1 v0 ε X1)) ⟹ .all (v0 ε X0 ⟺ v0 ε X2 ⋏ ∼(v0 ≐ v1)) ⟹
  .exS (fIso (fNmD (vCl X3) (vCl X2)) (fNmL (vCl X2)) (fPrD (fNmD fEmp (vCl X2)) (fNmD (vCl X1) (vCl X2))) (fPrL (fNmL (vCl X2)) (fNmL (vCl X2))) X0)))))
/-- "If D₀ consists of the elements of D below s, then every name over (D, L) that is below a name over (D₀, L) is a name over (D₀, L)." -/
def initX : Fml XTm 0 0 := .allS (.allS (.allS (fLin X2 X1 ⟹ .all (v0 ε X2 ⟹ .all (v0 ε X0 ⟺ v0 ε X2 ⋏ xpair v0 v1 ε X1) ⟹
  .all (.all (fNmD (vCl X0) (vCl X1) v1 ⟹ fNmD (vCl X2) (vCl X1) v0 ⟹ fLess (fNmL (vCl X1)) v0 v1 ⟹ fNmD (vCl X0) (vCl X1) v0))))))
/-- "If (D, L) is not empty and has no greatest element, then every name over (D, L) is for some s in D a name over the elements below s." -/
def limX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (v0 ε X1 ⟹ .ex (v0 ε X1 ⋏ xpair v1 v0 ε X0)) ⟹ .ex (v0 ε X1) ⟹
  .all (fNmD (vCl X1) (vCl X0) v0 ⟹ .ex (v0 ε X1 ⋏ .allS (.all (v0 ε X0 ⟺ v0 ε X2 ⋏ xpair v0 v1 ε X1) ⟹ fNmD (vCl X0) (vCl X1) v1)))))
/-- "For all well-orders (D', L), all D, and each set C of copies of D that has an element, C has an element c such that every element of C that is nowhere above c is equal to c." -/
def anyX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (.allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopD (vCl X2) (vCl X1) v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLess (fNmL (vCl X1)) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1))))))
/-- The same for the D with one place. -/
def any1X : Fml XTm 0 0 := .all (.fst v0 ≐ 1 ⟹ .allS (.allS (fWO X1 X0 ⟹ .allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopD (vCl X2) (vCl X1) v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLess (fNmL (vCl X1)) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1))))))
/-- "For all well-orders (D', L) there is a function F such that for each D with at least one place and a copy, F(D) is a minimal copy of D." -/
def minFunX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (fFun X0 ⋏ .all (.all (xpair v1 v0 ε X0 ⟹ 0 ≺ .fst v1 ⟹ .ex (fCopD (vCl X2) (vCl X1) v2 v0) ⟹ fMinD (vCl X2) (vCl X1) v1 v0)))))

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem tru_seed : Sat seedX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ D m e t, AxD D → SdL D m e → Tup D' L m t →
    ∃ c, SdC D' L D m e t c ∧ ∀ c', SdC D' L D m e t c' → ∀ p, p < fst D → ¬ Less (NmL L) (ent c' p) (ent c p) := by
  simp only [seedX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_lin, sat_axD, sat_sdL, sat_tup (is_v _) (is_v _), sat_sdC (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_low : Sat lowX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, WO D' L → ∀ D c, 0 < fst D → CopD D' L D c → ∃ d, MinD D' L D d ∧ ∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent d p) := by
  simp only [lowX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_lt, sat_wo, sat_copD (is_v _) (is_v _), sat_minD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_zero, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D' L w => H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w, fun H D' L w => H _ _ w⟩
theorem tru_om : Sat omX (nil (α := 𝔐.N)) nil ↔ ∃ F, ∃ f : IsFun (𝔐 := 𝔐) F, ∀ D, 0 < fst D → (∃ c, CopD Set.univ (NLt 𝔐) D c) → MinD Set.univ (NLt 𝔐) D (f.val D) := by
  simp only [omX, sat_exS, sat_all, sat_ex, sat_and, sat_imp, sat_lt, sat_fun, sat_mem, sat_copD is_univ is_nlt, sat_minD is_univ is_nlt, ev_pair, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, X0_val]
  exact ⟨fun ⟨F, f, h⟩ => ⟨F, f, fun D => h D _ (f.pair_val D)⟩, fun ⟨F, f, h⟩ => ⟨⟨F, f.mem⟩, f, fun D y e => f.val_eq.mpr e ▸ h D⟩⟩
omit [RCA0 𝔐] in
theorem iso_mem {D L E M F : Set 𝔐.N} (h : Iso D L E M F) : F ∈ 𝔐.sets := h.choose.mem
theorem tru_zero : Sat zeroX (nil (α := 𝔐.N)) nil ↔ ∀ L : 𝔐.sets, ∃ F, Iso (NmD ∅ L.1) (NmL L.1) (Pw (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐))) (LexL (LexL (NLt 𝔐))) F := by
  simp only [zeroX, sat_allS, sat_exS, sat_iso (is_nmD is_emp (is_v _)) (is_nmL (is_v _)) (is_pw (is_pw is_univ is_nlt) (is_lexL is_nlt)) (is_lexL (is_lexL is_nlt)), X0_val, X1_val]
  exact forall_congr' fun L => ⟨fun ⟨F, h⟩ => ⟨F.1, h⟩, fun ⟨F, h⟩ => ⟨⟨F, iso_mem h⟩, h⟩⟩
theorem tru_succ : Sat succX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → ∀ z, z ∈ D → (∀ x, x ∈ D → ¬ Less L z x) →
    ∃ F, Iso (NmD D L) (NmL L) (PrD (NmD ∅ L) (NmD {a | a ∈ D ∧ ¬ a = z} L)) (PrL (NmL L) (NmL L)) F := by
  simp only [succX, sat_allS, sat_exS, sat_all, sat_and, sat_imp, sat_iff, sat_not, sat_eq, sat_mem, sat_lin, ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val, X3_val,
    sat_iso (is_nmD (is_v _) (is_v _)) (is_nmL (is_v _)) (is_prD (is_nmD is_emp (is_v _)) (is_nmD (is_v _) (is_v _))) (is_prL (is_nmL (is_v _)) (is_nmL (is_v _)))]
  constructor
  · intro H D L l z hz top
    have m : ({a | a ∈ D ∧ ¬ a = z} : Set 𝔐.N) ∈ 𝔐.sets := set0 (by bdd [Fn0.memF l.dom])
    obtain ⟨F, h⟩ := H ⟨D, l.dom⟩ ⟨L, l.graph⟩ ⟨_, m⟩ l z hz top fun _ => Iff.rfl
    exact ⟨F.1, h⟩
  · intro H D L D0 l z hz top e
    obtain ⟨F, h⟩ := H D.1 L.1 l z hz top
    rw [← show D0.1 = {a | a ∈ D.1 ∧ ¬ a = z} from Set.ext e] at h
    exact ⟨⟨F, iso_mem h⟩, h⟩
theorem init_mem {D L : Set 𝔐.N} (l : Lin D L) (s : 𝔐.N) : ({a | a ∈ D ∧ Less L a s} : Set 𝔐.N) ∈ 𝔐.sets := set0 (by bdd [Fn0.memF l.dom, Fn0.less l.graph])
theorem tru_init : Sat initX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → ∀ s, s ∈ D → ∀ x y, x ∈ NmD {a | a ∈ D ∧ Less L a s} L → y ∈ NmD D L → Less (NmL L) y x → y ∈ NmD {a | a ∈ D ∧ Less L a s} L := by
  simp only [initX, sat_allS, sat_all, sat_and, sat_imp, sat_iff, sat_mem, sat_lin, is_nmD (is_v _) (is_v _) _ _, is_less (is_nmL (is_v _)), ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L l s hs; exact H ⟨D, l.dom⟩ ⟨L, l.graph⟩ ⟨_, init_mem l s⟩ l s hs fun _ => Iff.rfl
  · intro H D L D0 l s hs e
    rw [show D0.1 = {a | a ∈ D.1 ∧ Less L.1 a s} from Set.ext e]; exact H D.1 L.1 l s hs
theorem tru_lim : Sat limX (nil (α := 𝔐.N)) nil ↔ ∀ D L : Set 𝔐.N, Lin D L → (∀ x, x ∈ D → ∃ y, y ∈ D ∧ Less L x y) → (∃ x, x ∈ D) → ∀ x, x ∈ NmD D L → ∃ s, s ∈ D ∧ x ∈ NmD {a | a ∈ D ∧ Less L a s} L := by
  simp only [limX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_iff, sat_mem, sat_lin, is_nmD (is_v _) (is_v _) _ _, ev_pair, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L l no ne x hx
    obtain ⟨s, hs, h⟩ := H ⟨D, l.dom⟩ ⟨L, l.graph⟩ l no ne x hx
    exact ⟨s, hs, h ⟨_, init_mem l s⟩ fun _ => Iff.rfl⟩
  · intro H D L l no ne x hx
    obtain ⟨s, hs, h⟩ := H D.1 L.1 l no ne x hx
    refine ⟨s, hs, fun D0 e => ?_⟩
    rw [show D0.1 = {a | a ∈ D.1 ∧ Less L.1 a s} from Set.ext e]; exact h
theorem tru_any : Sat anyX (nil (α := 𝔐.N)) nil ↔ AnyMin 𝔐 := by
  simp only [anyX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_wo, sat_mem, sat_eq, sat_copD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v2_eq, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H D' L w D C hC => H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w D ⟨C, hC⟩, fun H D' L w D C => H _ _ w D C.1 C.2⟩
theorem tru_any1 : Sat any1X (nil (α := 𝔐.N)) nil ↔ ∀ P : 𝔐.N, fst P = 1 → OneMin 𝔐 P := by
  simp only [any1X, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_wo, sat_mem, sat_eq, sat_copD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_one, ev_fst, ev_ent, ev_up, ev_v0, v2_eq, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H P h D' L w C hC => H P h ⟨D', w.dom⟩ ⟨L, w.graph⟩ w ⟨C, hC⟩, fun H P h D' L w C => H P h _ _ w C.1 C.2⟩
theorem tru_minFun : Sat minFunX (nil (α := 𝔐.N)) nil ↔ MinFun 𝔐 := by
  simp only [minFunX, sat_allS, sat_exS, sat_all, sat_ex, sat_and, sat_imp, sat_lt, sat_wo, sat_fun, sat_mem, sat_copD (is_v _) (is_v _), sat_minD (is_v _) (is_v _), ev_pair, ev_zero, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w
    exact ⟨F.1, f, fun D => h D _ (f.pair_val D)⟩
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H _ _ w
    exact ⟨⟨F, f.mem⟩, f, fun D y e => f.val_eq.mpr e ▸ h D⟩
theorem tru_rng : Sat rangeX (nil (α := 𝔐.N)) nil ↔ SigmaCA 𝔐 := (tru_tr rangeX).symm.trans tru_range

/-- For all patterns with one place together: again ACA₀. -/
theorem any1_iff : (∀ P : 𝔐.N, fst P = 1 → OneMin 𝔐 P) ↔ SigmaCA 𝔐 := by
  refine ⟨fun H => ?_, fun A P _ D' L w => any_of_ca A D' L w P⟩
  obtain ⟨P, h, e⟩ := one_iff (𝔐 := 𝔐)
  exact e.mp (H P h.2.1)
end

/-! ### Derivable -/

/-- **RCA₀ proves: for given seeds there is a least copy.** -/
theorem seed_prv : Prv RCA (tr seedX) := rca_prv_tr.{0} fun _ _ => tru_seed.mpr fun _ _ l _ _ _ _ A he T => seed_least l A he T
/-- **RCA₀ proves: below every copy of a pattern, closed or not, there is a minimal one.** -/
theorem low_prv : Prv RCA (tr lowX) := rca_prv_tr.{0} fun _ _ => tru_low.mpr fun _ _ w _ _ n0 hc => min_ex w n0 hc
theorem om_prv : Prv RCA (tr omX) := rca_prv_tr.{0} fun _ _ => tru_om.mpr min_fun
theorem zero_prv : Prv RCA (tr zeroX) := rca_prv_tr.{0} fun _ _ => tru_zero.mpr fun L => ord_zero L.1
/-- **RCA₀ proves: N(X + 1) is isomorphic to N(X)·N(∅).** -/
theorem succ_prv : Prv RCA (tr succX) := rca_prv_tr.{0} fun _ _ => tru_succ.mpr fun _ _ l _ hz top => ord_succ l hz top
theorem init_prv : Prv RCA (tr initX) := rca_prv_tr.{0} fun _ _ => tru_init.mpr fun _ _ l _ hs _ _ hx hy h => ord_init l hs hx hy h
theorem lim_prv : Prv RCA (tr limX) := rca_prv_tr.{0} fun _ _ => tru_lim.mpr fun _ _ l no ne _ hx => ord_lim l no ne hx
/-- **RCA₀ proves: ACA₀ (as one sentence) iff every nonempty set of copies of a pattern has a minimal element.** -/
theorem any_prv : Prv RCA (tr (rangeX ⟺ anyX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (any_iff.symm.trans tru_any.symm))
theorem any1_prv : Prv RCA (tr (rangeX ⟺ any1X)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (any1_iff.symm.trans tru_any1.symm))
/-- **RCA₀ proves: ACA₀ (as one sentence) iff along every well-order one function gives minimal copies.** -/
theorem minFun_prv : Prv RCA (tr (rangeX ⟺ minFunX)) := rca_prv_tr.{0} fun _ _ => sat_iff.mpr (tru_rng.trans (minFun_iff.symm.trans tru_minFun.symm))

/-- The new parts as one sentence. -/
def restX : Fml XTm 0 0 := seedX ⋏ lowX ⋏ omX ⋏ zeroX ⋏ succX ⋏ initX ⋏ limX ⋏ (rangeX ⟺ anyX) ⋏ (rangeX ⟺ any1X) ⋏ (rangeX ⟺ minFunX)
def restSent : Sentence := tr restX
theorem rest_prv : Prv RCA restSent :=
  .map₂ .andI seed_prv (.map₂ .andI low_prv (.map₂ .andI om_prv (.map₂ .andI zero_prv (.map₂ .andI succ_prv (.map₂ .andI init_prv (.map₂ .andI lim_prv (.map₂ .andI any_prv (.map₂ .andI any1_prv minFun_prv))))))))
/-- **The level of closed sets and of the patterns with sums, for names, as one sentence.** -/
def wholeSent : Sentence := tr (fullX ⋏ restX)
theorem whole_prv : Prv RCA wholeSent := .map₂ .andI full_prv rest_prv

end LogicUnity.CrossRepo.WeakBase.Clr

#print axioms LogicUnity.CrossRepo.WeakBase.Clr.rest_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.whole_prv
