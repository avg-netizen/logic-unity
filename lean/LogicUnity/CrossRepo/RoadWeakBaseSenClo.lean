import LogicUnity.CrossRepo.RoadWeakBaseDrvRca
import LogicUnity.CrossRepo.RoadWeakBaseNamSbd

/-!
# WEAK BASE: the rest of the level of closed sets as sentences, derivable in RCA₀

`levelSent` (`RoadWeakBaseSynLevel`) leaves out some theorems that hold in every model of RCA₀. Here they are sentences, too, on names over linear orders (D', L):

* `closedX`, the representation theorem: the entries of an increasing tuple of names are closed iff the tuple is a copy of a datum (`rep_names`);
* `hullX`: every finite sequence of names lies in a copy of a datum all of whose seeds occur in the given names (`hull`);
* `sameX`: two copies, over any two orders, belong to the same datum iff their relations agree at each place (`iso_names`);
* `setX`: a finite set of names is a copy in at most one way (`uniq_names`);
* `occsX`: the data that occur along an order form a set (`occ_set`);
* `goodX`: every datum with a copy has a least copy iff the order is good: for each m with an increasing m-tuple there is a least one (`good_iff_least`);
* `shiftX`: the increasing function of a shift is determined by the shift (`shift_uniq`);
* `fewX`: for each n the data with n places are bounded (`few`, new).

**`full_prv`**: `RCA` derives `fullSent`, the conjunction of these eight and `levelSent`.

Contained in `wholeSent` of `RoadWeakBaseClrSen`: copies with given seeds, minimal copies of patterns that are not closed, the order of the names. Proved in every model, but not contained here: a copy with given seeds (`closed_of_ax`), one function to all least copies along ω (`can_fun`), patterns without a least copy along ω (`no_least_all`). Points of iterates do not occur. Programs appear only as sets of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

section
variable {n k : ℕ}
/-- The entries of c below m are closed, as `Closed` says. -/
def fClosed (m c : XTm n) : Fml XTm n k :=
  .bex m (.fst (xent (up c) v0) ≐ 0) ⋏ .bex m (fOne (xent (up c) v0)) ⋏
  .ball m (.ball (.fst (xent (up c) v0)) (.fst (xent (up2 c) v1) ≐ v0 + 1 ⟹
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ v1 ⋏ .ball v1 (xent (xent (up4 c) v1) v0 ≐ xent (xent (up4 c) v3) v0)) ⋏
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ 1 ⋏ xent (xent (up3 c) v0) 0 ≐ xent (xent (up3 c) v2) v1))) ⋏
  .ball m (.fst (xent (up c) v0) ≐ 1 ⟹ .ball (.fst (.snd (xent (xent (up c) v0) 0))) (.fst (.snd (xent (xent (up2 c) v1) 0)) ≐ v0 + 1 ⟹
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ 1 ⋏ .fst (xent (xent (up3 c) v0) 0) ≐ .fst (xent (xent (up3 c) v2) 0) ⋏ .fst (.snd (xent (xent (up3 c) v0) 0)) ≐ v1 ⋏
      .ball v1 (xent (.snd (xent (xent (up4 c) v1) 0)) v0 ≐ xent (.snd (xent (xent (up4 c) v3) 0)) v0)) ⋏
    .bex (up2 m) (fMrk (xent (.snd (xent (xent (up3 c) v2) 0)) v1) (xent (up3 c) v0))))
/-- x is the name of the seed s. -/
def fSeedAt (s x : XTm n) : Fml XTm n k := .fst x ≐ 1 ⋏ .fst (xent x 0) ≐ s + 1 ⋏ .fst (.snd (xent x 0)) ≐ 0
/-- e is the least increasing m-tuple of (D, L), at each place. -/
def fLeaT (D L : Cl k) (m e : XTm n) : Fml XTm n k := fTup D L m e ⋏ .all (fTup D L (up m) v0 ⟹ .ball (up m) ∼(fLess L (xent v1 v0) (xent (up2 e) v0)))
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}
theorem sat_closed (m c : XTm n) (v : Fin n → 𝔐.N) : Sat (fClosed m c) v V ↔ Closed (ev m v) (ev c v) := by
  simp only [fClosed, sat_and, sat_ball, sat_bex, sat_imp, sat_eq, sat_one, sat_mrk, ev_fst, ev_snd, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, ev_zero, ev_one, ev_add]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
theorem sat_seedAt (s x : XTm n) (v : Fin n → 𝔐.N) : Sat (fSeedAt s x) v V ↔ SeedAt (ev s v) (ev x v) := by
  simp only [fSeedAt, sat_and, sat_eq, ev_fst, ev_snd, ev_ent, ev_zero, ev_one, ev_add]; rfl
theorem sat_leaT {D L : Cl k} {A S : Set 𝔐.N} (hD : Is V D A) (h : Is V L S) (m e : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeaT D L m e) v V ↔ LeastTup A S (ev m v) (ev e v) := by
  simp only [fLeaT, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_tup hD h, is_less h, ev_ent, ev_up, ev_v0, v1_eq]; rfl
end

/-! ### The sentences -/

/-- "For all D', L with L a linear order on D' and each increasing tuple y of names over (D', L): the entries of y are closed iff y is a copy of a datum." -/
def closedX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (fTup (fNmD (vCl X1) (vCl X0)) (fNmL (vCl X0)) (.fst v0) v0 ⟹
  (fClosed (.fst v0) v0 ⟺ .ex (fAxD v0 ⋏ fCopD (vCl X1) (vCl X0) v0 v1)))))
/-- "Each finite sequence y of names has a copy c of a datum such that every entry of y is an entry of c, and every seed in c occurs in an entry of y." -/
def hullX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.ball (.fst v0) (fNmD (vCl X1) (vCl X0) (xent v1 v0)) ⟹
  .ex (.ex (fAxD v1 ⋏ fCopD (vCl X1) (vCl X0) v1 v0 ⋏ .ball (.fst v2) (.bex (.fst v2) (xent v2 v0 ≐ xent v4 v1)) ⋏
    .ball (.fst v1) (.all (fSeedAt v0 (xent v2 v1) ⟹ .bex (.fst v4) (.bex (.fst (xent v5 v0)) (.fst (xent (xent (up v5) v1) v0) ≐ v2 + 1)))))))))
/-- "A copy x of D over (D₁, L₁) and a copy y of E over (D₂, L₂): D = E iff the lengths are the same and the seven relations agree at all places." -/
def sameX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fLin X3 X2 ⟹ fLin X1 X0 ⟹ .all (.all (.all (.all (fAxD v3 ⟹ fAxD v2 ⟹ fCopD (vCl X3) (vCl X2) v3 v1 ⟹ fCopD (vCl X1) (vCl X0) v2 v0 ⟹
  (v3 ≐ v2 ⟺ .fst v3 ≐ .fst v2 ⋏ fAgree (bRel (vCl X2)) (bRel (vCl X0)) (.fst v3) v1 v0)))))))))
/-- "Copies x of D and y of E with the same set of entries are equal, and D = E." -/
def setX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (.all (.all (fAxD v3 ⟹ fAxD v2 ⟹ fCopD (vCl X1) (vCl X0) v3 v1 ⟹ fCopD (vCl X1) (vCl X0) v2 v0 ⟹
  .all (.bex (.fst v4) (xent v3 v0 ≐ v1) ⟺ .bex (.fst v3) (xent v2 v0 ≐ v1)) ⟹ v3 ≐ v2 ⋏ v1 ≐ v0))))))
/-- "Along each linear order there is a set that contains exactly the data with a copy." -/
def occsX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .exS (.all (v0 ε X0 ⟺ fAxD v0 ⋏ .ex (fCopD (vCl X2) (vCl X1) v1 v0)))))
/-- "Along a linear order every datum with a copy has a least copy iff for all m: if there is an increasing m-tuple, there is a least one." -/
def goodX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ (.all (fAxD v0 ⟹ .ex (fCopD (vCl X1) (vCl X0) v1 v0) ⟹ .ex (fLeaD (vCl X1) (vCl X0) v1 v0)) ⟺
  .all (.all (fTup (vCl X1) (vCl X0) v1 v0 ⟹ .ex (fLeaT (vCl X1) (vCl X0) v2 v0))))))
/-- "If G is the shift by F and the shift by F' on the names over (D, L), then F and F' agree on D." -/
def shiftX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (.allS (fFun X2 ⟹ fFun X1 ⟹ fFun X0 ⟹
  .all (.all (fNmD (vCl X4) (vCl X3) v1 ⟹ xpair v1 v0 ε X2 ⟹ fShf X4 X1 v1 v0 ⋏ fShf X4 X0 v1 v0)) ⟹ .all (.all (v1 ε X4 ⟹ (xpair v1 v0 ε X1 ⟺ xpair v1 v0 ε X0))))))))
/-- "For each n there is a bound for the data with n places." -/
def fewX : Fml XTm 0 0 := .all (.ex (.all (fAxD v0 ⟹ .fst v0 ≐ v2 ⟹ v0 ≺ v1)))

/-! ### They are true in every model of RCA₀ -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **There are finitely many data of each size**: a bound, also for nonstandard n. -/
theorem few (n : 𝔐.N) : ∃ b, ∀ D, AxD D → fst D = n → D < b := by
  obtain ⟨w, hw⟩ := cert_ex (1 + 1 : 𝔐.N) (tri n n n + 1)
  refine ⟨mkD n w w w w w w w + 1, fun D A e => ?_⟩
  obtain ⟨-, h, ⟨c1, c2, c3, c4, c5, c6, c7⟩, -⟩ := A.1
  have bd {s : 𝔐.N} (c : Chr (fst D) s) : s ≤ w := by
    rw [e] at c
    refine (hw.bd c.1 c.2.1.le fun i hi => ?_).le
    rcases c.2.2 i hi with q | ⟨q, -⟩
    · rw [q]; exact (zero_lt_one').trans (lt_succ_self _)
    · rw [q]; exact lt_succ_self _
  rw [h, e]
  exact (RCA0.lt_succ_le _ _).mpr (pair_mono le_rfl (pair_mono (bd c1) (pair_mono (bd c2) (pair_mono (bd c3) (pair_mono (bd c4) (pair_mono (bd c5) (pair_mono (bd c6) (bd c7))))))))

theorem tru_closed : Sat closedX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ y, Tup (NmD D' L) (NmL L) (len y) y → (Closed (len y) y ↔ ∃ D, AxD D ∧ CopD D' L D y) := by
  simp only [closedX, sat_allS, sat_all, sat_ex, sat_and, sat_iff, sat_imp, sat_lin, sat_axD, sat_closed, sat_copD (is_v _) (is_v _), sat_tup (is_nmD (is_v _) (is_v _)) (is_nmL (is_v _)), ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_hull : Sat hullX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ y, (∀ q, q < len y → ent y q ∈ NmD D' L) → ∃ D c, AxD D ∧ CopD D' L D c ∧ (∀ q, q < len y → ∃ p, p < fst D ∧ ent c p = ent y q) ∧
    ∀ p, p < fst D → ∀ s, SeedAt s (ent c p) → ∃ q, q < len y ∧ ∃ i, i < len (ent y q) ∧ fst (ent (ent y q) i) = s + 1 := by
  simp only [hullX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_ball, sat_bex, sat_eq, sat_lin, sat_axD, sat_seedAt, sat_copD (is_v _) (is_v _), is_nmD (is_v _) (is_v _) _ _, ev_fst, ev_ent, ev_add, ev_one, ev_up, ev_v0, v1_eq, v2_eq, v4_eq, v5_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_same : Sat sameX (nil (α := 𝔐.N)) nil ↔ ∀ D₁ L₁ D₂ L₂ : Set 𝔐.N, Lin D₁ L₁ → Lin D₂ L₂ → ∀ D E x y, AxD D → AxD E → CopD D₁ L₁ D x → CopD D₂ L₂ E y → (D = E ↔ fst D = fst E ∧ Same L₁ L₂ (fst D) x y) := by
  simp only [sameX, sat_allS, sat_all, sat_imp, sat_iff, sat_and, sat_eq, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), sat_agree (isR_rel (is_v _)) (isR_rel (is_v _)), same_iff, ev_fst, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val, X3_val]
  exact ⟨fun H D₁ L₁ D₂ L₂ l₁ l₂ => H ⟨D₁, l₁.dom⟩ ⟨L₁, l₁.graph⟩ ⟨D₂, l₂.dom⟩ ⟨L₂, l₂.graph⟩ l₁ l₂, fun H D₁ L₁ D₂ L₂ => H _ _ _ _⟩
theorem tru_set : Sat setX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ D E x y, AxD D → AxD E → CopD D' L D x → CopD D' L E y → (∀ z, (∃ i, i < fst D ∧ ent x i = z) ↔ ∃ i, i < fst E ∧ ent y i = z) → D = E ∧ x = y := by
  simp only [setX, sat_allS, sat_all, sat_imp, sat_iff, sat_and, sat_bex, sat_eq, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_occs : Sat occsX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → {D | AxD D ∧ ∃ c, CopD D' L D c} ∈ 𝔐.sets := by
  simp only [occsX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_mem, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D' L l; obtain ⟨O, h⟩ := H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l; exact (Set.ext h : O.1 = _) ▸ O.2
  · intro H D' L l; exact ⟨⟨_, H _ _ l⟩, fun _ => Iff.rfl⟩
theorem tru_good : Sat goodX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ((∀ D, AxD D → (∃ c, CopD D' L D c) → ∃ d, LeaD D' L D d) ↔ GoodO D' L) := by
  simp only [goodX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), sat_leaD (is_v _) (is_v _), sat_tup (is_v _) (is_v _), sat_leaT (is_v _) (is_v _), ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_shift : Sat shiftX (nil (α := 𝔐.N)) nil ↔ ∀ D L : 𝔐.sets, ∀ G F F' : Set 𝔐.N, ∀ (g : IsFun G) (σ : IsFun F) (σ' : IsFun F'),
    (∀ x, x ∈ NmD D.1 L.1 → Shf D.1 σ x (g.val x) ∧ Shf D.1 σ' x (g.val x)) → ∀ s, s ∈ D.1 → σ.val s = σ'.val s := by
  simp only [shiftX, sat_allS, sat_imp, sat_fun, X0_val, X1_val, X2_val]
  have key (D L G F F' : 𝔐.sets) (g : IsFun G.1) (σ : IsFun F.1) (σ' : IsFun F'.1) :
      (Sat (n := 0) (.all (.all (fNmD (vCl X4) (vCl X3) v1 ⟹ xpair v1 v0 ε X2 ⟹ fShf X4 X1 v1 v0 ⋏ fShf X4 X0 v1 v0)) : Fml XTm 0 5) nil (cns F' (cns F (cns G (cns L (cns D nil))))) ↔
        ∀ x, x ∈ NmD D.1 L.1 → Shf D.1 σ x (g.val x) ∧ Shf D.1 σ' x (g.val x)) ∧
      (Sat (n := 0) (.all (.all (v1 ε X4 ⟹ (xpair v1 v0 ε X1 ⟺ xpair v1 v0 ε X0))) : Fml XTm 0 5) nil (cns F' (cns F (cns G (cns L (cns D nil))))) ↔ ∀ s, s ∈ D.1 → σ.val s = σ'.val s) := by
    simp only [sat_all, sat_imp, sat_and, sat_iff, sat_mem, is_nmD (is_v _) (is_v _) _ _, ev_pair, ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val, X3_val, X4_val]
    constructor
    · constructor
      · intro h x hx
        have := h x (g.val x) hx (g.pair_val x)
        exact ⟨(sat_shf (V := cns F' (cns F (cns G (cns L (cns D nil))))) X4 X1 σ _ _ _).mp this.1, (sat_shf (V := cns F' (cns F (cns G (cns L (cns D nil))))) X4 X0 σ' _ _ _).mp this.2⟩
      · intro h x y hx hy
        obtain rfl := g.val_eq.mpr hy
        exact ⟨(sat_shf (V := cns F' (cns F (cns G (cns L (cns D nil))))) X4 X1 σ _ _ _).mpr (h x hx).1, (sat_shf (V := cns F' (cns F (cns G (cns L (cns D nil))))) X4 X0 σ' _ _ _).mpr (h x hx).2⟩
    · constructor
      · intro h s hs; exact (σ'.val_eq.mpr ((h s _ hs).mp (σ.pair_val s))).symm
      · intro h s u hs; rw [← σ.val_eq, ← σ'.val_eq, h s hs]
  constructor
  · intro H D L G F F' g σ σ' h
    exact (key D L ⟨G, g.mem⟩ ⟨F, σ.mem⟩ ⟨F', σ'.mem⟩ g σ σ').2.mp (H D L ⟨G, g.mem⟩ ⟨F, σ.mem⟩ ⟨F', σ'.mem⟩ g σ σ' ((key D L ⟨G, g.mem⟩ ⟨F, σ.mem⟩ ⟨F', σ'.mem⟩ g σ σ').1.mpr h))
  · intro H D L G F F' g σ σ' h
    exact (key D L G F F' g σ σ').2.mpr (H D L _ _ _ g σ σ' ((key D L G F F' g σ σ').1.mp h))
theorem tru_few : Sat fewX (nil (α := 𝔐.N)) nil ↔ ∀ n : 𝔐.N, ∃ b, ∀ D, AxD D → fst D = n → D < b := by
  simp only [fewX, sat_all, sat_ex, sat_imp, sat_eq, sat_lt, sat_axD, ev_fst, ev_up, ev_v0, v1_eq, v2_eq]
end

/-! ### Derivable -/

/-- **RCA₀ proves the representation theorem for closed sets of names.** -/
theorem closed_prv : Prv RCA (tr closedX) := rca_prv_tr.{0} fun _ _ => tru_closed.mpr fun _ _ l _ T => rep_names l T
theorem hull_prv : Prv RCA (tr hullX) := rca_prv_tr.{0} fun _ _ => tru_hull.mpr fun D' L l y hy => by
  obtain ⟨z, h1, h2, h3⟩ := hull l hy
  obtain ⟨D, ⟨A, hc⟩, -⟩ := ax_of_closed l h1
  have e := hc.1.len
  exact ⟨D, z, A, hc, fun q hq => by have := h2 q hq; rwa [e] at this, fun p hp s h => h3 p s (e.symm ▸ hp) h⟩
theorem same_prv : Prv RCA (tr sameX) := rca_prv_tr.{0} fun _ _ => tru_same.mpr fun _ _ _ _ _ _ _ _ _ _ A B h k => iso_names A.1 B.1 h k
theorem set_prv : Prv RCA (tr setX) := rca_prv_tr.{0} fun _ _ => tru_set.mpr fun _ _ l _ _ _ _ A B h k e => uniq_names l A.1 B.1 h k e
theorem occs_prv : Prv RCA (tr occsX) := rca_prv_tr.{0} fun _ _ => tru_occs.mpr fun _ _ l => More.occ_set l
theorem good_prv : Prv RCA (tr goodX) := rca_prv_tr.{0} fun _ _ => tru_good.mpr fun _ _ l => good_iff_least l
theorem shift_prv : Prv RCA (tr shiftX) := rca_prv_tr.{0} fun _ _ => tru_shift.mpr fun _ _ _ _ _ _ _ _ h s hs => shift_uniq (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) s hs
theorem few_prv : Prv RCA (tr fewX) := rca_prv_tr.{0} fun _ _ => tru_few.mpr few

/-- **The level of closed sets, for names, as one sentence**: fifteen parts. -/
def fullX : Fml XTm 0 0 := levelX ⋏ closedX ⋏ hullX ⋏ sameX ⋏ setX ⋏ occsX ⋏ goodX ⋏ shiftX ⋏ fewX
def fullSent : Sentence := tr fullX
/-- **RCA₀ proves the level of closed sets**, for names: all theorems on it that are listed at the head of this module and of `RoadWeakBaseSynLevel`. -/
theorem full_prv : Prv RCA fullSent :=
  .map₂ .andI level_prv (.map₂ .andI closed_prv (.map₂ .andI hull_prv (.map₂ .andI same_prv (.map₂ .andI set_prv (.map₂ .andI occs_prv (.map₂ .andI good_prv (.map₂ .andI shift_prv few_prv)))))))

end LogicUnity.CrossRepo.WeakBase.Syn
