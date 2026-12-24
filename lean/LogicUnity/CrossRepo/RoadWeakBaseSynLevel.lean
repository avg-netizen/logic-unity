import LogicUnity.CrossRepo.RoadWeakBaseSynClos
import LogicUnity.CrossRepo.RoadWeakBaseCltGood

/-!
# WEAK BASE: the level of closed sets, for names, as one sentence that is true in every model of RCA₀

`levelSent` is the conjunction of seven sentences on names over linear orders (D', L):

* `repX`: every finite sequence of names lies in a closed set, given as a copy of a datum;
* `uniqX`: a tuple of names is a copy of at most one datum;
* `occX`: a datum with m seeds has a copy along an order iff the order has an increasing tuple of m elements;
* `leastX`: along a well-order each datum with a copy has a least copy;
* `cmpX`: there is one set, for all orders, that compares the points of least copies;
* `agreeX`: the least copies of two data compare in the same way along any two orders;
* `recX`: a function between names keeps the copies of all data iff it is the shift by an increasing function.

**`level_sentence`**: `RCA ⊢* levelSent`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

section
variable {n k : ℕ}
/-- D has m seeds: the seed places below fst D are the entries of an increasing sequence of length m. -/
def fSdN (D m : XTm n) : Fml XTm n k :=
  .ex (fTup fUniv fNLt (up m) v0 ⋏ .ball (.fst (up D) + v0 + 1) (.bex (up2 m) (xent v2 v0 ≐ v1) ⟺ v0 ≺ .fst (up2 D) ⋏ bDat.C (up2 D) v0 ⋏ bDat.I (up2 D) v0 ⋏ ∼(v0 ≐ 1)))
/-- s and t have the same length, and R holds between the entries. -/
def fSeqR (R : {n : ℕ} → XTm n → XTm n → Fml XTm n k) (s t : XTm n) : Fml XTm n k := fSeq s ⋏ fSeq t ⋏ .fst s ≐ .fst t ⋏ .ball (.fst s) (R (xent (up s) v0) (xent (up t) v0))
/-- The name y is the name x with each seed s replaced by the value of F at s; the marks do not change. -/
def fShf (D₁ F : Fin k) (x y : XTm n) : Fml XTm n k :=
  fSeqR (fun t t' => t ≐ xpair (.fst t) (.snd t) ⋏ t' ≐ xpair (.fst t') (.snd t') ⋏
    ((.fst t ≐ 0 ⋏ .fst t' ≐ 0) ⋎ .bex (.fst t) (.bex (.fst (up t')) (.fst (up2 t) ≐ v1 + 1 ⋏ .fst (up2 t') ≐ v0 + 1 ⋏ v1 ε D₁ ⋏ xpair v1 v0 ε F))) ⋏
    fSeqR (fun i j => i ≐ j) (.snd t) (.snd t')) x y
/-- F is increasing from (D₁, L₁) to (D₂, L₂). -/
def fInc (D₁ L₁ D₂ L₂ F : Fin k) : Fml XTm n k :=
  .all (v0 ε D₁ ⟹ .all (xpair v1 v0 ε F ⟹ v0 ε D₂)) ⋏
  .all (v0 ε D₁ ⟹ .all (v0 ε D₁ ⟹ xpair v1 v0 ε L₁ ⟹ .all (.all (xpair v3 v1 ε F ⟹ xpair v2 v0 ε F ⟹ xpair v1 v0 ε L₂))))
/-- G maps each copy of each datum to a copy of the same datum. -/
def fKeeps (D₁ L₁ D₂ L₂ G : Fin k) : Fml XTm n k :=
  .all (.all (fAxD v1 ⟹ fCopD (vCl D₁) (vCl L₁) v1 v0 ⟹ .ex (fCopD (vCl D₂) (vCl L₂) v2 v0 ⋏ .ball (.fst v2) (xpair (xent v2 v0) (xent v1 v0) ε G))))
end

/-! ### The sentences -/

/-- "For all D', L with L a linear order on D', and each finite sequence y of names over (D', L), there are a datum D and a copy c of D such that every entry of y is an entry of c." -/
def repX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.ball (.fst v0) (fNmD (vCl X1) (vCl X0) (xent v1 v0)) ⟹
  .ex (.ex (fAxD v1 ⋏ fCopD (vCl X1) (vCl X0) v1 v0 ⋏ .ball (.fst v2) (.bex (.fst v2) (xent v2 v0 ≐ xent v4 v1)))))))
def uniqX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (.all (.all (fAxD v2 ⟹ fAxD v1 ⟹ fCopD (vCl X1) (vCl X0) v2 v0 ⟹ fCopD (vCl X1) (vCl X0) v1 v0 ⟹ v2 ≐ v1)))))
def occX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (fAxD v0 ⟹ .ex (fSdN v1 v0 ⋏ (.ex (fCopD (vCl X1) (vCl X0) v2 v0) ⟺ .ex (fTup (vCl X1) (vCl X0) v1 v0))))))
def leastX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fAxD v0 ⟹ .ex (fCopD (vCl X1) (vCl X0) v1 v0) ⟹ .ex (fLeaD (vCl X1) (vCl X0) v1 v0))))
def cmpX : Fml XTm 0 0 := .exS (.allS (.allS (fLin X1 X0 ⟹ .all (.all (.all (.all (fAxD v3 ⟹ fAxD v2 ⟹ fLeaD (vCl X1) (vCl X0) v3 v1 ⟹ fLeaD (vCl X1) (vCl X0) v2 v0 ⟹
  .ball (.fst v3) (.ball (.fst v3) (xpair (xpair v5 v1) (xpair v4 v0) ε X2 ⟺ ∼(fLess (fNmL (vCl X0)) (xent v2 v0) (xent v3 v1)))))))))))
def agreeX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (fLin X3 X2 ⟹ fLin X1 X0 ⟹ .all (.all (.all (.all (.all (.all (fAxD v5 ⟹ fAxD v4 ⟹
  fLeaD (vCl X3) (vCl X2) v5 v3 ⟹ fLeaD (vCl X3) (vCl X2) v4 v2 ⟹ fLeaD (vCl X1) (vCl X0) v5 v1 ⟹ fLeaD (vCl X1) (vCl X0) v4 v0 ⟹
  .ball (.fst v5) (.ball (.fst v5) (fLess (fNmL (vCl X2)) (xent v4 v0) (xent v5 v1) ⟺ fLess (fNmL (vCl X0)) (xent v2 v0) (xent v3 v1)))))))))))))
def recX : Fml XTm 0 0 := .allS (.allS (.allS (.allS (.allS (fLin X4 X3 ⟹ fLin X2 X1 ⟹ fFun X0 ⟹
  (fKeeps X4 X3 X2 X1 X0 ⟺ .exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fNmD (vCl X4.succ) (vCl X4) v1 ⟹ xpair v1 v0 ε X1 ⟹ fShf X4.succ X0 v1 v0)))))))))
/-- **The level.** -/
def levelX : Fml XTm 0 0 := repX ⋏ uniqX ⋏ occX ⋏ leastX ⋏ cmpX ⋏ agreeX ⋏ recX
def levelSent : Sentence := tr levelX

/-! ### What they say -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}

@[simp] theorem sat_sdN (D m : XTm n) (v : Fin n → 𝔐.N) : Sat (fSdN D m) v V ↔ SdN (ev D v) (ev m v) := by
  simp only [fSdN, sat_ex, sat_and, sat_iff, sat_not, sat_ball, sat_bex, sat_tup is_univ is_nlt, sat_eq, sat_lt, isR_dat.C, isR_dat.I, ev_add, ev_one, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_seqR {R : {n : ℕ} → XTm n → XTm n → Fml XTm n k} {Q : 𝔐.N → 𝔐.N → Prop} (h : ∀ {n : ℕ} (s t : XTm n) (v : Fin n → 𝔐.N), Sat (R s t) v V ↔ Q (ev s v) (ev t v)) (s t : XTm n) (v : Fin n → 𝔐.N) :
    Sat (fSeqR R s t) v V ↔ SeqR Q (ev s v) (ev t v) := by
  simp only [fSeqR, sat_and, sat_seq, sat_eq, sat_ball, h, ev_fst, ev_ent, ev_up, ev_v0]; rfl
theorem sat_shf (D₁ F : Fin k) (f : IsFun (V F).1) (x y : XTm n) (v : Fin n → 𝔐.N) : Sat (fShf D₁ F x y) v V ↔ Shf (V D₁).1 f (ev x v) (ev y v) := by
  refine sat_seqR (Q := TR (fun s t => s ∈ (V D₁).1 ∧ f.val s = t) fun i j => i = j) (fun s t v => ?_) x y v
  simp only [sat_and, sat_or, sat_eq, sat_bex, sat_mem, sat_seqR (V := V) (R := fun i j => i ≐ j) (Q := fun i j => i = j) (fun _ _ _ => Iff.rfl), ev_pair, ev_fst, ev_snd, ev_zero, ev_one, ev_add, ev_up, ev_v0, v1_eq, ← f.val_eq]; rfl
theorem sat_inc (D₁ L₁ D₂ L₂ F : Fin k) (f : IsFun (V F).1) (v : Fin n → 𝔐.N) : Sat (fInc D₁ L₁ D₂ L₂ F) v V ↔ Inc (V D₁).1 (V L₁).1 (V D₂).1 (V L₂).1 f := by
  simp only [fInc, sat_and, sat_all, sat_imp, sat_mem, ev_pair, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, ← f.val_eq, forall_eq']
  exact ⟨fun h => ⟨h.1, fun s hs t ht l => h.2 s hs t ht l _ _ rfl rfl⟩, fun h => ⟨h.1, fun s hs t ht l x y a b => by subst a; subst b; exact h.2 s hs t ht l⟩⟩
theorem sat_keeps (D₁ L₁ D₂ L₂ G : Fin k) (g : IsFun (V G).1) (v : Fin n → 𝔐.N) : Sat (fKeeps D₁ L₁ D₂ L₂ G) v V ↔ KeepsD (V D₁).1 (V L₁).1 (V D₂).1 (V L₂).1 g := by
  simp only [fKeeps, sat_and, sat_all, sat_ex, sat_imp, sat_ball, sat_mem, sat_axD, sat_copD (is_v _) (is_v _), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, ← g.val_eq]
  simp only [KeepsD, eq_comm]
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem tru_rep : Sat repX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ y, (∀ q, q < len y → ent y q ∈ NmD D' L) → ∃ D c, AxD D ∧ CopD D' L D c ∧ ∀ q, q < len y → ∃ p, p < fst D ∧ ent c p = ent y q := by
  simp only [repX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_ball, sat_bex, sat_eq, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), is_nmD (is_v _) (is_v _) _ _, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v4_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_uniq : Sat uniqX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ D E x, AxD D → AxD E → CopD D' L D x → CopD D' L E x → D = E := by
  simp only [uniqX, sat_allS, sat_all, sat_imp, sat_eq, sat_lin, sat_axD, sat_copD (is_v _) (is_v _), ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_occ : Sat occX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ D, AxD D → ∃ m, SdN D m ∧ ((∃ c, CopD D' L D c) ↔ ∃ e, Tup D' L m e) := by
  simp only [occX, sat_allS, sat_all, sat_ex, sat_and, sat_iff, sat_imp, sat_lin, sat_axD, sat_sdN, sat_copD (is_v _) (is_v _), sat_tup (is_v _) (is_v _), ev_up, ev_v0, v1_eq, v2_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_least : Sat leastX (nil (α := 𝔐.N)) nil ↔ ∀ D' L : Set 𝔐.N, WO D' L → ∀ D, AxD D → (∃ c, CopD D' L D c) → ∃ d, LeaD D' L D d := by
  simp only [leastX, sat_allS, sat_all, sat_ex, sat_imp, sat_wo, sat_axD, sat_copD (is_v _) (is_v _), sat_leaD (is_v _) (is_v _), ev_up, ev_v0, v1_eq, X0_val, X1_val]
  exact ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_cmp : Sat cmpX (nil (α := 𝔐.N)) nil ↔ ∃ P : 𝔐.sets, ∀ D' L : Set 𝔐.N, Lin D' L → ∀ D E c d, AxD D → AxD E → LeaD D' L D c → LeaD D' L E d →
    ∀ i, i < fst D → ∀ j, j < fst E → (RCA0.pair (RCA0.pair D i) (RCA0.pair E j) ∈ P.1 ↔ ¬ Less (NmL L) (ent d j) (ent c i)) := by
  simp only [cmpX, sat_exS, sat_allS, sat_all, sat_imp, sat_iff, sat_not, sat_ball, sat_mem, sat_lin, sat_axD, sat_leaD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  exact exists_congr fun P => ⟨fun H D' L l => H ⟨D', l.dom⟩ ⟨L, l.graph⟩ l, fun H D' L l => H _ _ l⟩
theorem tru_agree : Sat agreeX (nil (α := 𝔐.N)) nil ↔ ∀ D₁ L₁ D₂ L₂ : Set 𝔐.N, Lin D₁ L₁ → Lin D₂ L₂ → ∀ D E c d c' d', AxD D → AxD E → LeaD D₁ L₁ D c → LeaD D₁ L₁ E d → LeaD D₂ L₂ D c' → LeaD D₂ L₂ E d' →
    ∀ i, i < fst D → ∀ j, j < fst E → (Less (NmL L₁) (ent d j) (ent c i) ↔ Less (NmL L₂) (ent d' j) (ent c' i)) := by
  simp only [agreeX, sat_allS, sat_all, sat_imp, sat_iff, sat_ball, sat_lin, sat_axD, sat_leaD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val, X3_val]
  exact ⟨fun H D₁ L₁ D₂ L₂ l₁ l₂ => H ⟨D₁, l₁.dom⟩ ⟨L₁, l₁.graph⟩ ⟨D₂, l₂.dom⟩ ⟨L₂, l₂.graph⟩ l₁ l₂, fun H D₁ L₁ D₂ L₂ => H _ _ _ _⟩
theorem tru_rec : Sat recX (nil (α := 𝔐.N)) nil ↔ ∀ D₁ L₁ D₂ L₂ G : Set 𝔐.N, Lin D₁ L₁ → Lin D₂ L₂ → ∀ g : IsFun G,
    (KeepsD D₁ L₁ D₂ L₂ g ↔ ∃ F, ∃ σ : IsFun F, Inc D₁ L₁ D₂ L₂ σ ∧ ∀ x, x ∈ NmD D₁ L₁ → Shf D₁ σ x (g.val x)) := by
  have key (D₁ L₁ D₂ L₂ G : 𝔐.sets) (g : IsFun G.1) : Sat (n := 0) (.exS (fFun X0 ⋏ fInc X4.succ X4 X3 X2 X0 ⋏ .all (.all (fNmD (vCl X4.succ) (vCl X4) v1 ⟹ xpair v1 v0 ε X1 ⟹ fShf X4.succ X0 v1 v0))) : Fml XTm 0 5) nil
      (cns G (cns L₂ (cns D₂ (cns L₁ (cns D₁ nil))))) ↔ ∃ F, ∃ σ : IsFun F, Inc D₁.1 L₁.1 D₂.1 L₂.1 σ ∧ ∀ x, x ∈ NmD D₁.1 L₁.1 → Shf D₁.1 σ x (g.val x) := by
    rw [sat_exS]
    constructor
    · rintro ⟨F, h⟩
      rw [sat_and, sat_fun, sat_and] at h
      obtain ⟨f, h1, h2⟩ := h
      refine ⟨F.1, f, (sat_inc _ _ _ _ _ f _).mp h1, fun x hx => ?_⟩
      have := h2 x (g.val x)
      rw [sat_imp, sat_imp] at this
      exact (sat_shf _ _ f _ _ _).mp (this ((is_nmD (is_v _) (is_v _) _ _).mpr hx) (g.pair_val x))
    · rintro ⟨F, f, h1, h2⟩
      refine ⟨⟨F, f.mem⟩, ?_⟩
      rw [sat_and, sat_fun, sat_and]
      refine ⟨f, (sat_inc _ _ _ _ _ f _).mpr h1, fun x y => ?_⟩
      rw [sat_imp, sat_imp]
      intro hx hy
      have hy : RCA0.pair x y ∈ G.1 := hy
      refine (sat_shf _ _ f _ _ _).mpr ?_
      have := h2 x ((is_nmD (is_v _) (is_v _) _ _).mp hx)
      rwa [g.val_eq.mpr hy] at this
  simp only [recX, sat_allS, sat_imp, sat_iff, sat_lin, sat_fun, X0_val, X1_val, X2_val, X3_val, X4_val]
  constructor
  · intro H D₁ L₁ D₂ L₂ G l₁ l₂ g
    have := H ⟨D₁, l₁.dom⟩ ⟨L₁, l₁.graph⟩ ⟨D₂, l₂.dom⟩ ⟨L₂, l₂.graph⟩ ⟨G, g.mem⟩ l₁ l₂ g
    exact (sat_keeps _ _ _ _ _ g _).symm.trans (this.trans (key ..))
  · intro H D₁ L₁ D₂ L₂ G l₁ l₂ g
    exact (sat_keeps _ _ _ _ _ g _).trans ((H _ _ _ _ _ l₁ l₂ g).trans (key ..).symm)
end

/-- **RCA₀ ⊨ the level of closed sets**, for names. -/
theorem level_sentence : Ent.{u} RCA levelSent := fun 𝔐 h => by
  have := rca_iff.mp h
  refine (tru_tr _).mpr ?_
  simp only [levelX, sat_and]
  refine ⟨tru_rep.mpr ?_, tru_uniq.mpr ?_, tru_occ.mpr ?_, tru_least.mpr ?_, tru_cmp.mpr ?_, tru_agree.mpr ?_, tru_rec.mpr ?_⟩
  · intro D' L l y hy
    obtain ⟨z, h1, h2, -⟩ := hull l hy
    obtain ⟨D, ⟨A, hc⟩, -⟩ := ax_of_closed l h1
    exact ⟨D, z, A, hc, fun q hq => by have := h2 q hq; rwa [hc.1.len] at this⟩
  · intro D' L l D E x A B h k
    have := h.1.len.symm.trans k.1.len
    exact (uniq_names l A.1 B.1 h k fun z => by rw [this]).1
  · intro D' L l D A
    obtain ⟨m, h, -⟩ := sdN_ex D
    exact ⟨m, h, occ_names l A h⟩
  · intro D' L w D A ⟨c, h⟩; exact leaD_ex w A h
  · exact ⟨⟨_, cmpS_mem⟩, fun D' L l D E c d A B h k i hi j hj => cmp_names l A B h k hi hj⟩
  · intro D₁ L₁ D₂ L₂ l₁ l₂ D E c d c' d' A B h k h' k' i hi j hj; exact agree_names l₁ l₂ A B h k h' k' hi hj
  · intro D₁ L₁ D₂ L₂ G l₁ l₂ g; exact rec_names l₁ l₂ g

#print axioms level_sentence
end LogicUnity.CrossRepo.WeakBase.Syn
