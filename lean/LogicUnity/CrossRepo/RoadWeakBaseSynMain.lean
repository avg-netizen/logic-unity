import LogicUnity.CrossRepo.RoadWeakBaseSynClos
import LogicUnity.CrossRepo.RoadWeakBaseCltMore

/-!
# WEAK BASE: least and minimal copies as sentences; ACA₀ and BΣ⁰₂

* `closSent`: "along every well-order there is a function that gives the least copy of each datum with a copy". **`clos_sentence`**: `RCA ⊢* rangeSent ↔ closSent`; `clos_of_aca`, `aca_of_clos` with the scheme.
* `BS2`: RCA with collection for all Σ⁰₂ formulas, a set of sentences; `bs2_iff`: its models are the ones with `RCA0` and `BSig2`. `collSent`: collection for one Π⁰₁ formula with a set parameter, one sentence;
  **`bs2_coll`**: over RCA₀ it gives the whole scheme and follows from it.
* `minSent`: "for each datum every nonempty set of copies along a well-order has a minimal element". **`min_sentence`**: `RCA ⊢* collSent ↔ minSent`; `min_of_bs2`, `bs2_of_min` with the scheme.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### Least copies and ACA₀ -/

/-- "For all D', L with L a well-order on D' there is a function F such that for each datum D with a copy over (D', L) the value of F at D is the least copy of D." -/
def closX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .exS (fFun X0 ⋏
  .all (.all (fAxD v1 ⟹ .ex (fCopD (vCl X2) (vCl X1) v2 v0) ⟹ xpair v1 v0 ε X0 ⟹ fLeaD (vCl X2) (vCl X1) v1 v0)))))
def closSent : Sentence := tr closX

theorem tru_clos {𝔐 : Model.{u}} [RCA0 𝔐] : Tru 𝔐 closSent ↔ More.ClosFunD 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [closX, sat_allS, sat_exS, sat_all, sat_ex, sat_and, sat_imp, sat_wo, sat_fun, sat_mem, sat_axD, sat_copD (is_v _) (is_v _), sat_leaD (is_v _) (is_v _), ev_pair, ev_up, ev_v0, v2_eq, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w
    exact ⟨F.1, f, fun D A c => h D _ A c (f.pair_val D)⟩
  · intro H D' L w
    obtain ⟨F, f, h⟩ := H _ _ w
    exact ⟨⟨F, f.mem⟩, f, fun D c A e p => f.val_eq.mpr p ▸ h D A e⟩

/-- **RCA₀ ⊨ (ACA₀ ↔ one function gives all least copies).** -/
theorem clos_sentence : Ent.{u} RCA (rangeSent ⟺ closSent) := fun 𝔐 h => by
  have := rca_iff.mp h
  exact sat_iff.mpr (tru_range.trans (More.ca_iff_closD.trans tru_clos.symm))
theorem clos_of_aca : Ent.{u} ACA closSent := fun 𝔐 h => by
  obtain ⟨_, A⟩ := aca_iff.mp h
  exact tru_clos.mpr (More.ca_iff_closD.mp A)
theorem aca_of_clos : ∀ φ ∈ ACA, Ent.{u} (RCA ∪ {closSent}) φ := fun φ hφ 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact aca_iff.mpr ⟨this, More.ca_iff_closD.mpr (tru_clos.mp (mod_one.mp w))⟩ φ hφ

/-! ### Collection for Σ⁰₂ formulas -/

/-- Collection for φ, with y as variable number 0 and x as variable number 1: `∀a (∀x<a ∃y φ → ∃b ∀x<a ∃y<b φ)`, closed. The variables a and b do not occur in φ. -/
def collAx {m k : ℕ} (φ : Fml Tm (m+2) k) : Sentence :=
  (Fml.all (.ball v0 (.ex (φ.sub (Fin.cons v0 (Fin.cons v1 fun i => .var i.succ.succ.succ)) id)) ⟹
    .ex (.ball v1 (.bex v1 (φ.sub (Fin.cons v0 (Fin.cons v1 fun i => .var i.succ.succ.succ.succ)) id))))).cl
/-- **RCA₀ + BΣ⁰₂**: collection for all formulas `∃z ∀w θ` with θ bounded. -/
def BS2 : Set Sentence := RCA ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+4) k, Bdd θ ∧ χ = collAx θ.all.ex}

theorem tru_coll {𝔐 : Model.{u}} {m k : ℕ} (φ : Fml Tm (m+2) k) : Tru 𝔐 (collAx φ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N) (a : 𝔐.N),
    (∀ x, x < a → ∃ y, Sat φ (cns y (cns x p)) V) → ∃ b, ∀ x, x < a → ∃ y, y < b ∧ Sat φ (cns y (cns x p)) V := by
  refine (sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  have e1 (a x y : 𝔐.N) : Sat (φ.sub (Fin.cons v0 (Fin.cons v1 fun i => .var i.succ.succ.succ)) id) (cns y (cns x (cns a p))) V ↔ Sat φ (cns y (cns x p)) V := by
    refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  have e2 (a b x y : 𝔐.N) : Sat (φ.sub (Fin.cons v0 (Fin.cons v1 fun i => .var i.succ.succ.succ.succ)) id) (cns y (cns x (cns b (cns a p)))) V ↔ Sat φ (cns y (cns x p)) V := by
    refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  simp only [sat_all, sat_imp, sat_ball, sat_ex, sat_bex, e1, e2]
  simp only [ev_v0, v1_eq, ev_up]

/-- A bounded relation of four variables as a formula with the variables w, z, y, x in front, and parameters. -/
theorem isF_four {𝔐 : Model.{u}} {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) :
    ∃ m k, ∃ φ : Fml Tm (m+4) k, Bdd φ ∧ ∃ (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets), ∀ x y z w, R x y z w ↔ Sat φ (cns w (cns z (cns y (cns x p)))) V := by
  have r : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 3) (v 2) (v 1) (v 0) := h.subst (σ := fun i v => (![v 3, v 2, v 1, v 0] : Fin 4 → 𝔐.N) i) fun i => by fin_cases i <;> exact .var _
  obtain ⟨m, k, φ, h, σ, V, e⟩ := isF r
  let ρ : Fin m → Tm (m+4) := fun i => Sum.elim (fun j => (![v0, v1, v2, v3] : Fin 4 → Tm (m+4)) j) (fun _ => .var i.succ.succ.succ.succ) (σ i)
  refine ⟨m, k, _, h.sub ρ id, fun i => Sum.elim (fun _ => 0) id (σ i), V, fun x y z w => (e ![w, z, y, x]).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)⟩
  congr 1; funext i
  simp only [ρ, val]
  rcases q : σ i with j | c
  · fin_cases j <;> rfl
  · simp [Tm.val, q]

/-- **The models of `BS2`** are the models of RCA₀ with `BSig2`. -/
theorem bs2_iff {𝔐 : Model.{u}} : Mod 𝔐 BS2 ↔ RCA0 𝔐 ∧ BSig2 𝔐 := by
  constructor
  · intro H
    refine ⟨rca_iff.mp fun φ h => H φ (.inl h), fun R hR a => ?_⟩
    obtain ⟨m, k, θ, hθ, p, V, e⟩ := isF_four hR
    have := (tru_coll _).mp (H _ (.inr ⟨m, k, θ, hθ, rfl⟩)) V p a
    simpa only [sat_ex, sat_all, ← e] using this
  · rintro ⟨r, B⟩ φ (h | ⟨m, k, θ, hθ, rfl⟩)
    · exact rca_iff.mpr r φ h
    · refine (tru_coll _).mpr fun V p a => ?_
      have s : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Sat θ (cns (v 3) (cns (v 2) (cns (v 1) (cns (v 0) p)))) V :=
        (hθ.sig0 V).subst (σ := fun i v => (cns (v 3) (cns (v 2) (cns (v 1) (cns (v 0) p))) : Fin (m+4) → 𝔐.N) i) fun i =>
          Fin.cases (.var 3) (fun i => Fin.cases (.var 2) (fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun i => .const _) i) i) i) i
      simpa only [sat_ex, sat_all] using B (fun x y z w => Sat θ (cns w (cns z (cns y (cns x p)))) V) s a

/-- "For every set X and all a: if for each x < a there is y with (x, (y, w)) ∈ X for all w, then there is b such that for each x < a there is such a y below b." -/
def collX : Fml XTm 0 0 := .allS (.all (.ball v0 (.ex (.all (xpair v2 (xpair v1 v0) ε X0))) ⟹ .ex (.ball v1 (.bex v1 (.all (xpair v2 (xpair v1 v0) ε X0))))))
def collSent : Sentence := tr collX

theorem tru_collS {𝔐 : Model.{u}} [RCA0 𝔐] : Tru 𝔐 collSent ↔ BSig2 𝔐 := by
  refine (tru_tr _).trans (.trans ?_ bsig2_iff.symm)
  simp only [collX, sat_allS, sat_all, sat_imp, sat_ball, sat_ex, sat_bex, sat_mem, ev_pair, ev_up, ev_v0, v2_eq, v1_eq, X0_val]
  constructor
  · intro H R hR a
    have s : {t : 𝔐.N | R (fst t) (fst (snd t)) (snd (snd t))} ∈ 𝔐.sets := set0 (by bdd [hR.app3, Fn0.fst, Fn0.snd])
    simpa only [Set.mem_setOf_eq, fst_pair, snd_pair] using H ⟨_, s⟩ a
  · intro H X a
    exact H (fun x y w => RCA0.pair x (RCA0.pair y w) ∈ X.1) (by have := X.2; bdd) a

/-- **BΣ⁰₂ is given by one sentence over RCA₀.** -/
theorem bs2_coll {𝔐 : Model.{u}} : Mod 𝔐 BS2 ↔ Mod 𝔐 (RCA ∪ {collSent}) := by
  rw [bs2_iff, mod_union, mod_one, rca_iff]
  exact and_congr_right fun _ => tru_collS.symm

/-! ### Minimal copies -/

/-- "For all D', L with L a well-order on D', each datum D and each set C: if C has an element, and all its elements are copies of D over (D', L), then C has an element c such that
every element c' of C that is nowhere above c is equal to c." -/
def minX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fAxD v0 ⟹ .allS (.ex (v0 ε X0) ⟹ .all (v0 ε X0 ⟹ fCopD (vCl X2) (vCl X1) v1 v0) ⟹
  .ex (v0 ε X0 ⋏ .all (v0 ε X0 ⟹ .ball (.fst v2) ∼(fLess (fNmL (vCl X1)) (xent v2 v0) (xent v1 v0)) ⟹ v0 ≐ v1))))))
def minSent : Sentence := tr minX

theorem tru_min {𝔐 : Model.{u}} [RCA0 𝔐] : Tru 𝔐 minSent ↔ MinCop 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [minX, sat_allS, sat_all, sat_ex, sat_and, sat_imp, sat_not, sat_ball, sat_wo, sat_mem, sat_eq, sat_axD, sat_copD (is_v _) (is_v _), is_less (is_nmL (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v2_eq, v1_eq, X0_val, X1_val, X2_val]
  exact ⟨fun H D' L w D A C hC => H ⟨D', w.dom⟩ ⟨L, w.graph⟩ w D A ⟨C, hC⟩, fun H D' L w D A C => H _ _ w D A C.1 C.2⟩

/-- **RCA₀ ⊨ (BΣ⁰₂ ↔ every nonempty set of copies has a minimal element).** -/
theorem min_sentence : Ent.{u} RCA (collSent ⟺ minSent) := fun 𝔐 h => by
  have := rca_iff.mp h
  exact sat_iff.mpr (tru_collS.trans (min_iff.symm.trans tru_min.symm))
theorem min_of_bs2 : Ent.{u} BS2 minSent := fun 𝔐 h => by
  obtain ⟨_, A⟩ := bs2_iff.mp h
  exact tru_min.mpr (min_iff.mpr A)
theorem bs2_of_min : ∀ φ ∈ BS2, Ent.{u} (RCA ∪ {minSent}) φ := fun φ hφ 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact bs2_iff.mpr ⟨this, min_iff.mp (tru_min.mp (mod_one.mp w))⟩ φ hφ

#print axioms clos_sentence
#print axioms aca_of_clos
#print axioms bs2_coll
#print axioms min_sentence
#print axioms bs2_of_min
end LogicUnity.CrossRepo.WeakBase.Syn
