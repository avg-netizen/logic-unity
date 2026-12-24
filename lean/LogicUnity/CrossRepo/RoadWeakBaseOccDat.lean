import LogicUnity.CrossRepo.RoadWeakBaseOccCls
import LogicUnity.CrossRepo.RoadWeakBaseCltOcc

/-!
# WEAK BASE: patterns of the level with ξ ↦ β + ξ as abstract data, in every model of RCA₀

* `FctB D L B y f`: the number f is the code of a true fact about the tuple y. The facts: the place p has the point 0; the step p → p′ is as easy as q → q′ (for p ≤ p′, q ≤ q′); q is tight over p (for p < q); S maps the place p to the place q; the place q has a value of S.
  A code is `pair k t` with the kind k ≤ 4 and the places t. It speaks about places only, not about names.
* `DatB D L B P y`: **P is the datum of y**: the pair of the number of places and the list of all true facts, in increasing order. So P is one number that does not mention the world.
* `datB_ex`, `datB_uniq`: every increasing tuple of names has exactly one datum. **`dat_iff`: if P is the datum of y, then P is the datum of c iff c is a copy of y** (`CopB`).
* **`OccB D L B P`: P occurs**: P is the datum of a closed tuple. `occ_copy`: if P is the datum of a closed tuple y, the closed tuples with datum P are the copies of y.
* `eas_set`, `tig_set`: the relations are sets of the model; so "P is the datum of y" is a bounded condition with these sets (`dat_sig`).
* `clsF_abs`, `dat_abs`: closed tuples and data do not depend on the order X, as long as X contains the exponents and β.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **f is the code of a true fact about y.** -/
def FctB (D L : Set 𝔐.N) (B y f : 𝔐.N) : Prop :=
  (∃ p, p < len y ∧ (f = pair 0 p ∧ len (ent y p) = 0)) ∨
  (∃ p, p < len y ∧ ∃ p', p' < len y ∧ ∃ q, q < len y ∧ ∃ q', q' < len y ∧ ((p ≤ p' ∧ q ≤ q') ∧ (f = pair 1 (pair (pair p p') (pair q q')) ∧ EasR D L (ent y p) (ent y p') (ent y q) (ent y q')))) ∨
  (∃ p, p < len y ∧ ∃ q, q < len y ∧ (p < q ∧ (f = pair (1 + 1) (pair p q) ∧ TigR D L (ent y p) (ent y q)))) ∨
  (∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair (1 + 1 + 1) (pair p q) ∧ AddR L B (ent y p) (ent y q))) ∨
  ∃ q, q < len y ∧ (f = pair (1 + 1 + 1 + 1) q ∧ ValR D L B (ent y q))

/-- **P is the datum of y**: the number of places and the increasing list of the true facts. -/
def DatB (D L : Set 𝔐.N) (B P y : 𝔐.N) : Prop := P = pair (len y) (snd P) ∧ (Tup Set.univ (NLt 𝔐) (len (snd P)) (snd P) ∧ ∀ f, (∃ i, i < len (snd P) ∧ ent (snd P) i = f) ↔ FctB D L B y f)

/-- **The datum P occurs** in the world ω^X with the map ξ ↦ B + ξ. -/
def OccB (D L : Set 𝔐.N) (B P : 𝔐.N) : Prop := ∃ y, ClosedB D L B y ∧ DatB D L B P y

/-! ### The relations as sets -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N}
include l

theorem eas_iff {x x' y y' : 𝔐.N} (hx : x ∈ Pw D L) (hx' : x' ∈ Pw D L) (hy : y ∈ Pw D L) (hy' : y' ∈ Pw D L) :
    EasR D L x x' y y' ↔ (¬ LexS L x' x ∧ ¬ LexS L y' y) ∧ ∀ d e, d ∈ Pw D L → e ∈ Pw D L → AddR L x d x' → AddR L y e y' → ¬ LexS L e d := by
  constructor
  · rintro ⟨d, e, d1, e1, d2, e2, le⟩
    refine ⟨⟨(val_iff l hx hx').mp ⟨d, d1, d2⟩, (val_iff l hy hy').mp ⟨e, e1, e2⟩⟩, fun d' e' d1' e1' d2' e2' => ?_⟩
    rw [add_canc l hx d1'.1 d1.1 d2' d2, add_canc l hy e1'.1 e1.1 e2' e2]; exact le
  · rintro ⟨⟨h1, h2⟩, h⟩
    obtain ⟨d, d1, d2⟩ := (val_iff l hx hx').mpr h1
    obtain ⟨e, e1, e2⟩ := (val_iff l hy hy').mpr h2
    exact ⟨d, e, d1, e1, d2, e2, h d e d1 e1 d2 e2⟩

theorem tig_iff {x y : 𝔐.N} (hx : x ∈ Pw D L) (hy : y ∈ Pw D L) : TigR D L x y ↔ ¬ LexS L y x ∧ ∀ e, e ∈ Pw D L → AddR L x e y → len e = 1 := by
  constructor
  · rintro ⟨e, e1, e2, e3⟩
    exact ⟨(val_iff l hx hy).mp ⟨e, e1, e3⟩, fun e' h1 h2 => by rw [add_canc l hx h1.1 e1.1 h2 e3]; exact e2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e, e1, e2⟩ := (val_iff l hx hy).mpr h1
    exact ⟨e, e1, h2 e e1 e2, e2⟩

theorem eas_set : ∃ E, E ∈ 𝔐.sets ∧ ∀ x x' y y', x ∈ Pw D L → x' ∈ Pw D L → y ∈ Pw D L → y' ∈ Pw D L → (pair (pair x x') (pair y y') ∈ E ↔ EasR D L x x' y y') := by
  have hW := (pw_lin l).dom; have hL := l.graph
  let N (u : 𝔐.N) : Prop := (fst (fst u) ∈ Pw D L ∧ snd (fst u) ∈ Pw D L) ∧ fst (snd u) ∈ Pw D L ∧ snd (snd u) ∈ Pw D L
  have hE := comprehension (𝔐 := 𝔐) (fun u => N u ∧ EasR D L (fst (fst u)) (snd (fst u)) (fst (snd u)) (snd (snd u)))
    ((Sig1.mk (R := fun v w => N (v 0) ∧ (fst w ∈ Pw D L ∧ (snd w ∈ Pw D L ∧ (AddR L (fst (fst (v 0))) (fst w) (snd (fst (v 0))) ∧ (AddR L (fst (snd (v 0))) (snd w) (snd (snd (v 0))) ∧ ¬ LexS L (snd w) (fst w))))))
      (by simp only [N]; bdd [Fn0.memF hW, Fn0.addR hL, Fn0.lexS hL, Fn0.fst, Fn0.snd])).of_iff fun v =>
        ⟨fun ⟨h, d, e, k⟩ => ⟨pair d e, h, by rw [fst_pair, snd_pair]; exact k⟩, fun ⟨w, h, k⟩ => ⟨h, _, _, k⟩⟩)
    ((Pi1.mk (R := fun v w => N (v 0) ∧ ((¬ LexS L (snd (fst (v 0))) (fst (fst (v 0))) ∧ ¬ LexS L (snd (snd (v 0))) (fst (snd (v 0)))) ∧
        (fst w ∈ Pw D L → (snd w ∈ Pw D L → (AddR L (fst (fst (v 0))) (fst w) (snd (fst (v 0))) → (AddR L (fst (snd (v 0))) (snd w) (snd (snd (v 0))) → ¬ LexS L (snd w) (fst w)))))))
      (by simp only [N]; bdd [Fn0.memF hW, Fn0.addR hL, Fn0.lexS hL, Fn0.fst, Fn0.snd])).of_iff fun v => by
        constructor
        · rintro ⟨h, k⟩ w
          have k := (eas_iff l h.1.1 h.1.2 h.2.1 h.2.2).mp k
          exact ⟨h, k.1, k.2 _ _⟩
        · intro k
          have h := (k 0).1
          exact ⟨h, (eas_iff l h.1.1 h.1.2 h.2.1 h.2.2).mpr ⟨(k 0).2.1, fun d e => by have := (k (pair d e)).2.2; rwa [fst_pair, snd_pair] at this⟩⟩)
  refine ⟨_, hE, fun x x' y y' h1 h2 h3 h4 => ?_⟩
  show N _ ∧ _ ↔ _
  simp only [N, fst_pair, snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩⟩

theorem tig_set : ∃ E, E ∈ 𝔐.sets ∧ ∀ x y, x ∈ Pw D L → y ∈ Pw D L → (pair x y ∈ E ↔ TigR D L x y) := by
  have hW := (pw_lin l).dom; have hL := l.graph
  let N (u : 𝔐.N) : Prop := fst u ∈ Pw D L ∧ snd u ∈ Pw D L
  have hE := comprehension (𝔐 := 𝔐) (fun u => N u ∧ TigR D L (fst u) (snd u))
    ((Sig1.mk (R := fun v e => N (v 0) ∧ (e ∈ Pw D L ∧ (len e = 1 ∧ AddR L (fst (v 0)) e (snd (v 0))))) (by simp only [N]; bdd [Fn0.memF hW, Fn0.addR hL, Fn0.fst, Fn0.snd, Fn0.len])).of_iff fun v =>
        ⟨fun ⟨h, e, k⟩ => ⟨e, h, k⟩, fun ⟨e, h, k⟩ => ⟨h, e, k⟩⟩)
    ((Pi1.mk (R := fun v e => N (v 0) ∧ (¬ LexS L (snd (v 0)) (fst (v 0)) ∧ (e ∈ Pw D L → (AddR L (fst (v 0)) e (snd (v 0)) → len e = 1)))) (by simp only [N]; bdd [Fn0.memF hW, Fn0.addR hL, Fn0.lexS hL, Fn0.fst, Fn0.snd, Fn0.len])).of_iff fun v =>
        ⟨fun ⟨h, k⟩ e => ⟨h, ((tig_iff l h.1 h.2).mp k).1, ((tig_iff l h.1 h.2).mp k).2 e⟩, fun k => ⟨(k 0).1, (tig_iff l (k 0).1.1 (k 0).1.2).mpr ⟨(k 0).2.1, fun e => (k e).2.2⟩⟩⟩)
  refine ⟨_, hE, fun x y h1 h2 => ?_⟩
  show N _ ∧ _ ↔ _
  simp only [N, fst_pair, snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨⟨h1, h2⟩, h⟩⟩

/-- A bound for the codes of the facts about m places. -/
def fbd (m : 𝔐.N) : 𝔐.N := pair (1 + 1 + 1 + 1) (pair (pair m m) (pair m m)) + 1
omit l in
theorem fct_lt {D L : Set 𝔐.N} {B y f : 𝔐.N} (h : FctB D L B y f) : f < fbd (len y) := by
  have k1 : (1 : 𝔐.N) ≤ 1 + 1 := (lt_succ_self _).le
  have k2 : (1 + 1 : 𝔐.N) ≤ 1 + 1 + 1 := (lt_succ_self _).le
  have k3 : (1 + 1 + 1 : 𝔐.N) ≤ 1 + 1 + 1 + 1 := (lt_succ_self _).le
  have g {p : 𝔐.N} (h : p < len y) : p ≤ pair (len y) (len y) := h.le.trans (fst_le_pair _ _)
  have g' {p : 𝔐.N} (h : p < len y) : p ≤ pair (pair (len y) (len y)) (pair (len y) (len y)) := (g h).trans (fst_le_pair _ _)
  refine (lt_succ_le _ _).mpr ?_
  rcases h with ⟨p, hp, rfl, -⟩ | ⟨p, hp, p', hp', q, hq, q', hq', -, rfl, -⟩ | ⟨p, hp, q, hq, -, rfl, -⟩ | ⟨p, hp, q, hq, rfl, -⟩ | ⟨q, hq, rfl, -⟩
  · exact pair_mono zero_le (g' hp)
  · exact pair_mono (k1.trans (k2.trans k3)) (pair_mono (pair_mono hp.le hp'.le) (pair_mono hq.le hq'.le))
  · exact pair_mono (k2.trans k3) (pair_mono (g hp) (g hq))
  · exact pair_mono k3 (pair_mono (g hp) (g hq))
  · exact pair_mono le_rfl (g' hq)

/-- **"f is a fact about y" and "P is the datum of y" are bounded conditions**, with sets of the model, for tuples of names. -/
theorem fct_sig (hB : B ∈ Pw D L) : ∃ T : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ ∀ y, (∀ p, p < len y → ent y p ∈ Pw D L) → ∀ f, FctB D L B y f ↔ T y f := by
  have hL := l.graph
  obtain ⟨E, hE, e1⟩ := eas_set l
  obtain ⟨G, hG, g1⟩ := tig_set l
  refine ⟨fun y f => (∃ p, p < len y ∧ (f = pair 0 p ∧ len (ent y p) = 0)) ∨
    ((∃ p, p < len y ∧ ∃ p', p' < len y ∧ ∃ q, q < len y ∧ ∃ q', q' < len y ∧ ((p ≤ p' ∧ q ≤ q') ∧ (f = pair 1 (pair (pair p p') (pair q q')) ∧ pair (pair (ent y p) (ent y p')) (pair (ent y q) (ent y q')) ∈ E))) ∨
    ((∃ p, p < len y ∧ ∃ q, q < len y ∧ (p < q ∧ (f = pair (1 + 1) (pair p q) ∧ pair (ent y p) (ent y q) ∈ G))) ∨
    ((∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair (1 + 1 + 1) (pair p q) ∧ AddR L B (ent y p) (ent y q))) ∨
    ∃ q, q < len y ∧ (f = pair (1 + 1 + 1 + 1) q ∧ ¬ LexS L (ent y q) B)))), by bdd [Fn0.memF hE, Fn0.memF hG, Fn0.addR hL, Fn0.lexS hL, Fn0.len, Fn0.ent], fun y hy f => ?_⟩
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr Iff.rfl ?_)))
  · refine exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' => ?_
    rw [e1 _ _ _ _ (hy p hp) (hy p' hp') (hy q hq) (hy q' hq')]
  · refine exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => ?_
    rw [g1 _ _ (hy p hp) (hy q hq)]
  · refine exists_congr fun q => and_congr_right fun hq => ?_
    rw [← val_iff l hB (hy q hq)]; rfl

theorem dat_sig (hB : B ∈ Pw D L) : ∃ T : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ ∀ y, (∀ p, p < len y → ent y p ∈ Pw D L) → ∀ P, DatB D L B P y ↔ T P y := by
  obtain ⟨T, hT, e⟩ := fct_sig l hB
  refine ⟨fun P y => P = pair (len y) (snd P) ∧ (Tup Set.univ (NLt 𝔐) (len (snd P)) (snd P) ∧ ∀ f, f < fbd (len y) + P + 1 → ((∃ i, i < len (snd P) ∧ ent (snd P) i = f) ↔ T y f)),
    by unfold fbd; bdd [hT.app2, Fn0.tup nlt_lin, Fn0.snd, Fn0.len, Fn0.ent], fun y hy P => ?_⟩
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h f _ => (h f).trans (e y hy f), fun h f => ?_⟩
  by_cases q : f < fbd (len y) + P + 1
  · exact (h f q).trans (e y hy f).symm
  · refine iff_of_false (fun ⟨i, _, k⟩ => q ?_) fun k => q ?_
    · rw [← k]; exact (lt_succ_le _ _).mpr (((ent_le _ _).trans (snd_le _)).trans le_add_self)
    · exact ((fct_lt k).trans_le le_self_add).trans (lt_succ_self _)

/-! ### Existence, uniqueness, copies -/

/-- **Every increasing tuple of names has a datum.** -/
theorem datB_ex (hB : B ∈ Pw D L) {y : 𝔐.N} (hy : ∀ p, p < len y → ent y p ∈ Pw D L) : ∃ P, DatB D L B P y := by
  obtain ⟨T, hT, e⟩ := fct_sig l hB
  obtain ⟨s, s1, s2⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun f => FctB D L B y f) ((show Sig0 𝔐 fun v : Fin 1 → 𝔐.N => T y (v 0) by bdd [hT.app2]).of_iff fun v => e y hy _) (fun _ _ => Set.mem_univ _) (fbd (len y))
  refine ⟨pair (len y) s, ?_⟩
  unfold DatB; rw [snd_pair]
  exact ⟨rfl, s1, fun f => (s2 f).trans ⟨fun h => h.2, fun h => ⟨fct_lt h, h⟩⟩⟩
end

/-- **There is only one datum.** -/
theorem datB_uniq {D L : Set 𝔐.N} {B y P P' : 𝔐.N} (h : DatB D L B P y) (h' : DatB D L B P' y) : P = P' := by
  rw [h.1, h'.1, (tup_ext nlt_lin h.2.1 h'.2.1 fun z => (h.2.2 z).trans (h'.2.2 z).symm).2]

section
variable {D L : Set 𝔐.N} {B y c P : 𝔐.N}

theorem kinds : ((0 : 𝔐.N) ≠ 1 ∧ (0 : 𝔐.N) ≠ 1 + 1 ∧ (0 : 𝔐.N) ≠ 1 + 1 + 1 ∧ (0 : 𝔐.N) ≠ 1 + 1 + 1 + 1) ∧ ((1 : 𝔐.N) ≠ 1 + 1 ∧ (1 : 𝔐.N) ≠ 1 + 1 + 1 ∧ (1 : 𝔐.N) ≠ 1 + 1 + 1 + 1) ∧
    ((1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 ∧ (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 + 1) ∧ (1 + 1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 + 1 := by
  have a := zero_lt_one' (𝔐 := 𝔐); have b := lt_succ_self (1 : 𝔐.N); have c := lt_succ_self (1 + 1 : 𝔐.N); have d := lt_succ_self (1 + 1 + 1 : 𝔐.N)
  exact ⟨⟨a.ne, (a.trans b).ne, (a.trans (b.trans c)).ne, (a.trans (b.trans (c.trans d))).ne⟩, ⟨b.ne, (b.trans c).ne, (b.trans (c.trans d)).ne⟩, ⟨c.ne, (c.trans d).ne⟩, d.ne⟩

theorem fct_zero {p : 𝔐.N} (hp : p < len y) : FctB D L B y (pair 0 p) ↔ len (ent y p) = 0 := by
  obtain ⟨⟨a, b, c, d⟩, -⟩ := kinds (𝔐 := 𝔐)
  refine ⟨?_, fun h => .inl ⟨p, hp, rfl, h⟩⟩
  rintro (⟨p₁, -, e, h⟩ | ⟨_, -, _, -, _, -, _, -, -, e, -⟩ | ⟨_, -, _, -, -, e, -⟩ | ⟨_, -, _, -, e, -⟩ | ⟨_, -, e, -⟩)
  · rw [(pair_inj e).2]; exact h
  exacts [absurd (pair_inj e).1 a, absurd (pair_inj e).1 b, absurd (pair_inj e).1 c, absurd (pair_inj e).1 d]
theorem fct_eas {p p' q q' : 𝔐.N} (hp : p < len y) (hp' : p' < len y) (hq : q < len y) (hq' : q' < len y) (a : p ≤ p') (b : q ≤ q') : FctB D L B y (pair 1 (pair (pair p p') (pair q q'))) ↔ EasR D L (ent y p) (ent y p') (ent y q) (ent y q') := by
  obtain ⟨⟨k1, -⟩, ⟨k2, k3, k4⟩, -⟩ := kinds (𝔐 := 𝔐)
  refine ⟨?_, fun h => .inr (.inl ⟨p, hp, p', hp', q, hq, q', hq', ⟨a, b⟩, rfl, h⟩)⟩
  rintro (⟨p₁, -, e, h⟩ | ⟨_, -, _, -, _, -, _, -, -, e, h⟩ | ⟨_, -, _, -, -, e, -⟩ | ⟨_, -, _, -, e, -⟩ | ⟨_, -, e, -⟩)
  · exact absurd (pair_inj e).1.symm k1
  · obtain ⟨e1, e2⟩ := pair_inj (pair_inj e).2
    obtain ⟨rfl, rfl⟩ := pair_inj e1; obtain ⟨rfl, rfl⟩ := pair_inj e2; exact h
  exacts [absurd (pair_inj e).1 k2, absurd (pair_inj e).1 k3, absurd (pair_inj e).1 k4]
theorem fct_tig {p q : 𝔐.N} (hp : p < len y) (hq : q < len y) (a : p < q) : FctB D L B y (pair (1 + 1) (pair p q)) ↔ TigR D L (ent y p) (ent y q) := by
  obtain ⟨⟨-, k1, -⟩, ⟨k2, -⟩, ⟨k3, k4⟩, -⟩ := kinds (𝔐 := 𝔐)
  refine ⟨?_, fun h => .inr (.inr (.inl ⟨p, hp, q, hq, a, rfl, h⟩))⟩
  rintro (⟨p₁, -, e, h⟩ | ⟨_, -, _, -, _, -, _, -, -, e, h⟩ | ⟨_, -, _, -, -, e, h⟩ | ⟨_, -, _, -, e, -⟩ | ⟨_, -, e, -⟩)
  · exact absurd (pair_inj e).1.symm k1
  · exact absurd (pair_inj e).1.symm k2
  · obtain ⟨rfl, rfl⟩ := pair_inj (pair_inj e).2; exact h
  exacts [absurd (pair_inj e).1 k3, absurd (pair_inj e).1 k4]
theorem fct_map {p q : 𝔐.N} (hp : p < len y) (hq : q < len y) : FctB D L B y (pair (1 + 1 + 1) (pair p q)) ↔ AddR L B (ent y p) (ent y q) := by
  obtain ⟨⟨-, -, k1, -⟩, ⟨-, k2, -⟩, ⟨k3, -⟩, k4⟩ := kinds (𝔐 := 𝔐)
  refine ⟨?_, fun h => .inr (.inr (.inr (.inl ⟨p, hp, q, hq, rfl, h⟩)))⟩
  rintro (⟨p₁, -, e, h⟩ | ⟨_, -, _, -, _, -, _, -, -, e, h⟩ | ⟨_, -, _, -, -, e, h⟩ | ⟨_, -, _, -, e, h⟩ | ⟨_, -, e, -⟩)
  · exact absurd (pair_inj e).1.symm k1
  · exact absurd (pair_inj e).1.symm k2
  · exact absurd (pair_inj e).1.symm k3
  · obtain ⟨rfl, rfl⟩ := pair_inj (pair_inj e).2; exact h
  · exact absurd (pair_inj e).1 k4
theorem fct_val {q : 𝔐.N} (hq : q < len y) : FctB D L B y (pair (1 + 1 + 1 + 1) q) ↔ ValR D L B (ent y q) := by
  obtain ⟨⟨-, -, -, k1⟩, ⟨-, -, k2⟩, ⟨-, k3⟩, k4⟩ := kinds (𝔐 := 𝔐)
  refine ⟨?_, fun h => .inr (.inr (.inr (.inr ⟨q, hq, rfl, h⟩)))⟩
  rintro (⟨p₁, -, e, h⟩ | ⟨_, -, _, -, _, -, _, -, -, e, h⟩ | ⟨_, -, _, -, -, e, h⟩ | ⟨_, -, _, -, e, h⟩ | ⟨_, -, e, h⟩)
  · exact absurd (pair_inj e).1.symm k1
  · exact absurd (pair_inj e).1.symm k2
  · exact absurd (pair_inj e).1.symm k3
  · exact absurd (pair_inj e).1.symm k4
  · rw [(pair_inj e).2]; exact h

/-- **The tuples with the datum of y are the copies of y.** -/
theorem dat_iff (h : DatB D L B P y) (hc : Tup (Pw D L) (LexL L) (len c) c) : DatB D L B P c ↔ CopB D L B y c := by
  constructor
  · intro k
    have e : len c = len y := (pair_inj (k.1.symm.trans h.1)).1
    have F (f : 𝔐.N) : FctB D L B y f ↔ FctB D L B c f := (h.2.2 f).symm.trans (k.2.2 f)
    refine ⟨e ▸ hc, fun p hp => ?_, fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, fun p hp q hq => ?_, fun q hq => ?_⟩
    · exact (fct_zero hp).symm.trans ((F _).trans (fct_zero (e.symm ▸ hp)))
    · exact (fct_eas hp hp' hq hq' a b).symm.trans ((F _).trans (fct_eas (e.symm ▸ hp) (e.symm ▸ hp') (e.symm ▸ hq) (e.symm ▸ hq') a b))
    · exact (fct_tig hp hq a).symm.trans ((F _).trans (fct_tig (e.symm ▸ hp) (e.symm ▸ hq) a))
    · exact (fct_map hp hq).symm.trans ((F _).trans (fct_map (e.symm ▸ hp) (e.symm ▸ hq)))
    · exact (fct_val hq).symm.trans ((F _).trans (fct_val (e.symm ▸ hq)))
  · intro k
    have e : len c = len y := k.tup.len
    refine ⟨by rw [e]; exact h.1, h.2.1, fun f => (h.2.2 f).trans ?_⟩
    unfold FctB; rw [e]
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
    · exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => k.zero p hp
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' =>
        and_congr_right fun a => and_congr_right fun _ => k.eas p hp p' hp' q hq q' hq' a.1 a.2
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun a => and_congr_right fun _ => k.tig p hp q hq a
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.map p hp q hq
    · exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.val q hq

/-- **If P is the datum of a closed tuple y, the closed tuples with this datum are the copies of y.** -/
theorem occ_copy (l : Lin D L) (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (h : DatB D L B P y) : (ClosedB D L B c ∧ DatB D L B P c) ↔ CopB D L B y c :=
  ⟨fun k => (dat_iff h k.1.tup).mp k.2, fun k => ⟨copB_closed l hB hy k, (dat_iff h (k.tup.len.symm ▸ k.tup)).mpr k⟩⟩
end

/-! ### The same names in a larger order -/

section
variable {D D' L : Set 𝔐.N} (l : Lin D' L) (s : ∀ x, x ∈ D → x ∈ D') {B y P : 𝔐.N}

include s in
theorem pw_up {z : 𝔐.N} (h : z ∈ Pw D L) : z ∈ Pw D' L := ⟨h.1, fun i hi => s _ (h.2.1 i hi), h.2.2⟩
theorem add_dn {x d z : 𝔐.N} (h : AddR L x d z) (hd : IsSeq d) (hz : z ∈ Pw D L) : d ∈ Pw D L := by obtain ⟨k, -, t⟩ := add_tail h hd; exact t.pw hz

include s
theorem tup_abs (hy : ∀ p, p < len y → ent y p ∈ Pw D L) : Tup (Pw D L) (LexL L) (len y) y ↔ Tup (Pw D' L) (LexL L) (len y) y :=
  ⟨fun h => ⟨h.seq, h.len, fun i hi => pw_up s (hy i hi), h.inc⟩, fun h => ⟨h.seq, h.len, hy, h.inc⟩⟩
theorem clsF_abs (hy : ∀ p, p < len y → ent y p ∈ Pw D L) : ClsF D L B y ↔ ClsF D' L B y := and_congr (tup_abs s hy) Iff.rfl
theorem eas_abs {x x' z z' : 𝔐.N} (h : x' ∈ Pw D L) (h' : z' ∈ Pw D L) : EasR D L x x' z z' ↔ EasR D' L x x' z z' :=
  ⟨fun ⟨d, e, d1, e1, d2, e2, le⟩ => ⟨d, e, pw_up s d1, pw_up s e1, d2, e2, le⟩, fun ⟨d, e, d1, e1, d2, e2, le⟩ => ⟨d, e, add_dn d2 d1.1 h, add_dn e2 e1.1 h', d2, e2, le⟩⟩
theorem fct_abs (hy : ∀ p, p < len y → ent y p ∈ Pw D L) (f : 𝔐.N) : FctB D L B y f ↔ FctB D' L B y f := by
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr Iff.rfl ?_)))
  · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' =>
      and_congr_right fun _ => and_congr_right fun _ => eas_abs s (hy p' hp') (hy q' hq')
  · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun ⟨e, h1, h2, h3⟩ => ⟨e, pw_up s h1, h2, h3⟩, fun ⟨e, h1, h2, h3⟩ => ⟨e, add_dn h3 h1.1 (hy q hq), h2, h3⟩⟩
  · exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => ⟨fun ⟨e, h1, h2⟩ => ⟨e, pw_up s h1, h2⟩, fun ⟨e, h1, h2⟩ => ⟨e, add_dn h2 h1.1 (hy q hq), h2⟩⟩
/-- **The datum does not depend on the order around the exponents.** -/
theorem dat_abs (hy : ∀ p, p < len y → ent y p ∈ Pw D L) : DatB D L B P y ↔ DatB D' L B P y :=
  and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun f => by rw [fct_abs s hy f]
end

end LogicUnity.CrossRepo.WeakBase
