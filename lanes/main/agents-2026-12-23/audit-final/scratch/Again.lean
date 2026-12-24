import RoadWeakBaseMain
/-!
# The main theorem written again, in the pure language 0, 1, +, ·, <, ∈

Written from PROOF.md, 1.4, not from `ktX`. Differences: no language with pairing and no translation; the clauses are split by the form of the tree, and the embedding is fixed only on trees; T and E stand under ∃, not under ∀; the well-order is one formula in two formulas γ ("U is a canonical code") and l ("U is before V"), which may be ANY formulas with the right meaning.
-/
namespace LogicUnity.CrossRepo.WeakBase.Again
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {n k : ℕ}
def a5 : Tm (n+6) := up v4
def a6 : Tm (n+7) := up a5
/-- ⟨0,i⟩ + 1, the constant a_i. -/
def cst (i : Tm n) : Tm n := .add (tpair .zero i) .one
/-- ⟨j+1, ⟨x, ⟨y,z⟩+1⟩+1⟩ + 1, the tree b_j(x,y,z). -/
def brn (j x y z : Tm n) : Tm n := .add (tpair (.add j .one) (.add (tpair x (.add (tpair y z) .one)) .one)) .one
def four : Tm n := .add (.add (.add .one .one) .one) .one

/-- T contains the constants, is closed under the four symbols, and contains nothing else. -/
def trees (T : Fin k) : Fml Tm n k :=
  .all (v0 ≺ four ⟹ cst v0 ε T) ⋏
  .all (.all (.all (.all (v3 ≺ four ⟹ v2 ε T ⟹ v1 ε T ⟹ v0 ε T ⟹ brn v3 v2 v1 v0 ε T)))) ⋏
  .all (v0 ε T ⟹ (.ex (v0 ≺ four ⋏ v1 ≐ cst v0) ⋎ .ex (.ex (.ex (.ex (v3 ≺ four ⋏ v2 ε T ⋏ v1 ε T ⋏ v0 ε T ⋏ v4 ≐ brn v3 v2 v1 v0))))))

/-- For trees s: s ⊴ a_i iff s = a_i; s ⊴ b_j(x,y,z) iff s ⊴ x or s ⊴ y or s ⊴ z, or s = b_j(x′,y′,z′) with x′ ⊴ x, y′ ⊴ y, z′ ⊴ z, for trees x, y, z. -/
def embeds (T E : Fin k) : Fml Tm n k :=
  .all (.all (v1 ε T ⟹ v0 ≺ four ⟹ (tpair v1 (cst v0) ε E ⟺ v1 ≐ cst v0))) ⋏
  .all (.all (.all (.all (.all (v4 ε T ⟹ v3 ≺ four ⟹ v2 ε T ⟹ v1 ε T ⟹ v0 ε T ⟹
    (tpair v4 (brn v3 v2 v1 v0) ε E ⟺ tpair v4 v2 ε E ⋎ tpair v4 v1 ε E ⋎ tpair v4 v0 ε E ⋎
      .ex (.ex (.ex (up (up (up v4)) ≐ brn (up (up (up v3))) v2 v1 v0 ⋏ tpair v2 (up (up (up v2))) ε E ⋏ tpair v1 (up (up (up v1))) ε E ⋏ tpair v0 (up (up (up v0))) ε E)))))))))

/-- KT(Σ). T = 2, E = 1, the sequence = 0. -/
def kt : Sentence :=
  .exS (.exS (trees 1 ⋏ embeds 1 0 ⋏
    .allS (.all (.ex (tpair v1 v0 ε 0)) ⟹ .all (.all (.all (tpair v2 v1 ε 0 ⟹ tpair v2 v0 ε 0 ⟹ v1 ≐ v0))) ⟹ .all (.all (tpair v1 v0 ε 0 ⟹ v0 ε 2)) ⟹
      .ex (.ex (.ex (.ex (v3 ≺ v2 ⋏ tpair v3 v1 ε 0 ⋏ tpair v2 v0 ε 0 ⋏ tpair v1 v0 ε 1)))))))

/-- γ and l with terms for their variables, in any context. -/
def at1 (γ : Fml Tm 1 0) (t : Tm n) : Fml Tm n k := γ.sub (fun _ => t) Fin.elim0
def at2 (l : Fml Tm 2 0) (s t : Tm n) : Fml Tm n k := l.sub (Fin.cons s fun _ => t) Fin.elim0

/-- "{U | γ} with l is a well-order": irreflexive, transitive, total, and there is no set that is a function on the numbers with values in γ and with F(n+1) before F(n) for all n. -/
def wo (γ : Fml Tm 1 0) (l : Fml Tm 2 0) : Sentence :=
  .all (at1 γ v0 ⟹ ∼(at2 l v0 v0)) ⋏
  .all (.all (.all (at1 γ v2 ⟹ at1 γ v1 ⟹ at1 γ v0 ⟹ at2 l v2 v1 ⟹ at2 l v1 v0 ⟹ at2 l v2 v0))) ⋏
  .all (.all (at1 γ v1 ⟹ at1 γ v0 ⟹ (at2 l v1 v0 ⋎ v1 ≐ v0 ⋎ at2 l v0 v1))) ⋏
  ∼(.exS (.all (.ex (tpair v1 v0 ε 0)) ⋏ .all (.all (.all (tpair v2 v1 ε 0 ⟹ tpair v2 v0 ε 0 ⟹ v1 ≐ v0))) ⋏
    .all (.all (tpair v1 v0 ε 0 ⟹ at1 γ v0)) ⋏ .all (.all (.all (tpair v2 v1 ε 0 ⟹ tpair (.add v2 .one) v0 ε 0 ⟹ at2 l v0 v1)))))
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

theorem ev_cst (i : Tm n) : ev (cst i) v = atom (ev i v) := by simp only [cst, tev_add, tev_pair, tev_one, tev_zero]; rfl
theorem ev_brn (j x y z : Tm n) : ev (brn j x y z) v = node (ev j v) (ev x v) (ev y v) (ev z v) := by simp only [brn, tev_add, tev_pair, tev_one]; rfl
theorem ev_four : ev (four : Tm n) v = sig4 := by simp only [four, tev_add, tev_one]; rfl

theorem sat_trees (T : Fin k) : Sat (trees T) v V ↔ ∀ t, t ∈ (V T).1 ↔ Tr sig4 sig4 t := by
  rw [← treeX_iff (v := v)]
  simp only [trees, treeX, sat_all, sat_iff, sat_imp, sat_or, sat_and, sat_ex, sat_eq, sat_lt, sat_mem, ev_cst, ev_brn, ev_four, ev_atX, ev_ndX, ev_fourX, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]
  constructor
  · rintro ⟨a, b, c⟩ t
    refine ⟨fun h => (c t h).imp id fun ⟨j, x, y, z, hj, hx, hy, hz, e⟩ => ⟨j, x, y, z, e, hj, hx, hy, hz⟩, ?_⟩
    rintro (⟨i, hi, rfl⟩ | ⟨j, x, y, z, rfl, hj, hx, hy, hz⟩)
    exacts [a i hi, b j x y z hj hx hy hz]
  · intro h
    exact ⟨fun i hi => (h _).mpr (.inl ⟨i, hi, rfl⟩), fun j x y z hj hx hy hz => (h _).mpr (.inr ⟨j, x, y, z, rfl, hj, hx, hy, hz⟩),
      fun t k => ((h t).mp k).imp id fun ⟨j, x, y, z, e, hj, hx, hy, hz⟩ => ⟨j, x, y, z, hj, hx, hy, hz, e⟩⟩

theorem sat_embeds (T E : Fin k) (hT : ∀ t, t ∈ (V T).1 ↔ Tr sig4 sig4 t) : Sat (embeds T E) v V ↔ ∀ s t, Tr sig4 sig4 s → Tr sig4 sig4 t → (RCA0.pair s t ∈ (V E).1 ↔ Emb s t) := by
  simp only [embeds, sat_all, sat_iff, sat_imp, sat_or, sat_and, sat_ex, sat_eq, sat_lt, sat_mem, ev_cst, ev_brn, ev_four, tev_pair, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0, hT]
  constructor
  · rintro ⟨a, b⟩
    have hE := (V E).2
    have key : ∀ t s, Tr sig4 sig4 s → Tr sig4 sig4 t → (RCA0.pair s t ∈ (V E).1 ↔ Emb s t) := by
      refine strong2 (R := fun t s => Tr sig4 sig4 s → Tr sig4 sig4 t → (RCA0.pair s t ∈ (V E).1 ↔ Emb s t)) (by rdd [sig_emb.ap2, sig_tr.ap1]) fun t ih s hs ht => ?_
      rcases tr_cases ht with ⟨i, hi, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
      · rw [a s i hs hi, emb_atom]
      · have e := node_ne (j := j) (x := x) (y := y) (z := z)
        have lx := (t1_node j x y z).symm.trans_lt (t1_lt e)
        have ly := (t2_node j x y z).symm.trans_lt (t2_lt e)
        have lz := (t3_node j x y z).symm.trans_lt (t3_lt e)
        rw [b s j x y z hs hj hx hy hz, emb_node, ih x lx s hs hx, ih y ly s hs hy, ih z lz s hs hz]
        refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun x' => exists_congr fun y' => exists_congr fun z' => and_congr_right fun q => ?_)))
        obtain ⟨-, h1, h2, h3⟩ := tr_node.mp (q ▸ hs)
        rw [ih x lx x' h1 hx, ih y ly y' h2 hy, ih z lz z' h3 hz]
    exact fun s t => key t s
  · intro h
    refine ⟨fun s i hs hi => (h _ _ hs (tr_atom.mpr hi)).trans emb_atom, fun s j x y z hs hj hx hy hz => ?_⟩
    rw [h _ _ hs (tr_node.mpr ⟨hj, hx, hy, hz⟩), emb_node, h _ _ hs hx, h _ _ hs hy, h _ _ hs hz]
    refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun x' => exists_congr fun y' => exists_congr fun z' => and_congr_right fun q => ?_)))
    obtain ⟨-, h1, h2, h3⟩ := tr_node.mp (q ▸ hs)
    rw [h _ _ h1 hx, h _ _ h2 hy, h _ _ h3 hz]

/-- The two forms of KT(Σ) agree in every model of RCA₀. -/
theorem tru_kt (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 kt ↔ Tru 𝔐 ktSent := by
  rw [(rca_main.2.2 𝔐).1]
  have c : Tru 𝔐 kt ↔ ∃ T E : 𝔐.sets, (∀ t, t ∈ T.1 ↔ Tr sig4 sig4 t) ∧ (∀ s t, Tr sig4 sig4 s → Tr sig4 sig4 t → (RCA0.pair s t ∈ E.1 ↔ Emb s t)) ∧
      ∀ G : 𝔐.sets, (∀ n, ∃ x, RCA0.pair n x ∈ G.1) → (∀ n x y, RCA0.pair n x ∈ G.1 → RCA0.pair n y ∈ G.1 → x = y) → (∀ n x, RCA0.pair n x ∈ G.1 → x ∈ T.1) →
        ∃ i j x y, i < j ∧ RCA0.pair i x ∈ G.1 ∧ RCA0.pair j y ∈ G.1 ∧ RCA0.pair x y ∈ E.1 := by
    simp only [Tru, kt, sat_exS, sat_and, sat_trees]
    refine exists_congr fun T => exists_congr fun E => and_congr_right fun hT => ?_
    rw [sat_embeds 1 0 hT]
    refine and_congr Iff.rfl ?_
    simp only [sat_allS, sat_all, sat_imp, sat_and, sat_ex, sat_eq, sat_lt, sat_mem, tev_pair, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl
  rw [c]
  constructor
  · rintro ⟨T, E, hT, hE, h⟩ G m u t
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h ⟨G, m⟩ (fun n => (u n).exists) (fun n _ _ a b => (u n).unique a b) fun n x k => (hT x).mpr (t n x k)
    exact ⟨i, j, x, y, l, a, b, (hE _ _ (t _ _ a) (t _ _ b)).mp e⟩
  · intro h
    refine ⟨⟨{t | Tr sig4 sig4 t}, set0 sig_tr⟩, ⟨relSet Emb, relSet_mem sig_emb⟩, fun _ => Iff.rfl, fun _ _ _ _ => mem_relSet, fun G a b t => ?_⟩
    obtain ⟨i, j, x, y, l, p, q, e⟩ := h G.1 G.2 (fun n => (a n).elim fun x hx => ⟨x, hx, fun y hy => b n y x hy hx⟩) t
    exact ⟨i, j, x, y, l, p, q, mem_relSet.mpr e⟩

theorem tru_wo (γ : Fml Tm 1 0) (l : Fml Tm 2 0) (hγ : ∀ U : 𝔐.N, Sat γ (fun _ => U) (nil (α := 𝔐.sets)) ↔ Cod U) (hl : ∀ U W : 𝔐.N, Sat l (Fin.cons U fun _ => W) (nil (α := 𝔐.sets)) ↔ cLt U W) : Tru 𝔐 (wo γ l) ↔ Tru 𝔐 codSent := by
  have s1 {n k : ℕ} (t : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (at1 γ t) v V ↔ Cod (ev t v) := by
    rw [at1, sat_sub, ← hγ]; exact iff_of_eq (by congr 1; exact nil_eq _)
  have s2 {n k : ℕ} (s t : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (at2 l s t) v V ↔ cLt (ev s v) (ev t v) := by
    rw [at2, sat_sub, ← hl]; refine iff_of_eq ?_; congr 1
    · funext i; exact Fin.cases rfl (fun _ => rfl) i
    · exact nil_eq _
  rw [(rca_main.2.2 𝔐).2.2, (rca_main.2.2 𝔐).2.1]
  simp only [Tru, wo, sat_and, sat_all, sat_imp, sat_not, sat_or, sat_exS, sat_ex, sat_eq, sat_mem, s1, s2, tev_pair, tev_add, tev_one, v2_eq, v1_eq, ev_up, ev_v0, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_)))
  constructor
  · rintro ⟨F, a, b, c, d⟩
    exact ⟨F.1, F.2, fun n => (a n).elim fun x hx => ⟨x, hx, fun y hy => b n y x hy hx⟩, c, d⟩
  · rintro ⟨F, m, u, c, d⟩
    exact ⟨⟨F, m⟩, fun n => (u n).exists, fun n _ _ a b => (u n).unique a b, c, d⟩
end

/-- **The main theorem again**: for ANY two formulas that say "canonical code" and "before" in every model of RCA₀, RCA₀ derives "KT(Σ) implies: a well-order". -/
theorem main_again (γ : Fml Tm 1 0) (l : Fml Tm 2 0) (hγ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (U : 𝔐.N), Sat γ (fun _ => U) (nil (α := 𝔐.sets)) ↔ Cod U)
    (hl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (U W : 𝔐.N), Sat l (Fin.cons U fun _ => W) (nil (α := 𝔐.sets)) ↔ cLt U W) : Prv RCA (kt ⟹ wo γ l) := by
  refine prv_iff.{0}.mpr fun 𝔐 m => ?_
  have h := prv_iff.{0}.mp rca_main.2.1 𝔐 m
  haveI := rca_iff.mp m
  rw [Tru, sat_imp] at h ⊢
  exact fun w => (tru_wo γ l (hγ 𝔐) (hl 𝔐)).mpr (h ((tru_kt 𝔐).mp w))
/-- There are such formulas. -/
theorem main_again' : Prv RCA (kt ⟹ wo dCod.φ dcLt.φ) := main_again _ _ (fun 𝔐 _ U => dCod.sat 𝔐 _ _) (fun 𝔐 _ U W => dcLt.sat 𝔐 _ _)
/-- The two forms of KT(Σ) are provably equivalent. -/
theorem kt_same : Prv RCA (kt ⟺ ktSent) := prv_iff.{0}.mpr fun 𝔐 m => by haveI := rca_iff.mp m; exact sat_iff.mpr (tru_kt 𝔐)
/-- On ℕ it is true, so the hypothesis is not absurd. -/
theorem kt_true : Tru standard kt := (tru_kt standard).mpr ktSent_nat
end LogicUnity.CrossRepo.WeakBase.Again
#print axioms LogicUnity.CrossRepo.WeakBase.Again.main_again
#print axioms LogicUnity.CrossRepo.WeakBase.Again.main_again'
#print axioms LogicUnity.CrossRepo.WeakBase.Again.kt_same
