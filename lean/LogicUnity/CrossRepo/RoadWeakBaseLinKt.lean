import LogicUnity.CrossRepo.RoadWeakBaseLinTree

/-!
# WEAK BASE: KT(Σ) as a short formula

`ktX` is KT(Σ) written by hand, in the language with pairing, so that a person can read it. Σ has the four constants 0, …, 3 and the four labels 0, …, 3, each with three branches. A tree is a number: `atX i` = ⟨0, i⟩ + 1 for a constant, `ndX j x y z` = ⟨j+1, ⟨x, ⟨y, z⟩+1⟩+1⟩ + 1 for a label with its branches.

* `treeX T`: the set T satisfies the clauses of "t is a tree of Σ". `embX E`: the set E satisfies the clauses of "s embeds in t".
* `ktX`: for all sets T, E, G: if T and E satisfy these clauses and G is a function with values in T, then there are i < j with G(i) embedded in G(j).
* `ktSent`: its translation to the pure language 0, 1, +, ·, <, ∈. `tru_ktSent`: in each model of RCA₀ it says `KT 𝔐 sig4 sig4`. In a model exactly one T and one E satisfy the clauses, also at nonstandard numbers (`treeX_iff`, `embX_iff`).
* `ktSent_nat`: `ktSent` is true in ℕ, by `Four.wqo`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {n k : ℕ}

def v5 : XTm (n+6) := up v4
def v6 : XTm (n+7) := up v5
def v7 : XTm (n+8) := up v6
def v8 : XTm (n+9) := up v7

/-- The code of the constant i. -/
def atX (i : XTm n) : XTm n := xpair 0 i + 1
/-- The code of the tree with label j and branches x, y, z. -/
def ndX (j x y z : XTm n) : XTm n := xpair (j + 1) (xpair x (xpair y z + 1) + 1) + 1
def fourX : XTm n := 1 + 1 + 1 + 1

/-- t ∈ T ↔ (∃ i < 4, t = i) ∨ ∃ j x y z, t = j(x, y, z) ∧ j < 4 ∧ x, y, z ∈ T. -/
def treeX (T : Fin k) : Fml XTm n k :=
  .all (v0 ε T ⟺ .ex (v0 ≺ fourX ⋏ v1 ≐ atX v0) ⋎
    .ex (.ex (.ex (.ex (v4 ≐ ndX v3 v2 v1 v0 ⋏ v3 ≺ fourX ⋏ v2 ε T ⋏ v1 ε T ⋏ v0 ε T)))))

/-- (s, t) ∈ E ↔ (∃ i, s = i ∧ t = i) ∨ ∃ j x y z, t = j(x, y, z) ∧ (s embeds in x, or in y, or in z, or s = j(x′, y′, z′) with x′, y′, z′ embedded in x, y, z). -/
def embX (E : Fin k) : Fml XTm n k :=
  .all (.all (xpair v1 v0 ε E ⟺ .ex (v2 ≐ atX v0 ⋏ v1 ≐ atX v0) ⋎
    .ex (.ex (.ex (.ex (v4 ≐ ndX v3 v2 v1 v0 ⋏ (xpair v5 v2 ε E ⋎ xpair v5 v1 ε E ⋎ xpair v5 v0 ε E ⋎
      .ex (.ex (.ex (v8 ≐ ndX v6 v2 v1 v0 ⋏ xpair v2 v5 ε E ⋏ xpair v1 v4 ε E ⋏ xpair v0 v3 ε E))))))))))

/-- G is a function. -/
def funX (G : Fin k) : Fml XTm n k := .all (.ex (xpair v1 v0 ε G)) ⋏ .all (.all (.all (xpair v2 v1 ε G ⟹ xpair v2 v0 ε G ⟹ v1 ≐ v0)))

/-- **KT(Σ).** The sets are T (2), E (1), G (0). -/
def ktX : Fml XTm 0 0 :=
  .allS (.allS (.allS (treeX 2 ⟹ embX 1 ⟹ funX 0 ⟹ .all (.all (xpair v1 v0 ε 0 ⟹ v0 ε 2)) ⟹
    .ex (.ex (.ex (.ex (v3 ≺ v2 ⋏ xpair v3 v1 ε 0 ⋏ xpair v2 v0 ε 0 ⋏ xpair v1 v0 ε 1)))))))
end

/-- **KT(Σ) as a sentence of the pure language.** -/
def ktSent : Sentence := tr ktX

/-! ### What the formulas say -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

theorem ev_atX (i : XTm n) : ev (atX i) v = atom (ev i v) := by simp only [atX, ev_add, ev_pair, ev_one, ev_zero]; rfl
theorem ev_ndX (j x y z : XTm n) : ev (ndX j x y z) v = node (ev j v) (ev x v) (ev y v) (ev z v) := by simp only [ndX, ev_add, ev_pair, ev_one]; rfl
theorem ev_fourX : ev (fourX : XTm n) v = sig4 := by simp only [fourX, ev_add, ev_one]; rfl

/-- **The clauses for trees have exactly one solution**, the set of the trees of Σ. -/
theorem treeX_iff (T : Fin k) : Sat (treeX T) v V ↔ ∀ t, t ∈ (V T).1 ↔ Tr sig4 sig4 t := by
  simp only [treeX, sat_all, sat_iff, sat_or, sat_and, sat_ex, sat_eq, sat_lt, sat_mem, ev_atX, ev_ndX, ev_fourX, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]
  constructor
  · intro h
    have hT := (V T).2
    refine strong1 (R := fun t => t ∈ (V T).1 ↔ Tr sig4 sig4 t) (by rdd [sig_tr.ap1]) fun t ih => ?_
    rw [h]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, x, y, z, rfl, hj, hx, hy, hz⟩)
      · exact tr_atom.mpr hi
      · have e := node_ne (j := j) (x := x) (y := y) (z := z)
        exact tr_node.mpr ⟨hj, (ih x ((t1_node j x y z).symm.trans_lt (t1_lt e))).mp hx, (ih y ((t2_node j x y z).symm.trans_lt (t2_lt e))).mp hy, (ih z ((t3_node j x y z).symm.trans_lt (t3_lt e))).mp hz⟩
    · intro k
      rcases tr_cases k with ⟨i, hi, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
      · exact .inl ⟨i, hi, rfl⟩
      · have e := node_ne (j := j) (x := x) (y := y) (z := z)
        exact .inr ⟨j, x, y, z, rfl, hj, (ih x ((t1_node j x y z).symm.trans_lt (t1_lt e))).mpr hx, (ih y ((t2_node j x y z).symm.trans_lt (t2_lt e))).mpr hy, (ih z ((t3_node j x y z).symm.trans_lt (t3_lt e))).mpr hz⟩
  · intro h t
    simp only [h]
    constructor
    · intro k
      rcases tr_cases k with ⟨i, hi, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
      · exact .inl ⟨i, hi, rfl⟩
      · exact .inr ⟨j, x, y, z, rfl, hj, hx, hy, hz⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, x, y, z, rfl, k⟩)
      · exact tr_atom.mpr hi
      · exact tr_node.mpr k

/-- The clauses of `embX` for the relation R. -/
def EmbCl (R : 𝔐.N → 𝔐.N → Prop) (s t : 𝔐.N) : Prop :=
  (∃ i, s = atom i ∧ t = atom i) ∨ ∃ j x y z, t = node j x y z ∧ (R s x ∨ R s y ∨ R s z ∨ ∃ x' y' z', s = node j x' y' z' ∧ R x' x ∧ R y' y ∧ R z' z)
theorem emb_cl (s t : 𝔐.N) : Emb s t ↔ EmbCl Emb s t := by
  constructor
  · intro h
    rcases emb_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨tl t, b.trans a, a⟩
    · exact .inr ⟨_, _, _, _, a, by rw [a] at h; exact emb_node.mp h⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨j, x, y, z, rfl, h⟩)
    · exact emb_atom.mpr rfl
    · exact emb_node.mpr h
theorem embCl_congr {R R' : 𝔐.N → 𝔐.N → Prop} {s t : 𝔐.N} (h : ∀ x, x < t → ∀ s, R s x ↔ R' s x) : EmbCl R s t ↔ EmbCl R' s t := by
  refine or_congr_right (exists_congr fun j => exists_congr fun x => exists_congr fun y => exists_congr fun z => and_congr_right fun e => ?_)
  subst e
  have e := node_ne (j := j) (x := x) (y := y) (z := z)
  have hx := h x ((t1_node j x y z).symm.trans_lt (t1_lt e))
  have hy := h y ((t2_node j x y z).symm.trans_lt (t2_lt e))
  have hz := h z ((t3_node j x y z).symm.trans_lt (t3_lt e))
  simp only [hx, hy, hz]

/-- **The clauses for the embedding have exactly one solution**, the relation `Emb`. -/
theorem embX_iff (E : Fin k) : Sat (embX E) v V ↔ ∀ s t, RCA0.pair s t ∈ (V E).1 ↔ Emb s t := by
  have c : Sat (embX E) v V ↔ ∀ s t, RCA0.pair s t ∈ (V E).1 ↔ EmbCl (fun s t => RCA0.pair s t ∈ (V E).1) s t := by
    simp only [embX, sat_all, sat_iff, sat_or, sat_and, sat_ex, sat_eq, sat_mem, ev_atX, ev_ndX, ev_pair, v8, v7, v6, v5, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl
  rw [c]
  constructor
  · intro h
    have hE := (V E).2
    have key : ∀ t s, RCA0.pair s t ∈ (V E).1 ↔ Emb s t := by
      refine strong2 (R := fun t s => RCA0.pair s t ∈ (V E).1 ↔ Emb s t) (by rdd [sig_emb.ap2]) fun t ih s => ?_
      rw [h, emb_cl]; exact embCl_congr ih
    exact fun s t => key t s
  · intro h s t
    simp only [h]; exact emb_cl s t

theorem sat_funX (G : Fin k) : Sat (funX G) v V ↔ IsFun (V G).1 := by
  simp only [funX, sat_and, sat_all, sat_ex, sat_imp, sat_mem, sat_eq, ev_pair, v2_eq, v1_eq, ev_up, ev_v0]
  exact ⟨fun h => ⟨(V G).2, h.1, h.2⟩, fun h => ⟨h.2, h.3⟩⟩

theorem sat_ktX : Sat ktX (nil (α := 𝔐.N)) nil ↔ KT 𝔐 sig4 sig4 := by
  have c : Sat ktX (nil (α := 𝔐.N)) nil ↔ ∀ T E G : 𝔐.sets, (∀ t, t ∈ T.1 ↔ Tr sig4 sig4 t) → (∀ s t, RCA0.pair s t ∈ E.1 ↔ Emb s t) → IsFun G.1 → (∀ n x, RCA0.pair n x ∈ G.1 → x ∈ T.1) →
      ∃ i j x y, i < j ∧ RCA0.pair i x ∈ G.1 ∧ RCA0.pair j y ∈ G.1 ∧ RCA0.pair x y ∈ E.1 := by
    simp only [ktX, sat_allS, sat_all, sat_imp, sat_and, sat_ex, sat_lt, sat_mem, treeX_iff, embX_iff, sat_funX, ev_pair, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl
  rw [c]
  constructor
  · intro h G g k
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h ⟨{t | Tr sig4 sig4 t}, set0 sig_tr⟩ ⟨relSet Emb, relSet_mem sig_emb⟩ ⟨G, g.mem⟩ (fun _ => Iff.rfl) (fun _ _ => mem_relSet) g fun n x m => by have := k n; rwa [g.val_eq.mpr m] at this
    exact ⟨i, j, l, by rw [g.val_eq.mpr a, g.val_eq.mpr b]; exact mem_relSet.mp e⟩
  · intro h T E G hT hE g k
    obtain ⟨i, j, l, e⟩ := h G.1 g fun n => (hT _).mp (k n _ (g.pair_val n))
    exact ⟨i, j, _, _, l, g.pair_val i, g.pair_val j, (hE _ _).mpr e⟩
end

/-- **KT(Σ)**, by the short formula. -/
def dKt : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => KT 𝔐 sig4 sig4 := .ofX ktX fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_ktX
/-- **What `ktSent` says in a model of RCA₀.** -/
theorem tru_ktSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktSent ↔ KT 𝔐 sig4 sig4 := dKt.tru_iff 𝔐

/-- On ℕ, KT(Σ) is the theorem `Four.wqo`. -/
theorem kt_nat : KT standard sig4 sig4 := Std.kt_std.mpr PointerCover.Stack.Four.wqo
/-- **`ktSent` is true in ℕ.** -/
theorem ktSent_nat : Tru standard ktSent := (tru_ktSent standard).mpr kt_nat

end LogicUnity.CrossRepo.WeakBase.Uni
