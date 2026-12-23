import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdRec
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpLang

/-!
# A level with order, addition and multiplication that passes the test

The level `prd`. The points are the points of the iterates of (order, +, ·) on a regular uncountable θ along all well-orders I. There are seven relations:
x < y, x + y = z, x·y = z, "x is indecomposable for sums", "x is indecomposable for products", "x is closed" and x^m = y for letters x and marks m.

* `prd_passes`: **this level passes the test**, for all these worlds. No large cardinal is used.
* `prd_lang`: it is a level of a finite language. `prd_common`: two worlds embed in one.
* `prd_test`: the comparison is one primitive recursive program for all worlds.

Warnings. (1) The patterns are the ones with `Good`: every point is decomposed into letters by sums and products of the pattern, the order of the letters is decided,
"closed" and powers are for letters only, exponents are given marks, and a pattern with powers contains ω, ω^ω and ω^(ω^ω). (2) Every point without a seed is a
constant of the level (`MainBenchPrdConst`), so for these points recovery says that the relations generate them.
(3) The relation x^m = y names the letters without a seed, each by finitely many steps from ω.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren nf nlt)
open LogicUnity.CrossRepo.MainMeasSum (plus pt Tm nrm pt_eq_iff nrm_idem)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In nmA pts)
open LogicUnity.CrossRepo.MainMeasExp (IsFull isFull_iff isFull_primrec patx Cop IsLeast' leastOf leastOf_iff)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd

set_option autoImplicit false

universe u v w

abbrev PPat : Type := {D : Dat // MainMeasPrd.Good D}

instance : Primcodable PPat := Primcodable.subtype MainMeasPrd.good_primrec

set_option linter.checkUnivs false in
/-- **Patterns with order, sums, products and powers by marks.** -/
noncomputable def prd : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := PPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (times w.reg w.unc).Iter w.I
  Copy D w x := CopT w.reg w.unc D.1 x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ N, g (ptx w.reg w.unc N) = ptx w'.reg w'.unc (rnx σ N)

/-- The translation of a pattern. -/
def toP (D : PPat) : DPat := ⟨MainMeasPrd.tr D.1, MainMeasPrd.tr_full D.2⟩

theorem toP_primrec : Primrec toP :=
  Primrec.subtype_mk (hp := isFull_primrec) (MainMeasPrd.tr_primrec.comp (Primrec.subtype_val (hp := MainMeasPrd.good_primrec)))

theorem prd_occurs (w : Iterate.{u, v}) (D : PPat) : prd.Occurs D w ↔ decomp.Occurs (toP D) w := MainMeasPrd.occ_tr w.reg w.unc (I := w.I) D.2

/-- **Which patterns occur is decidable.** -/
theorem prd_occ (w : Iterate.{u, v}) : prd.Occ w := by
  obtain ⟨d, hd⟩ := decomp_occ w
  exact computablePred_of (hd.comp toP_primrec.to_comp) fun D => decide_eq_true_iff.trans (prd_occurs w D).symm

/-! ### Least copies and their comparison -/

/-- The letters of a copy of the translation. -/
theorem letters {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {D : Dat} (G : MainMeasPrd.Good D)
    {z : Fin (MainMeasPrd.tr D).1 → (plus r h).Iter I} (Z : Cop r h (patx (MainMeasPrd.tr D)) z) :
    ∃ t : ℕ → Nm I, ∀ a, nf (t a) = t a ∧ ∀ l : a < (MainMeasPrd.tr D).1, Lr D a → z ⟨a, l⟩ = pt r h [t a] := by
  obtain ⟨-, t, L, rfl⟩ := of_tr r h G Z
  exact ⟨t, fun a => ⟨L.1 a, fun _ l => yv_lr r h G l⟩⟩

/-- **The program finds the letters of the least copy along ω.** -/
theorem lt'_right {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {D : Dat} (G : MainMeasPrd.Good D) {z : Fin (MainMeasPrd.tr D).1 → (plus r h).Iter ℕ}
    (Z : IsLeast' r h (patx (MainMeasPrd.tr D)) z) {a : ℕ} (l : a < (MainMeasPrd.tr D).1) (la : Lr D a) :
    nf (lt' D a) = lt' D a ∧ z ⟨a, l⟩ = pt r h [lt' D a] := by
  obtain ⟨t, H⟩ := letters r h G Z.1
  obtain ⟨n, e⟩ := H a
  obtain ⟨v, ev⟩ := (leastOf_iff r h (MainMeasPrd.tr D)).2 ⟨z, Z⟩
  have ez : z ⟨a, l⟩ = pt r h (nmA v a) := congrFun (MainMeasExp.least_unique r h Z ((leastOf_iff r h (MainMeasPrd.tr D)).1 v ev)) ⟨a, l⟩
  have e1 := (pt_eq_iff r h _ _).mp (ez.symm.trans (e l la))
  have e2 : nrm [t a] = [nf (t a)] := rfl
  have : lt' D a = t a := by
    rw [lt', ev, Option.getD_some, e1, e2, n]; rfl
  rw [this]; exact ⟨n, e l la⟩

/-- New numbers for the letters of a word. -/
theorem sub_re {K : Type*} {τ t : ℕ → Nm K} {f : ℕ → ℕ} (H : ∀ k, τ (f k) = t k) (W : Wd) : MainMeasPrd.sub τ (W.map (List.map f)) = MainMeasPrd.sub t W := by
  rw [MainMeasPrd.sub, MainMeasPrd.sub, List.map_map]
  refine List.map_congr_left fun L _ => ?_
  rw [Function.comp_apply, List.map_map]
  exact List.map_congr_left fun k _ => H k

theorem even_if {A : Sort*} (f g : ℕ → A) (k : ℕ) : (if (2*k) % 2 = 0 then f (2*k/2) else g (2*k/2)) = f k := by
  rw [if_pos (by omega), show 2*k/2 = k by omega]

theorem odd_if {A : Sort*} (f g : ℕ → A) (k : ℕ) : (if (2*k+1) % 2 = 0 then f ((2*k+1)/2) else g ((2*k+1)/2)) = g k := by
  rw [if_neg (by omega), show (2*k+1)/2 = k by omega]

/-- The comparison of names. -/
def prdTest (q : (PPat × ℕ) × (PPat × ℕ)) : Bool := !cmpx (nmT q.2.1.1 q.2.2) (nmT q.1.1.1 q.1.2)

theorem prdTest_primrec : Primrec prdTest := by
  have nm : Primrec fun p : PPat × ℕ => nmT p.1.1 p.2 :=
    nmT_primrec.comp ((Primrec.subtype_val (hp := MainMeasPrd.good_primrec)).comp Primrec.fst) Primrec.snd
  exact Primrec.not.comp ((cmpx_primrec Primrec.nat_lt).comp (nm.comp Primrec.snd) (nm.comp Primrec.fst))

/-- **`prdTest` compares the points of the least copies, in all worlds.** -/
theorem prd_test (w : Iterate.{u, v}) : prd.Tests prdTest w := by
  intro D D' o o'
  obtain ⟨θ, r, h, I⟩ := w
  obtain ⟨F, l, hF⟩ := world_least r h I
  have o1 := (prd_occurs ⟨θ, r, h, I⟩ D).mp o
  have o2 := (prd_occurs ⟨θ, r, h, I⟩ D').mp o'
  obtain ⟨t, ht⟩ := letters r h D.2 (l (toP D) o1).1
  obtain ⟨t', ht'⟩ := letters r h D'.2 (l (toP D') o2).1
  have M := least_tr r h D.2 (l (toP D) o1) fun a la k => ⟨(ht a).1, (ht a).2 la k⟩
  have M' := least_tr r h D'.2 (l (toP D') o2) fun a la k => ⟨(ht' a).1, (ht' a).2 la k⟩
  refine ⟨_, _, M, M', fun a b => ?_⟩
  -- the letters of two least copies compare as along ω
  have two {C C' : PPat} (p : decomp.Occurs (toP C) ⟨θ, r, h, I⟩) (p' : decomp.Occurs (toP C') ⟨θ, r, h, I⟩) {s s' : ℕ → Nm I}
      (hs : ∀ a, nf (s a) = s a ∧ ∀ l : a < (toP C).1.1, Lr C.1 a → F (toP C) p ⟨a, l⟩ = pt r h [s a])
      (hs' : ∀ a, nf (s' a) = s' a ∧ ∀ l : a < (toP C').1.1, Lr C'.1 a → F (toP C') p' ⟨a, l⟩ = pt r h [s' a])
      {a b : ℕ} (ha : Lr C.1 a) (hb : Lr C'.1 b) : nlt (s' b) (s a) = true ↔ nlt (lt' C'.1 b) (lt' C.1 a) = true := by
    obtain ⟨x, y, hx, hy, e⟩ := hF (toP C) (toP C') p p'
    have la : a < (toP C).1.1 := by have := C.2.lr_lt ha; change a < C.1.1 + kp C.1; omega
    have lb : b < (toP C').1.1 := by have := C'.2.lr_lt hb; change b < C'.1.1 + kp C'.1; omega
    obtain ⟨n1, e1⟩ := lt'_right r h C.2 hx la ha
    obtain ⟨n2, e2⟩ := lt'_right r h C'.2 hy lb hb
    have := e ⟨a, la⟩ ⟨b, lb⟩
    rw [(hs a).2 la ha, (hs' b).2 lb hb] at this
    rw [← pt_nlt r h (hs' b).1 (hs a).1, ← pt_nlt r h n2 n1, ← e1, ← e2]
    exact this
  -- both words with the letters of both patterns
  let τ (k : ℕ) : Nm I := if k % 2 = 0 then t (k/2) else t' (k/2)
  let τ' (k : ℕ) : Nm ℕ := if k % 2 = 0 then lt' D.1 (k/2) else lt' D'.1 (k/2)
  let S (k : ℕ) : Prop := if k % 2 = 0 then Lr D.1 (k/2) else Lr D'.1 (k/2)
  have key := tst_tr (τ := τ) (τ' := τ') (S := S) (fun i j hi hj => ?_)
    (w := fun k => if k = 0 then (wo D'.1 b).map (List.map fun k => 2*k+1) else (wo D.1 a).map (List.map fun k => 2*k)) (c := (0, 0, 1, 0)) ?_
  · have e1 : sub τ ((wo D'.1 b).map (List.map fun k => 2*k+1)) = sub t' (wo D'.1 b) := by
      exact sub_re (fun k => odd_if t t' k) _
    have e2 : sub τ ((wo D.1 a).map (List.map fun k => 2*k)) = sub t (wo D.1 a) := by
      exact sub_re (fun k => even_if t t' k) _
    have e3 : sub τ' ((wo D'.1 b).map (List.map fun k => 2*k+1)) = nmT D'.1 b := by
      exact sub_re (fun k => odd_if (lt' D.1) (lt' D'.1) k) _
    have e4 : sub τ' ((wo D.1 a).map (List.map fun k => 2*k)) = nmT D.1 a := by
      exact sub_re (fun k => even_if (lt' D.1) (lt' D'.1) k) _
    change cmpx (sub τ ((wo D'.1 b).map _)) (sub τ ((wo D.1 a).map _)) = true ↔ cmpx (sub τ' ((wo D'.1 b).map _)) (sub τ' ((wo D.1 a).map _)) = true at key
    rw [e1, e2, e3, e4, cmpx_iff r h] at key
    change (!cmpx (nmT D'.1 b) (nmT D.1 a)) = true ↔ vx r h D.1 t a ≤ vx r h D'.1 t' b
    rw [← not_lt, Bool.not_eq_true', ← Bool.not_eq_true, ← key]; rfl
  · simp only [S] at hi hj
    simp only [τ, τ']
    split_ifs at hi hj ⊢
    · exact two o1 o1 ht ht hj hi
    · exact two o2 o1 ht' ht hj hi
    · exact two o1 o2 ht ht' hj hi
    · exact two o2 o2 ht' ht' hj hi
  · have m1 : ∀ L ∈ (wo D'.1 b).map (List.map fun k => 2*k+1), ∀ k ∈ L, S k := by
      intro L hL k hk
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact (iff_of_eq (odd_if (Lr D.1) (Lr D'.1) i)).mpr (wo_lr D'.2 b.2 K hK i hi)
    have m2 : ∀ L ∈ (wo D.1 a).map (List.map fun k => 2*k), ∀ k ∈ L, S k := by
      intro L hL k hk
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact (iff_of_eq (even_if (Lr D.1) (Lr D'.1) i)).mpr (wo_lr D.2 a.2 K hK i hi)
    intro k _
    by_cases c : k = 0
    · rw [if_pos c]; exact m1
    · rw [if_neg c]; exact m2

/-- **One comparison of names for all worlds.** -/
theorem prd_uniform : (prd.{u, v}).Uniform := ⟨prdTest, prdTest_primrec.to_comp, prd_test⟩

/-- **Recovery**: the maps that carry copies to copies are the shifts. -/
theorem prd_recover (w w' : Iterate.{u, v}) : prd.Recover w w' := by
  intro g
  constructor
  · intro H
    exact MainMeasPrd.rigid w.reg w.unc w'.reg w'.unc fun D G x hx => H ⟨D, G⟩ x hx
  · rintro ⟨σ, hσ, e⟩ D x hx
    exact copy_ren w.reg w.unc w'.reg w'.unc D.2 hσ e hx

/-- **A level with order, addition and multiplication, with finitely many relations, that passes the test**, for all regular uncountable θ and all
well-orders of the indices. -/
theorem prd_passes : (prd.{u, v}).Passes := Level.passes_of prd_occ prd_uniform prd_recover

/-- Any two worlds embed in one world. -/
theorem prd_common : (prd.{u, v}).Common := by
  intro w w'
  have wf : WellFoundedLT (w.I ⊕ₗ w'.I) := ⟨Sum.lex_wf w.wf.wf w'.wf.wf⟩
  let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w'.I⟩
  have go (x : Iterate.{u, v}) (σ : x.I → W.I) (hσ : StrictMono σ) : ∃ g, prd.Emb x W g := by
    choose nm hnm using ptx_onto x.reg x.unc (I := x.I)
    exact ⟨fun p => ptx W.reg W.unc (rnx σ (nm p)), σ, hσ, fun N => (ren_eq x.reg x.unc W.reg W.unc hσ _ _).mpr (hnm _)⟩
  obtain ⟨g, hg⟩ := go w (fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono
  obtain ⟨g', hg'⟩ := go w' (fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono
  exact ⟨W, g, g', hg, hg'⟩

/-- Seven symbols with three places. -/
abbrev prdLang : Lang := ⟨Fin 7, fun _ => 3⟩

/-- **It is a level of a finite language.** -/
theorem prd_lang : (prd.{u, v}).OfLang prdLang := by
  let cc {A : Type} (f : A → ℕ) (s : Fin 7) (x : Fin 3 → A) : Cd := (s.val, f (x 0), f (x 1), f (x 2))
  have hi {n : ℕ} (s : Fin 7) (x : Fin 3 → Fin n) : In n (cc Fin.val s x) := ⟨(x 0).2, (x 1).2, (x 2).2⟩
  refine ⟨fun (w : Iterate.{u, v}) s (y : Fin 3 → (times w.reg w.unc).Iter w.I) => yt w.reg w.unc y (cc Fin.val s id) (hi s id),
    fun _ => True, fun (D : PPat) s (x : Fin 3 → Fin D.1.1) => (cc Fin.val s x, true) ∈ D.1.2,
    fun (D : PPat) s (x : Fin 3 → Fin D.1.1) => (cc Fin.val s x, false) ∈ D.1.2,
    fun (D : PPat) (w : Iterate.{u, v}) (c : Fin D.1.1 → (times w.reg w.unc).Iter w.I) => ?_⟩
  have key {n : ℕ} (c : Fin n → (times w.reg w.unc).Iter w.I) (s : Fin 7) (x : Fin 3 → Fin n) :
      yt w.reg w.unc (c ∘ x) (cc Fin.val s id) (hi s id) ↔ yt w.reg w.unc c (cc Fin.val s x) (hi s x) := Iff.rfl
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (key c s x).mpr ((H _ m (hi s x)).mpr rfl), fun m k => Bool.false_ne_true ((H _ m (hi s x)).mp ((key c s x).mp k))⟩⟩
  · rintro ⟨-, H⟩ ⟨⟨k, i, j, l⟩, b⟩ hf hc
    have := H ⟨k, (D.2.2.2 _ hf).1⟩ ![⟨i, hc.1⟩, ⟨j, hc.2.1⟩, ⟨l, hc.2.2⟩]
    cases b
    · exact iff_of_false (fun t => this.2 hf ((key c _ _).mpr t)) Bool.false_ne_true
    · exact iff_of_true ((key c _ _).mp (this.1 hf)) rfl

end LogicUnity.CrossRepo.MainBench
