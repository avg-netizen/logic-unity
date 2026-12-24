import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpAct

/-!
# Patterns that contain maps

The level `mmp`: a pattern is a finite structure with the laws, as in `mrp`, with a finite list of named partial maps between its places (`Fit`: the test for one map, on two pairs at a time).
In a copy each named map belongs to a mover.

* `mmp_expand`: **the maps add no condition**: the copies are those of the structure without the maps. The level is `mrp` with more names.
* `mmp_passes`, `mmp_few`, `mmp_lies`, `mmp_common`, `mmp_not_types`; the embeddings are those of `mrp`.
* `mmp_rep`: **the representation theorem with maps.** The copies are exactly the finite closed sets with finitely many partial maps between their points, each belonging to a mover; two of
  them are copies of one pattern iff they are isomorphic with the maps; every pattern occurs in every α ≥ ω^ω.
* `mmp_part`: finitely many points and finitely many movers, defined on all points: the points, their images and the pairs lie in a copy.
* `nam`, `nam_not_agree`: **if the mover itself belongs to the world and the pattern names it, the worlds do not agree.**
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (pl pl_dl pr_mem)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u v w

/-! ### The test for one map -/

/-- The list l is a partial map between places that belongs to a mover, read from the structure. -/
def Fit (D : Dat) (l : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, p.1 < D.1 ∧ p.2 < D.1 ∧ (p.1 ≤ q.1 → p.1 ≤ p.2 ∧ p.2 ≤ q.2 ∧ (p.1, q.1, p.2, q.2) ∈ D.2.1)

/-- The map with the pairs l. -/
def gr {n : ℕ} (l : List (ℕ × ℕ)) (i j : Fin n) : Prop := (i.val, j.val) ∈ l

section
variable {α β : Ordinal.{u}}

/-- **Which partial maps between the places belong to a mover.** -/
theorem has_pattern {D : Dat} {c : Fin D.1 → Iio α} (hc : Copy D c) (R : Fin D.1 → Fin D.1 → Prop) :
    Has R c ↔ ∀ i j i' j', R i j → R i' j' → i ≤ i' → i ≤ j ∧ j ≤ j' ∧ (i.val, i'.val, j.val, j'.val) ∈ D.2.1 := by
  have := moves_pattern (κ := {p : Fin D.1 × Fin D.1 // R p.1 p.2}) hc (fun k => k.1.1) fun k => k.1.2
  simp only [Subtype.forall, Prod.forall] at this
  exact this.trans ⟨fun H i j i' j' h h' => H i j h i' j' h', fun H i j h i' j' h' => H i j i' j' h h'⟩

theorem fit_iff {D : Dat} {c : Fin D.1 → Iio α} (hc : Copy D c) (l : List (ℕ × ℕ)) :
    Fit D l ↔ (∀ p ∈ l, p.1 < D.1 ∧ p.2 < D.1) ∧ Has (gr l) c := by
  rw [has_pattern hc]
  constructor
  · intro H
    exact ⟨fun p hp => ⟨(H p hp p hp).1, (H p hp p hp).2.1⟩, fun i j i' j' h h' l => (H _ h _ h').2.2 l⟩
  · rintro ⟨H, K⟩ p hp q hq
    exact ⟨(H p hp).1, (H p hp).2, fun l => K ⟨p.1, (H p hp).1⟩ ⟨p.2, (H p hp).2⟩ ⟨q.1, (H q hq).1⟩ ⟨q.2, (H q hq).2⟩ hp hq l⟩

end

/-- Structures with named maps. -/
abbrev Mat := Dat × List (List (ℕ × ℕ))

/-- **Patterns with maps.** -/
def GoodM (P : Mat) : Prop := Good P.1 ∧ ∀ l ∈ P.2, Fit P.1 l

theorem goodM_primrec : PrimrecPred GoodM := by
  refine (good_primrec.comp Primrec.fst).and ?_
  refine pr_all (P := fun (P : Mat) l => Fit P.1 l) Primrec.snd ?_
  refine pr_all (P := fun (x : Mat × List (ℕ × ℕ)) p => ∀ q ∈ x.2, p.1 < x.1.1.1 ∧ p.2 < x.1.1.1 ∧ (p.1 ≤ q.1 → p.1 ≤ p.2 ∧ p.2 ≤ q.2 ∧ (p.1, q.1, p.2, q.2) ∈ x.1.1.2.1)) Primrec.snd ?_
  refine pr_all (P := fun (y : (Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) q => y.2.1 < y.1.1.1.1 ∧ y.2.2 < y.1.1.1.1 ∧
    (y.2.1 ≤ q.1 → y.2.1 ≤ y.2.2 ∧ y.2.2 ≤ q.2 ∧ (y.2.1, q.1, y.2.2, q.2) ∈ y.1.1.1.2.1)) (Primrec.snd.comp Primrec.fst) ?_
  have D : Primrec fun z : ((Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1.1.1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have n := Primrec.fst.comp D
  have p1 : Primrec fun z : ((Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have p2 : Primrec fun z : ((Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have q1 : Primrec fun z : ((Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun z : ((Mat × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2 := Primrec.snd.comp Primrec.snd
  exact (pr_lt p1 n).and ((pr_lt p2 n).and (pr_imp (pr_le p1 q1) ((pr_le p1 p2).and ((pr_le p2 q2).and (pr_q D p1 q1 p2 q2)))))

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def matCode : Primcodable {P : Mat // GoodM P} := Primcodable.subtype goodM_primrec

/-- The structure without the maps. -/
def bare (P : {P : Mat // GoodM P}) : {D : Dat // Good D} := ⟨P.1.1, P.2.1⟩

open Classical in
theorem bare_primrec : letI := matCode; letI := goodCode; Primrec bare := by
  letI := matCode; letI := goodCode
  have v : Primrec (Subtype.val : {P : Mat // GoodM P} → Mat) := Primrec.subtype_val (hp := goodM_primrec)
  exact Primrec.subtype_mk (hp := good_primrec) (h := fun P : {P : Mat // GoodM P} => P.2.1) (Primrec.fst.comp v)

/-- **The calculus with maps.** -/
noncomputable def mmp : Level.{u+1, u+1} where
  Pat := {P : Mat // GoodM P}
  code := matCode
  size P := P.1.1.1
  size_comp := letI := matCode; letI := goodCode; (Primrec.fst.comp (gval_primrec.comp bare_primrec)).to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy P _ x := Copy P.1.1 x ∧ ∀ l ∈ P.1.2, Has (gr l) x
  Emb _ _ g := Scales g

/-- **The maps add no condition.** -/
theorem mmp_expand (P : mmp.{u}.Pat) (α : Ordinal.{u}) (c : Fin (mmp.size P) → Iio α) : mmp.Copy P α c ↔ mrp.Copy (bare P) α c :=
  ⟨fun h => h.1, fun h => ⟨h, fun l hl => ((fit_iff h l).mp (P.2.2 l hl)).2⟩⟩

/-- Each structure is a pattern without maps. -/
def plain (D : {D : Dat // Good D}) : {P : Mat // GoodM P} := ⟨(D.1, []), D.2, fun _ h => absurd h List.not_mem_nil⟩

theorem mmp_occurs (P : mmp.{u}.Pat) (α : Ordinal.{u}) : mmp.Occurs P α ↔ mrp.{u}.Occurs (bare P) α := exists_congr fun c => mmp_expand P α c

theorem mmp_least (P : mmp.{u}.Pat) (α : Ordinal.{u}) (c : Fin (mmp.size P) → Iio α) (h : mrp.LeastCopy (bare P) α c) : mmp.LeastCopy P α c :=
  ⟨(mmp_expand P α c).mpr h.1, fun d hd => h.2 d ((mmp_expand P α d).mp hd)⟩

/-- **The level with maps passes the five parts**, with the same embeddings. -/
theorem mmp_passes : mmp.{u}.Passes := by
  letI := matCode; letI := goodCode
  refine Level.passes_of (fun α => ?_) ?_ fun (α β : Ordinal.{u}) g => ⟨fun H => ?_, fun H P c hc => ?_⟩
  · obtain ⟨_, k⟩ := mrp_occ α
    exact computablePred_of (k.comp bare_primrec.to_comp) fun P => decide_eq_true_iff.trans (mmp_occurs P α).symm
  · obtain ⟨t, ht, H⟩ := mrp_uniform.{u}
    refine ⟨fun p => t ((bare p.1.1, p.1.2), (bare p.2.1, p.2.2)), ?_, fun α P Q o o' => ?_⟩
    · have v {f : (mmp.{u}.Pat × ℕ) × (mmp.{u}.Pat × ℕ) → mmp.{u}.Pat × ℕ} (hf : Primrec f) : Primrec fun p => (bare (f p).1, (f p).2) :=
        Primrec.pair (bare_primrec.comp (Primrec.fst.comp hf)) (Primrec.snd.comp hf)
      exact ht.comp (Primrec.pair (v Primrec.fst) (v Primrec.snd)).to_comp
    · obtain ⟨c, d, hc, hd, e⟩ := H α (bare P) (bare Q) ((mmp_occurs P α).mp o) ((mmp_occurs Q α).mp o')
      exact ⟨c, d, mmp_least P α c hc, mmp_least Q α d hd, e⟩
  · exact (scales_iff g).mpr fun D G c hc => (H (plain ⟨D, G⟩) c ((mmp_expand (plain ⟨D, G⟩) α c).mpr hc)).1
  · exact (mmp_expand P β _).mpr (scales_copy H P.2.1 ((mmp_expand P α c).mp hc))

/-- **Finitely many kinds for each size.** -/
theorem mmp_few : mmp.{u}.Few := by
  intro n
  refine (mrp_few.{u} n).subset ?_
  rintro C ⟨P, e, rfl⟩
  exact ⟨bare P, e, funext fun α => Set.ext fun c => mmp_expand P α _⟩

theorem mmp_same {P : mmp.{u}.Pat} {w w' : mmp.{u}.World} {c : Fin (mmp.size P) → mmp.Pt w} {y : Fin (mmp.size P) → mmp.Pt w'} (hc : mmp.Copy P w c) (hy : mmp.Copy P w' y) :
    mmp.{u}.Same c y := fun Q s => by
  rw [mmp_expand Q w, mmp_expand Q w']
  exact mrp_same (D := bare P) hc.1 hy.1 (bare Q) s

theorem mmp_lies : mmp.{u}.Lies := by
  intro w n x hx
  obtain ⟨D, c, s, hc, e, -⟩ := mrp_lies w n x hx
  have hc' : mmp.Copy (plain D) w c := (mmp_expand (plain D) w c).mpr hc
  exact ⟨plain D, c, s, hc', e, fun w' y hy => mmp_same hc' hy⟩

theorem mmp_common : mmp.{u}.Common := mrp_common

/-- `Types` fails as for `mrp`. -/
theorem mmp_not_types : ¬ mmp.{u}.Types := by
  intro h
  obtain ⟨P, e, hp, -⟩ := h (ω : Ordinal.{u}) 2 (pair le_rfl 2) (by omega) (pair_strict le_rfl (by omega))
  have := hull_large (α := (ω : Ordinal.{u})) le_rfl 2 P.2.1 hp.1 fun z ⟨i, hi⟩ => ⟨Fin.cast e.symm i, hi⟩
  exact absurd (this.trans_eq e) (lt_irrefl _)

/-! ### The representation theorem with maps -/

section
variable {α β : Ordinal.{u}} {k : ℕ}

/-- The copy c of P is the set S with the maps R. -/
def Shows (P : Mat) (c : Fin P.1.1 → Iio α) (S : Set (Iio α)) (R : Fin k → Iio α → Iio α → Prop) : Prop :=
  Set.range c = S ∧ ∃ e : P.2.length = k, ∀ a x y, R a x y ↔ ∃ i j, c i = x ∧ c j = y ∧ gr (P.2.get (Fin.cast e.symm a)) i j

/-- The set S with the maps R is finite and closed, and each map belongs to a mover. -/
def Diag (S : Set (Iio α)) (R : Fin k → Iio α → Iio α → Prop) : Prop :=
  S.Finite ∧ Cl S ∧ ∀ a, (∀ x y, R a x y → x ∈ S ∧ y ∈ S) ∧ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ x y, R a x y → σ x = y

/-- Isomorphic, with the maps. -/
def IsoM (S : Set (Iio α)) (R : Fin k → Iio α → Iio α → Prop) (S' : Set (Iio β)) (R' : Fin k → Iio β → Iio β → Prop) : Prop := ∃ f : S ≃o S',
  ((∀ x x' y y' : S, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧ ∀ x y : S, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1)) ∧
    ∀ a (x y : S), R a x.1 y.1 ↔ R' a (f x).1 (f y).1

theorem shows_diag {P : Mat} (G : GoodM P) {c : Fin P.1.1 → Iio α} (hc : Copy P.1 c) {S : Set (Iio α)} {R : Fin k → Iio α → Iio α → Prop} (h : Shows P c S R) : Diag S R := by
  obtain ⟨rfl, e, H⟩ := h
  refine ⟨Set.finite_range c, copy_cl G.1 hc, fun a => ⟨fun x y r => ?_, ?_⟩⟩
  · obtain ⟨i, j, rfl, rfl, -⟩ := (H a x y).mp r; exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · obtain ⟨σ, hσ, K⟩ := ((fit_iff hc _).mp (G.2 _ (List.get_mem P.2 (Fin.cast e.symm a)))).2
    refine ⟨σ, hσ, fun x y r => ?_⟩
    obtain ⟨i, j, rfl, rfl, m⟩ := (H a x y).mp r
    exact K i j m

/-- A closed tuple with maps gives a pattern. -/
theorem exists_mat {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (cS : Cl (Set.range x)) {R : Fin k → Iio α → Iio α → Prop} (h : Diag (Set.range x) R) :
    ∃ F : List (List (ℕ × ℕ)), GoodM (diag x, F) ∧ Shows (diag x, F) x (Set.range x) R := by
  classical
  obtain ⟨G, C⟩ := diag_copy hx cS
  let f (a : Fin k) : List (ℕ × ℕ) := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => R a (x p.1) (x p.2)).toList.map fun p => (p.1.val, p.2.val)
  have mem (a : Fin k) (p : ℕ × ℕ) : p ∈ f a ↔ ∃ i j, p = (i.val, j.val) ∧ R a (x i) (x j) := by
    simp only [f, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, j, r, e⟩ => ⟨i, j, e.symm, r⟩, fun ⟨i, j, e, r⟩ => ⟨i, j, r, e.symm⟩⟩
  have mem' (a : Fin k) (i j : Fin n) : (i.val, j.val) ∈ f a ↔ R a (x i) (x j) := by
    rw [mem]
    refine ⟨?_, fun r => ⟨i, j, rfl, r⟩⟩
    rintro ⟨i', j', e, r⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rwa [Fin.ext e1, Fin.ext e2]
  refine ⟨List.ofFn f, ⟨G, fun l hl => ?_⟩, rfl, by simp, fun a u v => ?_⟩
  · obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).mp hl
    refine (fit_iff C _).mpr ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, j, rfl, -⟩ := (mem a p).mp hp; exact ⟨i.2, j.2⟩
    · obtain ⟨σ, hσ, K⟩ := (h.2.2 a).2
      exact ⟨σ, hσ, fun i j r => K _ _ ((mem' a i j).mp r)⟩
  · have e : (List.ofFn f).get (Fin.cast (by simp) a) = f a := by simp
    constructor
    · intro r
      obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := (h.2.2 a).1 u v r
      exact ⟨i, j, rfl, rfl, by change _ ∈ (List.ofFn f).get _; rw [e]; exact (mem' a i j).mpr r⟩
    · rintro ⟨i, j, rfl, rfl, m⟩
      change _ ∈ (List.ofFn f).get _ at m
      rw [e] at m
      exact (mem' a i j).mp m

/-- Two copies of one structure are isomorphic. -/
theorem iso_of_copies {D : Dat} {c : Fin D.1 → Iio α} {c' : Fin D.1 → Iio β} (h : Copy D c) (h' : Copy D c') : ∃ f : Set.range c ≃o Set.range c', (∀ i, (f ⟨c i, i, rfl⟩).1 = c' i) ∧
    (∀ x x' y y' : Set.range c, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧
    ∀ x y : Set.range c, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1) := by
  let a := (StrictMono.orderIso c h.1).symm.trans (StrictMono.orderIso c' h'.1)
  have ha (i : Fin D.1) : (a ⟨c i, i, rfl⟩).1 = c' i := by
    have : (StrictMono.orderIso c h.1).symm ⟨c i, i, rfl⟩ = i := (StrictMono.orderIso c h.1).symm_apply_apply i
    simp only [a, OrderIso.trans_apply, this]; rfl
  refine ⟨a, ha, ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ h1 h2
    rw [ha, ha, ha, ha]
    have h1 := h.1.le_iff_le.mp h1; have h2 := h.1.le_iff_le.mp h2
    exact (h.2.1 i j k l h1 h2).symm.trans (h'.2.1 i j k l h1 h2)
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ l
    rw [ha, ha]
    have l := h.1.lt_iff_lt.mp l
    exact (h.2.2 i j l).symm.trans (h'.2.2 i j l)

/-- **The representation theorem with maps.** (1) The copies are exactly the finite closed sets with k partial maps between their points, each belonging to a mover. (2) Two such diagrams, in any
two worlds, are copies of one pattern iff they are isomorphic with the maps. (3) Every pattern has a copy in every world α ≥ ω^ω. -/
theorem mmp_rep :
    (∀ (α : Ordinal.{u}) (k : ℕ) (S : Set (Iio α)) (R : Fin k → Iio α → Iio α → Prop),
      (∃ (P : mmp.{u}.Pat) (c : Fin (mmp.size P) → Iio α), mmp.Copy P α c ∧ Shows P.1 c S R) ↔ Diag S R) ∧
    (∀ (α β : Ordinal.{u}) (k : ℕ) (S : Set (Iio α)) (R : Fin k → Iio α → Iio α → Prop) (S' : Set (Iio β)) (R' : Fin k → Iio β → Iio β → Prop), Diag S R → Diag S' R' →
      ((∃ (P : mmp.{u}.Pat) (c : Fin (mmp.size P) → Iio α) (c' : Fin (mmp.size P) → Iio β), mmp.Copy P α c ∧ mmp.Copy P β c' ∧ Shows P.1 c S R ∧ Shows P.1 c' S' R') ↔ IsoM S R S' R')) ∧
    ∀ (α : Ordinal.{u}) (P : mmp.{u}.Pat), ω ^ (ω : Ordinal.{u}) ≤ α → mmp.Occurs P α := by
  refine ⟨fun α k S R => ⟨?_, ?_⟩, fun α β k S R S' R' h h' => ⟨?_, ?_⟩, fun α P h => (mmp_occurs P α).mpr (mrp_rep.2.2.2 α (bare P) h)⟩
  · rintro ⟨P, c, hc, s⟩; exact shows_diag P.2 hc.1 s
  · intro h
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple h.1
    obtain ⟨F, G, s⟩ := exists_mat hx h.2.1 h
    exact ⟨⟨_, G⟩, x, (mmp_expand ⟨_, G⟩ α x).mpr (diag_copy hx h.2.1).2, s⟩
  · rintro ⟨P, c, c', hc, hc', ⟨rfl, e, H⟩, rfl, e', H'⟩
    obtain ⟨f, ha, h1, h2⟩ := iso_of_copies hc.1 hc'.1
    refine ⟨f, ⟨h1, h2⟩, ?_⟩
    rintro b ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    refine (H b _ _).trans (Iff.trans ?_ (H' b _ _).symm)
    constructor
    · rintro ⟨i', j', e1, e2, m⟩
      obtain rfl := hc.1.1.injective e1
      obtain rfl := hc.1.1.injective e2
      exact ⟨i', j', (ha i').symm, (ha j').symm, m⟩
    · rintro ⟨i', j', e1, e2, m⟩
      obtain rfl := hc'.1.1.injective (e1.trans (ha i))
      obtain rfl := hc'.1.1.injective (e2.trans (ha j))
      exact ⟨i', j', rfl, rfl, m⟩
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple h.1
    obtain ⟨F, G, s⟩ := exists_mat hx h.2.1 h
    obtain ⟨-, C⟩ := diag_copy hx h.2.1
    let x' : Fin n → Iio β := fun i => (f ⟨x i, i, rfl⟩).1
    have C' : Copy (diag x) x' := by
      refine ⟨fun i j l => f.strictMono (show (⟨x i, i, rfl⟩ : Set.range x) < ⟨x j, j, rfl⟩ from hx l), fun i j k l h h' => ?_, fun i j l => ?_⟩
      · exact (C.2.1 i j k l h h').trans (h1 ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩ ⟨x k, k, rfl⟩ ⟨x l, l, rfl⟩ (hx.monotone h) (hx.monotone h'))
      · exact (C.2.2 i j l).trans (h2 ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩ (hx l))
    refine ⟨⟨_, G⟩, x, x', (mmp_expand ⟨_, G⟩ α x).mpr C, (mmp_expand ⟨_, G⟩ β x').mpr C', s, ?_⟩
    obtain ⟨-, e, H⟩ := s
    refine ⟨?_, e, fun a u v => ⟨fun r => ?_, ?_⟩⟩
    · ext z
      constructor
      · rintro ⟨i, rfl⟩; exact (f _).2
      · intro hz
        obtain ⟨⟨_, i, rfl⟩, e⟩ := f.surjective ⟨z, hz⟩
        exact ⟨i, congrArg Subtype.val e⟩
    · obtain ⟨hu, hv⟩ := (h'.2.2 a).1 u v r
      obtain ⟨⟨_, i, rfl⟩, eu⟩ := f.surjective ⟨u, hu⟩
      obtain ⟨⟨_, j, rfl⟩, ev⟩ := f.surjective ⟨v, hv⟩
      have r' := (h3 a ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩).mpr (by rw [eu, ev]; exact r)
      obtain ⟨i', j', e1, e2, m⟩ := (H a _ _).mp r'
      obtain rfl := hx.injective e1
      obtain rfl := hx.injective e2
      exact ⟨i', j', congrArg Subtype.val eu, congrArg Subtype.val ev, m⟩
    · rintro ⟨i, j, rfl, rfl, m⟩
      exact (h3 a ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩).mp ((H a _ _).mpr ⟨i, j, rfl, rfl, m⟩)

/-- **Finitely many points with finitely many movers lie in a copy**, in a longer world: the copy contains the points and their images, and names for each mover the pairs from these points. -/
theorem mmp_part (σ : Fin k → Iio α → Ordinal.{u}) (hσ : ∀ a, Mover (σ a)) {F : Set (Iio α)} (hF : F.Finite) :
    ∃ (γ : Ordinal.{u}) (_ : α ≤ γ) (P : mmp.{u}.Pat) (c : Fin (mmp.size P) → Iio γ) (e : P.1.2.length = k), mmp.Copy P γ c ∧
      ∀ a, ∀ x ∈ F, ∃ i j, (c i : Ordinal.{u}) = x ∧ (c j : Ordinal.{u}) = σ a x ∧ gr (P.1.2.get (Fin.cast e.symm a)) i j := by
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range fun p : Fin k × Iio α => σ p.1 p.2)
  let γ := max α (Order.succ B)
  have lt (a x) : σ a x < γ := (Order.lt_succ_of_le (hB ⟨(a, x), rfl⟩)).trans_le (le_max_right _ _)
  let up (x : Iio α) : Iio γ := ⟨x, lt_of_lt_of_le (show (x : Ordinal.{u}) < α from x.2) (le_max_left α (Order.succ B))⟩
  let im (a : Fin k) (x : Iio α) : Iio γ := ⟨σ a x, lt a x⟩
  obtain ⟨S, hS, cS, sub, -⟩ := exists_hull (up '' F ∪ ⋃ a, im a '' F) ((hF.image _).union (Set.finite_iUnion fun a => hF.image _))
  let R (a : Fin k) (u v : Iio γ) : Prop := ∃ x ∈ F, up x = u ∧ im a x = v
  have d : Diag S R := by
    refine ⟨hS, cS, fun a => ⟨?_, ?_⟩⟩
    · rintro _ _ ⟨x, hx, rfl, rfl⟩
      exact ⟨sub (Or.inl ⟨x, hx, rfl⟩), sub (Or.inr (Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩))⟩
    · have := hF.to_subtype
      obtain ⟨τ, hτ, K⟩ := (move_iff (α := γ) (κ := F) (fun x => up x.1) fun x => σ a x.1).mpr fun x =>
        ⟨mover_ge (hσ a) x.1, fun x' l => mover_gap (hσ a) (x := x.1) (x' := x'.1) (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr l))⟩
      refine ⟨τ, hτ, ?_⟩
      rintro _ _ ⟨x, hx, rfl, rfl⟩
      exact K ⟨x, hx⟩
  obtain ⟨P, c, hc, -, e, H⟩ := (mmp_rep.1 γ k S R).mpr d
  refine ⟨γ, le_max_left _ _, P, c, e, hc, fun a x hx => ?_⟩
  obtain ⟨i, j, e1, e2, m⟩ := (H a (up x) (im a x)).mp ⟨x, hx, rfl, rfl⟩
  exact ⟨i, j, congrArg Subtype.val e1, congrArg Subtype.val e2, m⟩

end

/-! ### Worlds with a mover -/

/-- **The mover belongs to the world**: the worlds are ordinals with one mover, the patterns have one named map, and in a copy the pairs of the map are pairs of the mover of the world. -/
noncomputable def nam : Level.{u+1, u+1} where
  Pat := {P : Mat // GoodM P}
  code := matCode
  size P := P.1.1.1
  size_comp := letI := matCode; letI := goodCode; (Primrec.fst.comp (gval_primrec.comp bare_primrec)).to_comp
  World := Σ α : Ordinal.{u}, {σ : Iio α → Ordinal.{u} // Mover σ}
  Pt w := Iio w.1
  Copy P w x := Copy P.1.1 x ∧ ∀ l ∈ P.1.2, ∀ i j, gr l i j → w.2.1 (x i) = x j
  Emb w w' g := Scales g ∧ ∀ x y : Iio w.1, w.2.1 x = y → w'.2.1 (g x) = g y

/-- The embeddings are recovered here too. -/
theorem nam_recover (w w' : nam.{u}.World) : nam.Recover w w' := by
  intro g
  constructor
  · intro H
    refine ⟨(scales_iff g).mpr fun D G c hc => (H (plain ⟨D, G⟩) c ⟨hc, fun _ h => absurd h List.not_mem_nil⟩).1, fun x y e => ?_⟩
    obtain ⟨S, hS, cS, sub, -⟩ := exists_hull ({x, y} : Set (Iio w.1)) (Set.toFinite _)
    have d : Diag (k := 1) S fun _ u v => u = x ∧ v = y := by
      refine ⟨hS, cS, fun _ => ⟨?_, w.2.1, w.2.2, ?_⟩⟩
      · rintro _ _ ⟨rfl, rfl⟩; exact ⟨sub (Or.inl rfl), sub (Or.inr rfl)⟩
      · rintro _ _ ⟨rfl, rfl⟩; exact e
    obtain ⟨P, c, hc, -, q, K⟩ := (mmp_rep.1 w.1 1 S _).mpr d
    obtain ⟨i, j, rfl, rfl, m⟩ := (K 0 x y).mp ⟨rfl, rfl⟩
    refine (H P c ⟨hc.1, fun l hl i' j' h => ?_⟩).2 _ (List.get_mem P.1.2 (Fin.cast q.symm 0)) i j m
    obtain ⟨b, rfl⟩ := List.get_of_mem hl
    have hb : b = Fin.cast q.symm 0 := Fin.ext (by have := b.2; have := b.2.trans_eq q; simp; omega)
    subst hb
    obtain ⟨e1, e2⟩ := (K 0 _ _).mpr ⟨i', j', rfl, rfl, h⟩
    rw [e1, e2]; exact e
  · rintro ⟨h1, h2⟩ P c hc
    exact ⟨scales_copy h1 P.2.1 hc.1, fun l hl i j h => h2 _ _ (hc.2 l hl i j h)⟩

/-- A pattern without order condition from a list of naturals. -/
theorem nat_copy (n : ℕ) {α : Ordinal.{u}} (a : Ordinal.{u}) (ha : ∀ i : Fin n, a + (i.val : ℕ) < α) : ∃ D : Dat, ∃ e : D.1 = n, Good D ∧
    Copy D ((fun i : Fin n => (⟨a + (i.val : ℕ), ha i⟩ : Iio α)) ∘ Fin.cast e) := by
  let x : Fin n → Iio α := fun i => ⟨a + (i.val : ℕ), ha i⟩
  have hx : StrictMono x := fun i j l => Subtype.coe_lt_coe.mp ((add_lt_add_iff_left a).mpr (Nat.cast_lt.mpr l))
  have cx : Cl (Set.range x) := (cl_tuple hx).mpr fun i hi => tight_iff.mpr ⟨0, by
    change a + ((i+1 : ℕ) : Ordinal.{u}) = a + (i : ℕ) + _; rw [opow_zero, Nat.cast_add, Nat.cast_one, add_assoc]⟩
  exact ⟨diag x, rfl, (diag_copy hx cx).1, (diag_copy hx cx).2⟩

/-- z ↦ z + 1. -/
theorem succ_mover (α : Ordinal.{u}) : Mover fun z : Iio α => (z : Ordinal.{u}) + 1 := fun x y l => by
  change (x : Ordinal.{u}) + 1 < y + 1
  rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ l

/-- z ↦ z below ω, z ↦ z + 1 above. -/
theorem late_mover (α : Ordinal.{u}) : Mover fun z : Iio α => if (z : Ordinal.{u}) < ω then (z : Ordinal.{u}) else z + 1 := fun x y l => by
  have l : (x : Ordinal.{u}) < y := l
  dsimp only
  split_ifs with h1 h2 h2
  · exact l
  · exact l.trans (lt_add_of_pos_right _ one_pos)
  · exact absurd (l.trans h2) h1
  · rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ l

/-- **Worlds with different movers do not agree**: with the mover z ↦ z + 1 the least pair x, σ x is 0, 1, with the other one it is ω, ω + 1, and the point 2 has a name without the mover. -/
theorem nam_not_agree : ¬ ∀ w w' : nam.{u}.World, nam.Agree w w' := by
  intro H
  let A : Ordinal.{u} := ω + 2
  have hA : ω ≤ A := le_self_add
  have low (n : ℕ) : (n : Ordinal.{u}) < A := (natCast_lt_omega0 n).trans_le hA
  have high (i : Fin 2) : (ω : Ordinal.{u}) + (i.val : ℕ) < A := (add_lt_add_iff_left _).mpr (by exact_mod_cast i.2)
  obtain ⟨D, e, G, C⟩ := nat_copy 2 0 fun i => by rw [zero_add]; exact low _
  obtain ⟨D', e', G', C'⟩ := nat_copy 3 0 fun i => by rw [zero_add]; exact low _
  obtain ⟨n, d⟩ := D; obtain rfl : n = 2 := e
  obtain ⟨n', d'⟩ := D'; obtain rfl : n' = 3 := e'
  have C : Copy (2, d) fun i : Fin 2 => (⟨0 + (i.val : ℕ), by rw [zero_add]; exact low _⟩ : Iio A) := C
  have C' : Copy (3, d') fun i : Fin 3 => (⟨0 + (i.val : ℕ), by rw [zero_add]; exact low _⟩ : Iio A) := C'
  -- the pair ω, ω + 1 is a copy of the same pattern
  have C2 : Copy (2, d) fun i : Fin 2 => (⟨ω + (i.val : ℕ), high i⟩ : Iio A) := by
    obtain ⟨ε, S, K⟩ := (copy_iff G _).mp C
    refine (copy_iff G _).mpr ⟨fun _ => 0, fun i hi => ?_, fun s hs t ht => ?_⟩
    · change ω + ((i+1 : ℕ) : Ordinal.{u}) = ω + (i : ℕ) + _; rw [opow_zero, Nat.cast_add, Nat.cast_one, add_assoc]
    · have hs : s < 1 := hs
      have ht : t < 1 := ht
      obtain rfl : s = 0 := by omega
      obtain rfl : t = 0 := by omega
      exact iff_of_true le_rfl ((K 0 hs 0 ht).mp le_rfl)
  have GP : GoodM ((2, d), [[(0, 1)]]) := by
    refine ⟨G, fun l hl => ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    refine (fit_iff C _).mpr ⟨fun p hp => ?_, _, succ_mover A, fun i j h => ?_⟩
    · obtain rfl := List.mem_singleton.mp hp; exact ⟨Nat.zero_lt_two, Nat.one_lt_two⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      change 0 + (i.val : Ordinal.{u}) + 1 = 0 + (j.val : Ordinal.{u})
      rw [h1, h2]; simp
  let P : nam.{u}.Pat := ⟨((2, d), [[(0, 1)]]), GP⟩
  let Q : nam.{u}.Pat := plain ⟨(3, d'), G'⟩
  let w : nam.{u}.World := ⟨A, _, succ_mover A⟩
  let w' : nam.{u}.World := ⟨A, _, late_mover A⟩
  have p1 : nam.Copy P w fun i : Fin 2 => (⟨0 + (i.val : ℕ), by rw [zero_add]; exact low _⟩ : Iio A) := by
    refine ⟨C, fun l hl i j h => ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨h1, h2⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    change 0 + (i.val : Ordinal.{u}) + 1 = 0 + (j.val : Ordinal.{u})
    rw [h1, h2]; simp
  have p2 : nam.Copy P w' fun i : Fin 2 => (⟨ω + (i.val : ℕ), high i⟩ : Iio A) := by
    refine ⟨C2, fun l hl i j h => ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨h1, h2⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    change (if (ω + (i.val : ℕ) : Ordinal.{u}) < ω then _ else ω + (i.val : Ordinal.{u}) + 1) = ω + (j.val : Ordinal.{u})
    rw [if_neg (not_lt.mpr le_self_add), h1, h2]; simp
  have q (v : nam.{u}.World) (hv : v.1 = A) : nam.Occurs Q v := by
    obtain ⟨A', σ⟩ := v; obtain rfl : A' = A := hv
    exact ⟨_, C', fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨c, x, c', x', hc, hx, hc', hx', K⟩ := H w w' P Q ⟨_, p1⟩ ⟨_, p2⟩ (q w rfl) (q w' rfl)
  let y : Fin 2 → Iio A := c'
  let z : Fin 3 → Iio A := x'
  -- in the first world the pair starts at 0
  have k1 : c (0 : Fin 2) ≤ x (2 : Fin 3) := by
    have : c (0 : Fin 2) ≤ _ := hc.2 _ p1 (0 : Fin 2)
    refine this.trans (Subtype.coe_le_coe.mp ?_)
    change (0 : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) ≤ _
    simp
  -- in the second one it starts at ω or later
  have k2 : ω ≤ (y 0 : Ordinal.{u}) := by
    by_contra q
    have m := hc'.1.2 [(0, 1)] (List.mem_singleton.mpr rfl) (0 : Fin 2) (1 : Fin 2) (List.mem_singleton.mpr rfl)
    change (if (y 0 : Ordinal.{u}) < ω then (y 0 : Ordinal.{u}) else _) = _ at m
    rw [if_pos (not_le.mp q)] at m
    exact (hc'.1.1.1 (show (0 : Fin 2) < 1 by decide)).ne (Subtype.ext m)
  have k3 : (z 2 : Ordinal.{u}) ≤ 0 + ((2 : ℕ) : Ordinal.{u}) := hx'.2 _ (⟨C', fun _ h => absurd h List.not_mem_nil⟩ : nam.Copy Q w' _) (2 : Fin 3)
  have := (K (0 : Fin 2) (2 : Fin 3)).mp k1
  rw [zero_add] at k3
  exact absurd (natCast_lt_omega0 2) (not_lt.mpr (k2.trans (le_trans (Subtype.coe_le_coe.mpr this) k3)))

/-- So the level with the mover in the world does not pass. -/
theorem nam_not_passes : ¬ nam.{u}.Passes := fun h => nam_not_agree h.2.2.2.1

end LogicUnity.CrossRepo.MainBenchMrp
