import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinCopy
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpLang

/-!
# A level of a finite language with order, addition and products that passes the test

The level `fin`. The points are the points of the iterates of (order, addition) on a regular uncountable θ along all well-orders I. There are eight
relations: x < y, x + y = z, "x is closed", x = 1, "x is indecomposable", x·m = y for a mark m, "m is a mark" and "m, m' are consecutive marks". The marks
are the points ω^(ω^j). The number j is no longer part of a relation: m is a point of the pattern.

* `fin_passes`: **this level passes the test**, for all these worlds. No large cardinal is used.
* `fin_lang`: **it is a level of a finite language.** So the infinitely many relations of `decomp` are not needed (compare `decomp_not_lang`, `decompN_not_recover`).
* `fin_common`: two worlds embed in one.

Warnings. (1) The patterns are the ones with `Good`: decomposed, the first point is 1, products only with given marks, and "consecutive" decided for 1 and the
given marks. This is a condition on the finite set of facts, not on the copies; without the last part least copies fail (`RoadCrossRootMainMeasFinNeed`). (2) The relation
"consecutive marks" names the points ω^(ω^j), each by a chain of j + 1 steps. In this it is like the trick of `trail_passes`; but it names these points only,
all others are compared by order, sums and products. (3) As for `decomp`, every point without a seed is a constant of the level: some pattern has a place with this
value in every copy, in every world (`fin_const` in `MainBenchFinConst`). So for these points recovery says that the relations generate them; the rest of
recovery is about the seeds.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false

universe u v w

/-! ### Renaming -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

theorem pow_ren {σ : I → J} (hσ : StrictMono σ) (L : Tm I) (j : ℕ) : pt r' h' (L.map (ren σ)) = pow r' h' j ↔ pt r h L = pow r h j :=
  eq_ren r h r' h' hσ L [(none, [j])]

theorem qp_ren {σ : I → J} (hσ : StrictMono σ) (L : Tm I) (j : ℕ) : pt r' h' (L.map (ren σ)) = qp r' h' j ↔ pt r h L = qp r h j := by
  cases j with
  | zero => exact eq_ren r h r' h' hσ L [(none, [])]
  | succ j => exact pow_ren r h r' h' hσ L j

/-- Renaming by an increasing map keeps all facts of the finite language. -/
theorem yh_ren {n : ℕ} {σ : I → J} (hσ : StrictMono σ) (L : Fin n → Tm I) (c : Cd) (hc : In n c) :
    yh r' h' (fun a => pt r' h' ((L a).map (ren σ))) c hc ↔ yh r h (fun a => pt r h (L a)) c hc := by
  have al := alk_map r h r' h' hσ L
  have all (f : Fx n) : f.In fun _ => True := by rcases f with f | a | ⟨j, a, b⟩ <;> trivial
  unfold yh
  split_ifs
  · exact (al _ (all _)).symm
  · refine exists_congr fun j => and_congr (pow_ren r h r' h' hσ _ j) ?_
    exact (al (.mul j ⟨_, hc.1⟩ ⟨_, hc.2.2⟩) (all _)).symm
  · exact exists_congr fun j => pow_ren r h r' h' hσ _ j
  · exact exists_congr fun j => and_congr (qp_ren r h r' h' hσ _ j) (qp_ren r h r' h' hσ _ _)

end

/-! ### The level -/

abbrev FinPat : Type := {D : Dat // Good D}

instance : Primcodable FinPat := Primcodable.subtype good_primrec

set_option linter.checkUnivs false in
/-- **Patterns with order, sums and products by marks: finitely many relations.** -/
noncomputable def fin : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := FinPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := CopY w.reg w.unc D.1 x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-- The translation of a pattern. -/
def toD (D : FinPat) : DPat := ⟨tr D.1, tr_full D.2.1⟩

theorem toD_primrec : Primrec toD := Primrec.subtype_mk (hp := isFull_primrec) (tr_primrec.comp (Primrec.subtype_val (hp := good_primrec)))

theorem fin_occurs (w : Iterate.{u, v}) (D : FinPat) : fin.Occurs D w ↔ decomp.Occurs (toD D) w := (least_tr w.reg w.unc (I := w.I) D.2).1

theorem fin_least (w : Iterate.{u, v}) (D : FinPat) (x : Fin D.1.1 → (plus w.reg w.unc).Iter w.I) :
    fin.LeastCopy D w x ↔ decomp.LeastCopy (toD D) w x := (least_tr w.reg w.unc (I := w.I) D.2).2 x

theorem fin_occ (w : Iterate.{u, v}) : fin.Occ w := by
  obtain ⟨d, hd⟩ := decomp_occ w
  exact computablePred_of (hd.comp toD_primrec.to_comp) fun D => decide_eq_true_iff.trans (fin_occurs w D).symm

/-- **One comparison of names for all worlds.** -/
theorem fin_uniform : (fin.{u, v}).Uniform := by
  obtain ⟨t, ht, H⟩ := decomp_uniform.{u, v}
  have nm : Computable fun p : FinPat × ℕ => ((toD p.1, p.2) : DPat × ℕ) := (toD_primrec.to_comp.comp Computable.fst).pair Computable.snd
  refine ⟨fun q => t ((toD q.1.1, q.1.2), (toD q.2.1, q.2.2)), ht.comp ((nm.comp Computable.fst).pair (nm.comp Computable.snd)), fun w p q hp hq => ?_⟩
  obtain ⟨c, d, hc, hd, e⟩ := H w (toD p) (toD q) ((fin_occurs w p).mp hp) ((fin_occurs w q).mp hq)
  exact ⟨c, d, (fin_least w p c).mpr hc, (fin_least w q d).mpr hd, e⟩

/-! ### Recovery -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- The point with this number is a mark. -/
def Mx (X : Fin n → (plus r h).Iter I) (a : ℕ) : Prop := ∃ ha : a < n, Mark r h (X ⟨a, ha⟩)

/-- The facts that a pattern may contain. -/
def Al (X : Fin n → (plus r h).Iter I) (c : Cd) : Prop := (c.1 = 5 → Mx r h X c.2.2.1) ∧ (c.1 = 7 → (c.2.1 = 0 ∨ Mx r h X c.2.1) ∧ Mx r h X c.2.2.1)

open Classical in
/-- **The pattern of all facts of a tuple in the finite language.** -/
noncomputable def dia (X : Fin n → (plus r h).Iter I) : Dat :=
  (n, ((codes 3 n).filter fun c => decide (Al r h X c)).map fun c => (c, decide (∃ hc : In n c, yh r h X c hc)))

theorem mem_dia {X : Fin n → (plus r h).Iter I} {c : Cd} {b : Bool} :
    (c, b) ∈ (dia r h X).2 ↔ (c.1 < 8 ∧ In n c ∧ Al r h X c) ∧ (b = true ↔ ∃ hc : In n c, yh r h X c hc) := by
  classical
  simp only [dia, List.mem_map, List.mem_filter, mem_codes, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩
    exact ⟨⟨h1, h2, h3⟩, decide_eq_true_iff⟩
  · rintro ⟨⟨h1, h2, h3⟩, e⟩
    exact ⟨c, ⟨⟨h1, h2⟩, h3⟩, rfl, by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact e.symm⟩

/-- The sign of an allowed fact. -/
theorem dia_sign {X : Fin n → (plus r h).Iter I} {c : Cd} (h1 : c.1 < 8) (h2 : In n c) (h3 : Al r h X c) :
    ∃ b, (c, b) ∈ (dia r h X).2 ∧ (b = true ↔ yh r h X c h2) := by
  classical
  exact ⟨decide (yh r h X c h2), (mem_dia r h).mpr ⟨⟨h1, h2, h3⟩, by rw [decide_eq_true_iff]; exact ⟨fun k => ⟨h2, k⟩, fun ⟨_, k⟩ => k⟩⟩, decide_eq_true_iff⟩

theorem dia_true {X : Fin n → (plus r h).Iter I} {c : Cd} (h1 : c.1 < 8) (h2 : In n c) (h3 : Al r h X c) (t : yh r h X c h2) :
    (c, true) ∈ (dia r h X).2 := (mem_dia r h).mpr ⟨⟨h1, h2, h3⟩, iff_of_true rfl ⟨h2, t⟩⟩

theorem dia_mark {X : Fin n → (plus r h).Iter I} (a : ℕ) : Mk (dia r h X) a ↔ Mx r h X a := by
  constructor
  · intro m
    obtain ⟨⟨-, hc, -⟩, e⟩ := (mem_dia r h).mp m
    obtain ⟨_, k⟩ := e.mp rfl
    exact ⟨hc.1, (yh_mark r h X hc rfl).mp k⟩
  · rintro ⟨ha, k⟩
    exact dia_true r h (c := (6, a, a, a)) (by norm_num) ⟨ha, ha, ha⟩ ⟨fun e => by simp at e, fun e => by simp at e⟩ ((yh_mark r h X (c := (6, a, a, a)) ⟨ha, ha, ha⟩ rfl).mpr k)

theorem built_sub {P Q : List (Fx n × Bool)} (H : ∀ (f : Fx n) b, (∀ j a c, f ≠ .mul j a c) → (f, b) ∈ P → (f, b) ∈ Q) {a : Fin n}
    (B : Built P a) : Built Q a := by
  induction B with
  | zero a m => exact .zero a (H _ _ (by simp) m)
  | ind a m => exact .ind a (H _ _ (by simp) m)
  | sum a b c m _ _ i1 i2 => exact .sum a b c (H _ _ (by simp) m) i1 i2

/-- The facts of a tuple make up a pattern, if the tuple is decomposed and starts with 1. -/
theorem dia_good {X : Fin n → (plus r h).Iter I} (F : Full (ty r h 0 X)) (n0 : 0 < n) (x0 : X ⟨0, n0⟩ = pt r h [(none, [])]) : Good (dia r h X) := by
  have low {c : Cd} (l : c.1 < 5) : Al r h X c := ⟨fun e => by omega, fun e => by omega⟩
  have old (f : Fx n) (b : Bool) (hf : ∀ j a c, f ≠ .mul j a c) (m : (f, b) ∈ ty r h 0 X) : (f, b) ∈ (patx (dia r h X) : List (Fx n × Bool)) := by
    obtain ⟨hc, e⟩ := factx_codex f
    have l : (codex f).1 < 5 := by
      rcases f with (⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩
      · exact (by norm_num : 0 < 5)
      · exact (by norm_num : 1 < 5)
      · exact (by norm_num : 2 < 5)
      · exact (by norm_num : 3 < 5)
      · exact (by norm_num : 4 < 5)
      · exact absurd rfl (hf j a b)
    refine mem_patx.mpr ⟨(codex f, b), (mem_dia r h).mpr ⟨⟨by omega, hc, low l⟩, ?_⟩, hc, Prod.ext e.symm rfl⟩
    have k := ((mem_ty r h).mp m).2
    constructor
    · intro t; exact ⟨hc, by rw [yh_low r h X hc l, e]; subst t; simpa using k⟩
    · rintro ⟨_, t⟩; rw [yh_low r h X hc l, e] at t; simpa [t] using k
  refine ⟨(isFull_iff _).mpr ⟨fun a => built_sub old (F.1 a), fun a b _ _ _ => ?_⟩, ?_, ?_, ?_⟩
  · have hc : In n (0, a.1, b.1, a.1) := ⟨a.2, b.2, a.2⟩
    obtain ⟨s, m, -⟩ := dia_sign r h (X := X) (c := (0, a.1, b.1, a.1)) (by norm_num) hc (low (by norm_num))
    exact ⟨s, mem_patx.mpr ⟨_, m, hc, rfl⟩⟩
  · exact dia_true r h (c := (3, 0, 0, 0)) (by norm_num) ⟨n0, n0, n0⟩ (low (by norm_num)) ((yh_low r h X (c := (3, 0, 0, 0)) ⟨n0, n0, n0⟩ (by norm_num)).mpr x0)
  · rintro ⟨c, b⟩ hf
    obtain ⟨⟨h1, h2, h3⟩, e⟩ := (mem_dia r h).mp hf
    refine ⟨h1, h2, fun k => (dia_mark r h _).mpr (h3.1 k), fun k t => ?_, fun k => ⟨(h3.2 k).1.imp id (dia_mark r h _).mpr, (dia_mark r h _).mpr (h3.2 k).2⟩⟩
    obtain ⟨_, m⟩ := e.mp t
    have m := (yh_mark r h X h2 k).mp m
    refine ⟨(dia_mark r h _).mpr ⟨h2.1, m⟩, ?_⟩
    have hc : In n (4, c.2.1, c.2.1, c.2.1) := ⟨h2.1, h2.1, h2.1⟩
    refine dia_true r h (c := (4, c.2.1, c.2.1, c.2.1)) (by norm_num) hc (low (by norm_num)) ((yh_low r h X hc (by norm_num)).mpr ?_)
    obtain ⟨j, hj⟩ := m
    change Ind r h (X ⟨c.2.1, h2.1⟩)
    rw [hj]; exact ind_pt r h _
  · intro a ha b hb qa mb _
    have hc : In n (7, a, b, b) := ⟨ha, hb, hb⟩
    obtain ⟨s, m, -⟩ := dia_sign r h (X := X) (c := (7, a, b, b)) (by norm_num) hc
      ⟨fun e => by simp at e, fun _ => ⟨qa.imp id (dia_mark r h _).mp, (dia_mark r h _).mp mb⟩⟩
    cases s
    · exact .inr m
    · exact .inl m

/-- **A map that carries copies of the new patterns to copies carries copies of decomposed patterns to copies.** -/
theorem carry {g : (plus r h).Iter I → (plus r' h').Iter J} (H : ∀ (D : FinPat) x, CopY r h D.1 x → CopY r' h' D.1 (g ∘ x)) (D : DPat)
    (x : Fin D.1.1 → (plus r h).Iter I) (hx : Cop r h (patx D.1) x) : Cop r' h' (patx D.1) (g ∘ x) := by
  obtain ⟨N, hN⟩ := exists_bound (patx D.1)
  choose L hL using fun a => all_named r h (x a)
  let v : List (Tm I) := [(none, [])] :: ((List.range N).map (fun j => [(none, [j])]) ++ List.ofFn L)
  let X := ptl r h (clo v)
  have n0 : 0 < (clo v).length := by simp [clo, v]
  have x0 : X ⟨0, n0⟩ = pt r h [(none, [])] := by simp [X, ptl, clo, v]
  have G := dia_good r h (ty_full r h 0 v) n0 x0
  have K := H ⟨dia r h X, G⟩ X fun f hf hc => ((mem_dia r h).mp hf).2.trans ⟨fun ⟨_, k⟩ => k, fun k => ⟨hc, k⟩⟩ |>.symm
  have same {c : Cd} (h1 : c.1 < 8) (h2 : In (clo v).length c) (h3 : Al r h X c) : yh r h X c h2 ↔ yh r' h' (g ∘ X) c h2 := by
    obtain ⟨b, m, e⟩ := dia_sign r h h1 h2 h3
    exact e.symm.trans (K _ m h2).symm
  have low {c : Cd} (l : c.1 < 5) : Al r h X c := ⟨fun e => by omega, fun e => by omega⟩
  have at' {M : Tm I} (hM : M ∈ v) : ∃ a, X a = pt r h M := by
    obtain ⟨a, e, -⟩ := ptl_mem r h (mem_clo.mpr (.inl hM) : M ∈ clo v)
    exact ⟨a, e⟩
  -- 1 and the marks are fixed
  have g0 : g (X ⟨0, n0⟩) = qp r' h' 0 := by
    have hc : In (clo v).length (3, 0, 0, 0) := ⟨n0, n0, n0⟩
    have := same (c := (3, 0, 0, 0)) (by norm_num) hc (low (by norm_num))
    rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
    exact this.mp x0
  have ex (j : ℕ) (hj : j < N) : ∃ a, X a = pow r h j := at' (by simp [v]; exact .inl hj)
  have fix (j : ℕ) : j < N → ∃ a, X a = pow r h j ∧ g (X a) = pow r' h' j := by
    have go {a b : Fin (clo v).length} {k : ℕ} (ha : X a = qp r h k) (ga : g (X a) = qp r' h' k) (sm : a.1 = 0 ∨ Mark r h (X a))
        (hb : X b = pow r h k) : g (X b) = pow r' h' k := by
      have hc : In (clo v).length (7, a.1, b.1, b.1) := ⟨a.2, b.2, b.2⟩
      have := same (c := (7, a.1, b.1, b.1)) (by norm_num) hc ⟨fun e => by simp at e, fun _ => ⟨sm.imp id fun m => ⟨a.2, m⟩, b.2, k, hb⟩⟩
      rw [yh_next r h X hc rfl, yh_next r' h' _ hc rfl] at this
      obtain ⟨i, e1, e2⟩ := this.mp ⟨k, ha, hb⟩
      have e1 : g (X a) = qp r' h' i := e1
      rw [(qp_strict r' h').injective (ga.symm.trans e1)]
      exact e2
    induction j with
    | zero =>
      intro hj
      obtain ⟨b, hb⟩ := ex 0 hj
      exact ⟨b, hb, go (a := ⟨0, n0⟩) x0 g0 (.inl rfl) hb⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, ha, ga⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := ex (j+1) hj
      exact ⟨b, hb, go (k := j+1) ha ga (.inr ⟨j, ha⟩) hb⟩
  -- the points x a
  choose e he using fun a => at' (M := L a) (by simp [v])
  have xe : X ∘ e = x := funext fun a => (he a).trans (hL a)
  intro f hf
  rw [← hx f hf, ← xe]
  have fN := hN f hf
  obtain ⟨f, s⟩ := f
  rcases f with f | a | ⟨j, a, b⟩
  · obtain ⟨hc, k⟩ := factx_codex (Fx.map e (.base f))
    have l : (codex (Fx.map e (.base f))).1 < 5 := by
      rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
      · exact (by norm_num : 0 < 5)
      · exact (by norm_num : 1 < 5)
      · exact (by norm_num : 2 < 5)
      · exact (by norm_num : 3 < 5)
    have := same (by omega) hc (low l)
    rw [yh_low r h X hc l, yh_low r' h' _ hc l, k, fholds_map, fholds_map] at this
    exact this.symm
  · have hc : In (clo v).length (4, (e a).1, (e a).1, (e a).1) := ⟨(e a).2, (e a).2, (e a).2⟩
    have := same (c := (4, (e a).1, (e a).1, (e a).1)) (by norm_num) hc (low (by norm_num))
    rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
    exact this.symm
  · have hj : j < N := fN
    obtain ⟨m, hm, gm⟩ := fix j hj
    have hc : In (clo v).length (5, (e a).1, m.1, (e b).1) := ⟨(e a).2, m.2, (e b).2⟩
    have := same (c := (5, (e a).1, m.1, (e b).1)) (by norm_num) hc ⟨fun _ => ⟨m.2, j, hm⟩, fun k => by simp at k⟩
    rw [yh_tim r h X hc rfl, yh_tim r' h' _ hc rfl] at this
    have this : Tim r h (X (e a)) (X m) (X (e b)) ↔ Tim r' h' (g (X (e a))) (g (X m)) (g (X (e b))) := this
    rw [gm, hm, tim_pow, tim_pow] at this
    exact this.symm

end

/-- **Recovery**: the maps that carry copies to copies are the shifts. -/
theorem fin_recover (w w' : Iterate.{u, v}) : fin.Recover w w' := by
  intro g
  constructor
  · intro H
    exact (decomp_recover w w' g).mp fun D x hx => carry w.reg w.unc w'.reg w'.unc H D x hx
  · rintro ⟨σ, hσ, e⟩ D x hx f hf hc
    choose L hL using fun a => all_named w.reg w.unc (x a)
    obtain rfl : (fun a => pt w.reg w.unc (L a)) = x := funext hL
    refine Iff.trans ?_ (hx f hf hc)
    refine Iff.trans (iff_of_eq ?_) (yh_ren w.reg w.unc w'.reg w'.unc hσ L f.1 hc)
    exact congrArg (fun y => yh w'.reg w'.unc y f.1 hc) (funext fun a => e (L a))

/-- **A level with finitely many relations, with real addition, that passes the test**, for all regular uncountable θ and all well-orders of the indices. -/
theorem fin_passes : (fin.{u, v}).Passes := Level.passes_of fin_occ fin_uniform fin_recover

theorem fin_common : (fin.{u, v}).Common := decomp_common

/-- Eight symbols with three places. -/
abbrev finLang : Lang := ⟨Fin 8, fun _ => 3⟩

/-- **It is a level of a finite language.** -/
theorem fin_lang : (fin.{u, v}).OfLang finLang := by
  let cc {A : Type} (f : A → ℕ) (s : Fin 8) (x : Fin 3 → A) : Cd := (s.val, f (x 0), f (x 1), f (x 2))
  have hi {n : ℕ} (s : Fin 8) (x : Fin 3 → Fin n) : In n (cc Fin.val s x) := ⟨(x 0).2, (x 1).2, (x 2).2⟩
  refine ⟨fun (w : Iterate.{u, v}) s (y : Fin 3 → (plus w.reg w.unc).Iter w.I) => yh w.reg w.unc y (cc Fin.val s id) (hi s id),
    fun _ => True, fun (D : FinPat) s (x : Fin 3 → Fin D.1.1) => (cc Fin.val s x, true) ∈ D.1.2,
    fun (D : FinPat) s (x : Fin 3 → Fin D.1.1) => (cc Fin.val s x, false) ∈ D.1.2,
    fun (D : FinPat) (w : Iterate.{u, v}) (c : Fin D.1.1 → (plus w.reg w.unc).Iter w.I) => ?_⟩
  have key {n : ℕ} (c : Fin n → (plus w.reg w.unc).Iter w.I) (s : Fin 8) (x : Fin 3 → Fin n) :
      yh w.reg w.unc (c ∘ x) (cc Fin.val s id) (hi s id) ↔ yh w.reg w.unc c (cc Fin.val s x) (hi s x) := by
    by_cases l : s.val < 5
    · rw [yh_low _ _ _ _ l, yh_low _ _ _ _ l]
      have : factx (cc Fin.val s x) (hi s x) = (factx (cc Fin.val s id) (hi s id)).map x := by
        simp only [factx, fact, cc]
        split_ifs <;> rfl
      rw [this, fholds_map]
    · unfold yh
      rw [if_neg (show ¬ (cc Fin.val s id).1 < 5 from l), if_neg (show ¬ (cc Fin.val s x).1 < 5 from l)]
      rfl
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (key c s x).mpr ((H _ m (hi s x)).mpr rfl), fun m k => Bool.false_ne_true ((H _ m (hi s x)).mp ((key c s x).mp k))⟩⟩
  · rintro ⟨-, H⟩ ⟨⟨k, i, j, l⟩, b⟩ hf hc
    have := H ⟨k, (D.2.2.2.1 _ hf).1⟩ ![⟨i, hc.1⟩, ⟨j, hc.2.1⟩, ⟨l, hc.2.2⟩]
    cases b
    · exact iff_of_false (fun t => this.2 hf ((key c _ _).mpr t)) Bool.false_ne_true
    · exact iff_of_true ((key c _ _).mp (this.1 hf)) rfl

end LogicUnity.CrossRepo.MainBench
