import LogicUnity.CrossRepo.RoadCoreGenProg
import LogicUnity.CrossRepo.RoadCoreGenCore

/-!
# The program computes the generated orders

`Rep D s`: the finite data `D` describe the stage `s`. The test `Fs.move` agrees with the allowed insertions (`move_iff`), a step of the program is a step of the
generation (`rep_step`), the list of the tasks is fair (`el_fair`), so the program lists the points of `C_k^∞` (`zk_eq`). `core_type_prog` is the theorem on the type of
the core for these orders.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RoadFree (emp emp_mod Ck ck_clo Pt Str Laws Tm Rea Clo Fair Stg Ok Move Tri act run run_ok free tmpl mem_tmpl1 mem_tmpl2 mem_tmplx mem_map1 mem_mapx map_par io iq iq_lt iq_inj
  io_or_iq io_ne_iq w0 ev il ir ins Fit Pos Via wp single_lt_single map_lt_on map_le_on map_lt_iff map_le_iff pt_single)

/-! ### Lists of names and lists of points -/

lemma iqm : ∀ x ∈ (Set.univ : Set ℚ), ∀ y ∈ (Set.univ : Set ℚ), x < y → (iq x : O ⊕ₗ ℚ) < iq y := fun _ _ _ _ h => iq_lt.2 h

lemma mlt {l l' : List ℚ} : l.map (iq (A := O)) < l'.map iq ↔ l < l' := map_lt_iff iqm (by simp) (by simp)
lemma mle {l l' : List ℚ} : l.map (iq (A := O)) ≤ l'.map iq ↔ l ≤ l' := map_le_iff iqm (by simp) (by simp)
lemma minj {l l' : List ℚ} (h : l.map (iq (A := O)) = l'.map iq) : l = l' := List.map_injective_iff.2 (fun _ _ h => iq_inj.1 h) h

/-- An entry of a pattern over names, as an entry over points. -/
def em {n : ℕ} : ℚ ⊕ₗ Fin n → (O ⊕ₗ ℚ) ⊕ₗ Fin n := ev (fun x => il (iq x)) ir

lemma em_inj {n : ℕ} : Function.Injective (em (n := n)) := by
  intro x y h
  induction x using Lex.rec with | _ x =>
  induction y using Lex.rec with | _ y =>
  rcases x with x | i <;> rcases y with y | j
  · have h : (il (iq x) : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = il (iq y) := h
    simp at h; rw [h]
  · exact absurd (show (il (iq x) : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = ir j from h) (by simp)
  · exact absurd (show (ir i : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = il (iq y) from h) (by simp)
  · have h : (ir i : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = ir j := h
    simp at h; rw [h]

lemma em_ev {n : ℕ} (t : List (ℚ ⊕ₗ Fin n)) (g : Fin n → ℚ) : (t.map em).map (ev id fun i => (iq (g i) : O ⊕ₗ ℚ)) = (t.map (ev id g)).map iq := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  induction z using Lex.rec with | _ z =>
  rcases z with x | i <;> rfl

lemma em_par {n : ℕ} {t : List (ℚ ⊕ₗ Fin n)} {y : O ⊕ₗ ℚ} : il y ∈ t.map em ↔ ∃ x, il x ∈ t ∧ y = iq x := by
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    induction z using Lex.rec with | _ z =>
    rcases z with x | i
    · have e : (il (iq x) : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = il y := e
      exact ⟨x, hz, by simpa using e.symm⟩
    · exact absurd (show (ir i : (O ⊕ₗ ℚ) ⊕ₗ Fin n) = il y from e) (by simp)
  · rintro ⟨x, hx, rfl⟩; exact List.mem_map.2 ⟨_, hx, rfl⟩

lemma inF_iff {n : ℕ} {F : Finset ℚ} {t : List (ℚ ⊕ₗ Fin n)} : (∀ z ∈ t, Fs.inF F z) ↔ ∀ x, il x ∈ t → x ∈ F := by
  constructor
  · intro h x hx; exact h _ hx
  · intro h z hz
    induction z using Lex.rec with | _ z =>
    rcases z with x | i
    · exact h x hz
    · trivial

/-! ### Data for a stage -/

/-- `D` describes the stage `s`. -/
structure Rep (D : Fs) (s : Stg O) : Prop where
  ok : Ok emp s
  z : s.Z = D.Z
  hist : s.hist = D.hist
  r1 : ∀ x l, s.K.R1 (iq x) (l.map iq) ↔ D.R1 x l
  r2 : ∀ x y, s.K.R2 (iq x) (iq y) ↔ (x, y) ∈ D.g2
  gv : ∀ p ∈ D.g1, D.R1 p.1 p.2

variable {D : Fs} {s : Stg O} {d : ℚ} {P : Tm ℚ} {μ : Finset (Fin P.n)}

namespace Rep
variable (r : Rep D s)
include r

lemma mem {x : ℚ} : (iq x : O ⊕ₗ ℚ) ∈ s.K.E ↔ x ∈ D.Z := by rw [r.ok.inv.eq, r.z]

lemma nw {x : O ⊕ₗ ℚ} (hx : x ∈ s.K.E) : ∃ q ∈ D.Z, x = iq q := by
  rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · exact (r.ok.inv.eo.1 hx).elim
  · exact ⟨q, r.mem.1 hx, rfl⟩

lemma lst {l : List (O ⊕ₗ ℚ)} (h : ∀ x ∈ l, x ∈ s.K.E) : ∃ l' : List ℚ, l = l'.map iq := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨l', rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨q, -, rfl⟩ := r.nw (h x (by simp))
    exact ⟨q :: l', rfl⟩

lemma src {x : ℚ} {l} (h : D.R1 x l) : x ∈ D.Z := r.mem.1 (r.ok.inv.laws.s1 ((r.r1 x l).2 h)).1

lemma g2 {x y : ℚ} (h : (x, y) ∈ D.g2) : x ∈ D.Z ∧ y ∈ D.Z ∧ x < y := by
  have := r.ok.inv.laws.s2 ((r.r2 x y).2 h)
  exact ⟨r.mem.1 this.1, r.mem.1 this.2.1, iq_lt.1 this.2.2⟩

lemma fin {F : Finset (O ⊕ₗ ℚ)} (h : ∀ x ∈ F, x ∈ s.K.E) : ∃ F₀ ∈ D.Z.powerset, ∀ y, y ∈ F ↔ ∃ x ∈ F₀, y = iq x := by
  classical
  refine ⟨D.Z.filter fun x => iq x ∈ F, by simp, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨q, hq, rfl⟩ := r.nw (h y hy)
    exact ⟨q, Finset.mem_filter.2 ⟨hq, hy⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2

end Rep

/-! ### The test -/

/-- An allowed insertion, taken apart. -/
lemma move_inv {d : ℚ} {P' : Tm (O ⊕ₗ ℚ)} {μ : Finset (Fin P'.n)} (h : Move emp s d P' μ) : ∃ (g : Fin P'.n → ℚ) (T : Finset (List ((O ⊕ₗ ℚ) ⊕ₗ Fin P'.n))) (F : Finset (O ⊕ₗ ℚ)),
    P'.P1 = (tmpl s.K (fun i => iq (g i)) T F).P1 ∧ P'.P2 = (tmpl s.K (fun i => iq (g i)) T F).P2 ∧ P'.Px = (tmpl s.K (fun i => iq (g i)) T F).Px ∧ StrictMono g ∧
    (∀ i, iq (g i) ∈ s.K.E) ∧ (∀ x ∈ F, x ∈ s.K.E) ∧
    ((μ = ∅ ∧ (∀ x ∈ F, x < iq d) ∧ ∃ b, s.K.R1 (iq d) b ∧ (∀ i, d ≤ g i ∧ [iq (g i)] < b) ∧ ∀ i t, (i, t) ∈ P'.P1 → t.map (ev id fun i => iq (g i)) < b) ∨
     ((∀ x ∈ F, x < iq d) ∧ ∃ b, s.K.R2 (iq d) (iq b) ∧ (∀ i, d ≤ g i ∧ g i < b) ∧
      (∀ x i, s.K.R2 x (iq d) → s.K.R2 x (iq (g i)) → ∃ x' ∈ F, (x' = x ∨ s.K.R2 x x') ∧ s.K.R2 x' (iq (g i))) ∧ ∀ i, i ∈ μ ↔ s.K.R1 (iq (g i)) [iq b]) ∨
     (μ = ∅ ∧ ∃ M ∈ s.hist, ∃ a ∈ M, s.K.R2 (iq a) (iq d) ∧ (∀ i, g i < a ∧ ∀ z ∈ M, z < a → z < g i) ∧ ∀ x ∈ F, x < iq a ∧ ∀ z, x = iq z → z ∈ M)) := by
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF =>
    exact ⟨g, T, F, rfl, rfl, rfl, hg, fun i => (hgb i).1, fun x hx => (hF x hx).1, .inl ⟨rfl, fun x hx => (hF x hx).2, b, hab, fun i => (hgb i).2, hT⟩⟩
  | d2 _ b n g T F hab hg hgb hF hB =>
    exact ⟨g, T, F, rfl, rfl, rfl, hg, fun i => (hgb i).1, fun x hx => (hF x hx).1, .inr (.inl ⟨fun x hx => (hF x hx).2, b, hab, fun i => (hgb i).2, hB, fun i => by simp; exact fun _ => Finset.mem_univ i⟩)⟩
  | u M a _ n g T F hM ha hab hg hgb hF =>
    exact ⟨g, T, F, rfl, rfl, rfl, hg, fun i => (hgb i).1, fun x hx => (hF x hx).1, .inr (.inr ⟨rfl, M, hM, a, ha, hab, fun i => (hgb i).2, fun x hx => (hF x hx).2⟩)⟩
  | v c _ P hc => exact hc.elim

lemma move_inv' {d : ℚ} {n : ℕ} {A : Finset (Fin n × List ((O ⊕ₗ ℚ) ⊕ₗ Fin n))} {B : Finset (Fin n × Fin n)} {C : Finset ((O ⊕ₗ ℚ) × Fin n)} {μ : Finset (Fin n)}
    (h : Move emp s d ⟨n, A, B, C⟩ μ) : ∃ (g : Fin n → ℚ) (T : Finset (List ((O ⊕ₗ ℚ) ⊕ₗ Fin n))) (F : Finset (O ⊕ₗ ℚ)),
    A = (tmpl s.K (fun i => iq (g i)) T F).P1 ∧ B = (tmpl s.K (fun i => iq (g i)) T F).P2 ∧ C = (tmpl s.K (fun i => iq (g i)) T F).Px ∧ StrictMono g ∧
    (∀ i, iq (g i) ∈ s.K.E) ∧ (∀ x ∈ F, x ∈ s.K.E) ∧
    ((μ = ∅ ∧ (∀ x ∈ F, x < iq d) ∧ ∃ b, s.K.R1 (iq d) b ∧ (∀ i, d ≤ g i ∧ [iq (g i)] < b) ∧ ∀ i t, (i, t) ∈ A → t.map (ev id fun i => iq (g i)) < b) ∨
     ((∀ x ∈ F, x < iq d) ∧ ∃ b, s.K.R2 (iq d) (iq b) ∧ (∀ i, d ≤ g i ∧ g i < b) ∧
      (∀ x i, s.K.R2 x (iq d) → s.K.R2 x (iq (g i)) → ∃ x' ∈ F, (x' = x ∨ s.K.R2 x x') ∧ s.K.R2 x' (iq (g i))) ∧ ∀ i, i ∈ μ ↔ s.K.R1 (iq (g i)) [iq b]) ∨
     (μ = ∅ ∧ ∃ M ∈ s.hist, ∃ a ∈ M, s.K.R2 (iq a) (iq d) ∧ (∀ i, g i < a ∧ ∀ z ∈ M, z < a → z < g i) ∧ ∀ x ∈ F, x < iq a ∧ ∀ z, x = iq z → z ∈ M)) :=
  move_inv h

lemma mv_of {n : ℕ} {A A' : Finset (Fin n × List ((O ⊕ₗ ℚ) ⊕ₗ Fin n))} {B B' : Finset (Fin n × Fin n)} {C C' : Finset ((O ⊕ₗ ℚ) × Fin n)} {μ : Finset (Fin n)}
    (h1 : A = A') (h2 : B = B') (h3 : C = C') (h : Move emp s d ⟨n, A', B', C'⟩ μ) : Move emp s d ⟨n, A, B, C⟩ μ := by
  subst h1 h2 h3; exact h

/-- The conditions on an entry of a full pattern. -/
lemma cond (r : Rep D s) {F : Finset (O ⊕ₗ ℚ)} {F₀ : Finset ℚ} (hF : ∀ y, y ∈ F ↔ ∃ x ∈ F₀, y = iq x) {n : ℕ} (g : Fin n → ℚ) (i : Fin n) (t : List (ℚ ⊕ₗ Fin n)) :
    ((∀ x, il x ∈ t.map em → x ∈ F) ∧ s.K.R1 (iq (g i)) ((t.map em).map (ev id fun i => iq (g i)))) ↔ ((∀ z ∈ t, Fs.inF F₀ z) ∧ D.R1 (g i) (t.map (ev id g))) := by
  rw [em_ev, r.r1, inF_iff]
  refine and_congr_left fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · obtain ⟨x', h1, h2⟩ := (hF _).1 (h (iq x) (em_par.2 ⟨x, hx, rfl⟩))
    rwa [iq_inj.1 h2]
  · obtain ⟨x, hx, rfl⟩ := em_par.1 hy
    exact (hF _).2 ⟨x, h x hx, rfl⟩

lemma em_ir {n : ℕ} (j : Fin n) : ([ir j] : List (ℚ ⊕ₗ Fin n)).map em = [ir j] := rfl

/-- The first part of a pattern over points. -/
noncomputable abbrev mP (P : Tm ℚ) : Finset (Fin P.n × List ((O ⊕ₗ ℚ) ⊕ₗ Fin P.n)) := (P.map (iq (A := O))).P1

lemma mem_mP {P : Tm ℚ} {i : Fin P.n} {t : List ((O ⊕ₗ ℚ) ⊕ₗ Fin P.n)} : (i, t) ∈ mP P ↔ ∃ s : List (ℚ ⊕ₗ Fin P.n), (i, s) ∈ P.P1 ∧ t = s.map em := mem_map1

lemma mem_full {P : Tm ℚ} {i : Fin P.n} {t : List (ℚ ⊕ₗ Fin P.n)} : (i, t.map em) ∈ mP P ↔ (i, t) ∈ P.P1 := by
  rw [mem_mP]
  constructor
  · rintro ⟨t', h, e⟩; rwa [List.map_injective_iff.2 em_inj e]
  · exact fun h => ⟨t, h, rfl⟩

/-- **The test of the program is right.** -/
theorem move_iff (r : Rep D s) : Move emp s d (P.map iq) μ ↔ D.move d P μ := by
  classical
  constructor
  · intro h
    obtain ⟨g, T, F, e1, e2, e3, hg, gE, FE, c⟩ := move_inv' (n := P.n) (A := mP P) (B := P.P2) (C := (P.map (iq (A := O))).Px) h
    obtain ⟨F₀, hF₀, hF⟩ := r.fin FE
    have m1 : ∀ i (t : List (ℚ ⊕ₗ Fin P.n)), (i, t) ∈ P.P1 ↔ (t.map em ∈ T ∨ ∃ j, t.map em = [ir j]) ∧ (∀ z ∈ t, Fs.inF F₀ z) ∧ D.R1 (g i) (t.map (ev id g)) := fun i t => by
      rw [← mem_full, e1]
      exact mem_tmpl1.trans (and_congr_right fun _ => cond r hF g i t)
    refine ⟨g, Fintype.mem_piFinset.2 fun i => r.mem.1 (gE i), fun i j l => hg l, F₀, hF₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext ⟨i, t⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image, Finset.mem_image, m1]
      refine and_congr_left fun hc => ⟨fun h => ⟨Finset.mem_univ _, ?_⟩, fun h => ?_⟩
      · exact .inl ⟨(i, t), (m1 i t).2 ⟨h, hc⟩, rfl⟩
      · rcases h.2 with ⟨⟨i', t'⟩, h3, h4⟩ | ⟨j, -, h⟩
        · have h4 : t' = t := h4
          rw [← h4]; exact ((m1 _ _).1 h3).1
        · have h : [ir j] = t := h
          exact .inr ⟨j, by rw [← h]; rfl⟩
    · ext ⟨i, j⟩
      rw [Finset.mem_filter, ← r.r2]
      rw [e2]; exact mem_tmpl2.trans (and_iff_right (Finset.mem_univ _)).symm
    · ext ⟨x, i⟩
      rw [Finset.mem_filter, Finset.mem_product, ← r.r2]
      have : (x, i) ∈ P.Px ↔ ((iq x : O ⊕ₗ ℚ), i) ∈ (P.map (iq (A := O))).Px := by
        rw [mem_mapx]; exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => by rwa [iq_inj.1 e]⟩
      rw [this, e3]
      refine mem_tmplx.trans (and_congr_left fun _ => ?_)
      rw [hF]
      exact ⟨fun ⟨y, h, e⟩ => ⟨by rwa [iq_inj.1 e], Finset.mem_univ _⟩, fun h => ⟨x, h.1, rfl⟩⟩
    · rcases c with ⟨m0, c1, b, c2, c3, c4⟩ | ⟨c1, b, c2, c3, c4, c5⟩ | ⟨m0, M, hM, a, ha, c2, c3, c4⟩
      · obtain ⟨b, rfl⟩ := r.lst (r.ok.inv.laws.s1 c2).2.1.1
        obtain ⟨-, -, -, p, hp, h1, h2⟩ := (r.r1 _ _).1 c2
        refine .inl ⟨m0, fun x hx => iq_lt.1 (c1 _ ((hF _).2 ⟨x, hx, rfl⟩)), p, hp, h1, fun i => ⟨(c3 i).1, lt_of_lt_of_le ?_ h2⟩, fun q hq => lt_of_lt_of_le ?_ h2⟩
        · exact (mlt (l := [g i])).1 (c3 i).2
        · have := c4 q.1 _ (mem_full.2 hq)
          rw [em_ev] at this; exact mlt.1 this
      · refine .inr (.inl ⟨fun x hx => iq_lt.1 (c1 _ ((hF _).2 ⟨x, hx, rfl⟩)), b, (r.g2 ((r.r2 _ _).1 c2)).2.1, (r.r2 _ _).1 c2, c3, fun x _ i h => ?_, ?_⟩)
        · obtain ⟨x', h1, h2, h3⟩ := c4 (iq x) i ((r.r2 _ _).2 h.1) ((r.r2 _ _).2 h.2)
          obtain ⟨y, hy, rfl⟩ := (hF _).1 h1
          exact ⟨y, hy, h2.imp iq_inj.1 (r.r2 _ _).1, (r.r2 _ _).1 h3⟩
        · ext i
          rw [Finset.mem_filter, ← r.r1]
          exact (c5 i).trans (and_iff_right (Finset.mem_univ _)).symm
      · refine .inr (.inr ⟨m0, M, r.hist ▸ hM, a, ha, (r.r2 _ _).1 c2, c3, fun x hx => ?_⟩)
        have := c4 _ ((hF _).2 ⟨x, hx, rfl⟩)
        exact ⟨iq_lt.1 this.1, this.2 x rfl⟩
  · rintro ⟨g, hg, gm, F₀, hF₀, ⟨e1, e2, e3⟩, c⟩
    have hg := fun i => Fintype.mem_piFinset.1 hg i
    have hF₀ := Finset.mem_powerset.1 hF₀
    let F : Finset (O ⊕ₗ ℚ) := F₀.image iq
    have hF : ∀ y, y ∈ F ↔ ∃ x ∈ F₀, y = iq x := fun y => by simp [F, eq_comm]
    let T : Finset (List ((O ⊕ₗ ℚ) ⊕ₗ Fin P.n)) := (P.P1.image Prod.snd).image fun t => t.map em
    have m1 : ∀ i (t : List (ℚ ⊕ₗ Fin P.n)), (i, t) ∈ P.P1 ↔ (t ∈ P.P1.image Prod.snd ∨ ∃ j, t = [ir j]) ∧ (∀ z ∈ t, Fs.inF F₀ z) ∧ D.R1 (g i) (t.map (ev id g)) := fun i t => by
      constructor
      · intro h
        refine ⟨.inl (Finset.mem_image.2 ⟨_, h, rfl⟩), ?_⟩
        rw [e1] at h; exact (Finset.mem_filter.1 h).2
      · rintro ⟨h1, h2⟩
        rw [e1, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
        exact ⟨⟨Finset.mem_univ _, h1.imp id fun ⟨j, h⟩ => Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩⟩, h2⟩
    have q1 : mP P = (tmpl s.K (fun i => iq (g i)) T F).P1 := by
      ext ⟨i, t'⟩
      refine Iff.trans ?_ mem_tmpl1.symm
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ := mem_mP.1 h
        have := (m1 i t).1 ht
        exact ⟨.inl (Finset.mem_image_of_mem _ (Finset.mem_image.2 ⟨_, ht, rfl⟩)), (cond r hF g i t).2 this.2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨t, rfl, h3⟩ : ∃ t : List (ℚ ⊕ₗ Fin P.n), t' = t.map em ∧ (t ∈ P.P1.image Prod.snd ∨ ∃ j, t = [ir j]) := by
          rcases h1 with h1 | ⟨j, h1⟩
          · obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h1; exact ⟨t, e.symm, .inl ht⟩
          · exact ⟨[ir j], h1, .inr ⟨j, rfl⟩⟩
        exact mem_full.2 ((m1 i t).2 ⟨h3, (cond r hF g i t).1 h2⟩)
    have q2 : P.P2 = (tmpl s.K (fun i => iq (g i)) T F).P2 := by
      ext ⟨i, j⟩
      refine Iff.trans ?_ mem_tmpl2.symm
      rw [r.r2, e2, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
    have q3 : (P.map (iq (A := O))).Px = (tmpl s.K (fun i => iq (g i)) T F).Px := by
      ext ⟨y, i⟩
      refine Iff.trans mem_mapx (Iff.trans ?_ mem_tmplx.symm)
      constructor
      · rintro ⟨x, h, rfl⟩
        rw [e3, Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(hF _).2 ⟨x, h.1.1, rfl⟩, (r.r2 _ _).2 h.2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx, rfl⟩ := (hF _).1 h1
        refine ⟨x, ?_, rfl⟩
        rw [e3, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, Finset.mem_univ _⟩, (r.r2 _ _).1 h2⟩
    have FE : ∀ x ∈ F, x ∈ s.K.E := fun x hx => by obtain ⟨y, hy, rfl⟩ := (hF _).1 hx; exact r.mem.2 (hF₀ hy)
    have FL : ∀ {a : ℚ}, (∀ x ∈ F₀, x < a) → ∀ x ∈ F, x < iq a := fun h x hx => by obtain ⟨y, hy, rfl⟩ := (hF _).1 hx; exact iq_lt.2 (h y hy)
    have gm : StrictMono g := fun i j l => gm i j l
    rcases c with ⟨rfl, c1, p, hp, rfl, c3, c4⟩ | ⟨c1, b, hb, c2, c3, c4, c5⟩ | ⟨rfl, M, hM, a, ha, c2, c3, c4⟩
    · refine mv_of q1 q2 q3 (Move.d1 p.1 (p.2.map iq) P.n g T F ((r.r1 _ _).2 (r.gv p hp)) gm (fun i => ⟨r.mem.2 (hg i), (c3 i).1, ?_⟩) (fun i t h => ?_)
        fun x hx => ⟨FE x hx, FL c1 x hx⟩)
      · exact (mlt (l := [g i])).2 (c3 i).2
      · have h : (i, t) ∈ mP P := by rw [q1]; exact h
        obtain ⟨t, ht, rfl⟩ := mem_mP.1 h
        have := mlt.2 (c4 _ ht)
        rw [← em_ev] at this; exact this
    · have hμ : μ = (Finset.univ : Finset (Fin P.n)).filter fun i => s.K.R1 (iq (g i)) [iq b] := by
        rw [c5]; ext i
        rw [Finset.mem_filter, Finset.mem_filter, ← r.r1]; rfl
      rw [hμ]
      refine mv_of q1 q2 q3 (Move.d2 d b P.n g T F ((r.r2 _ _).2 c2) gm (fun i => ⟨r.mem.2 (hg i), c3 i⟩) (fun x hx => ⟨FE x hx, FL c1 x hx⟩) fun x i h1 h2 => ?_)
      obtain ⟨y, hy, rfl⟩ := r.nw (r.ok.inv.laws.s2 h1).1
      obtain ⟨x', h3, h4, h5⟩ := c4 y hy i ⟨(r.r2 _ _).1 h1, (r.r2 _ _).1 h2⟩
      exact ⟨iq x', (hF _).2 ⟨x', h3, rfl⟩, h4.imp iq_inj.2 (r.r2 _ _).2, (r.r2 _ _).2 h5⟩
    · refine mv_of q1 q2 q3 (Move.u M a d P.n g T F (r.hist ▸ hM) ha ((r.r2 _ _).2 c2) gm (fun i => ⟨r.mem.2 (hg i), c3 i⟩) fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := (hF _).1 hx
      exact ⟨FE _ hx, iq_lt.2 (c4 y hy).1, fun z hz => iq_inj.1 hz ▸ (c4 y hy).2⟩

/-! ### A step -/

lemma pos_eq (Z : Finset ℚ) (d : ℚ) (n : ℕ) : Fs.pos Z d n = RoadFree.pos Z d n := by
  funext i
  have : Fs.low Z d = RoadFree.low Z d := by unfold Fs.low RoadFree.low; congr!
  unfold Fs.pos RoadFree.pos; rw [this]

/-- The task as data for the generation. -/
noncomputable def tri (t : Fs.Task) : Tri O := (t.1, ⟨t.2.1.map iq, t.2.2⟩)

lemma ins_g1 (p : ℚ × List ℚ) : p ∈ (D.insert d P μ).g1 ↔ p ∈ D.g1 ∨ (∃ i t, (i, t) ∈ P.P1 ∧ p = (Fs.pos D.Z d P.n i, t.map (ev id (Fs.pos D.Z d P.n)))) ∨
    (∃ i ∈ μ, p = (Fs.pos D.Z d P.n i, [d])) ∨ ∃ i ∈ μ, ∃ q ∈ D.g1, q.1 = d ∧ p = (Fs.pos D.Z d P.n i, q.2) := by
  unfold Fs.insert
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, or_assoc, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_)) <;> rw [Finset.mem_image]
  · exact ⟨fun ⟨⟨i, t⟩, h, e⟩ => ⟨i, t, h, e.symm⟩, fun ⟨i, t, h, e⟩ => ⟨(i, t), h, e.symm⟩⟩
  · exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩
  · constructor
    · rintro ⟨⟨i, q⟩, h, e⟩
      have h := Finset.mem_filter.1 h
      exact ⟨i, (Finset.mem_product.1 h.1).1, q, (Finset.mem_product.1 h.1).2, h.2, e.symm⟩
    · rintro ⟨i, h, q, hq, h1, e⟩
      exact ⟨(i, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h, hq⟩, h1⟩, e.symm⟩

lemma ins_g2 (p : ℚ × ℚ) : p ∈ (D.insert d P μ).g2 ↔ p ∈ D.g2 ∨ (∃ z i, (z, i) ∈ P.Px ∧ p.1 ∈ D.Z ∧ (z = p.1 ∨ (p.1, z) ∈ D.g2) ∧ p.2 = Fs.pos D.Z d P.n i) ∨
    ∃ i j, (i, j) ∈ P.P2 ∧ p = (Fs.pos D.Z d P.n i, Fs.pos D.Z d P.n j) := by
  unfold Fs.insert
  rw [Finset.mem_union, Finset.mem_union, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;> rw [Finset.mem_image]
  · constructor
    · rintro ⟨⟨⟨z, i⟩, x⟩, h, rfl⟩
      have h := Finset.mem_filter.1 h
      exact ⟨z, i, (Finset.mem_product.1 h.1).1, (Finset.mem_product.1 h.1).2, h.2, rfl⟩
    · rintro ⟨z, i, h, h1, h2, h3⟩
      exact ⟨((z, i), p.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h, h1⟩, h2⟩, Prod.ext rfl h3.symm⟩
  · exact ⟨fun ⟨⟨i, j⟩, h, e⟩ => ⟨i, j, h, e.symm⟩, fun ⟨i, j, h, e⟩ => ⟨(i, j), h, e.symm⟩⟩

lemma ins_Z {x : ℚ} : x ∈ (D.insert d P μ).Z ↔ x ∈ D.Z ∨ ∃ i, x = Fs.pos D.Z d P.n i := by
  unfold Fs.insert
  rw [Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨i, _, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h.symm⟩⟩

/-- The structure after the insertion. -/
noncomputable def insO (s : Stg O) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) (w : Fin P.n → ℚ) : Str (O ⊕ₗ ℚ) := ins s.K (iq d) (P.map iq) μ fun i => iq (w i)

lemma insO_r1 {w : Fin P.n → ℚ} {x : ℚ} {l : List ℚ} : (insO s d P μ w).R1 (iq x) (l.map iq) ↔ Pt (insO s d P μ w).E (l.map iq) ∧ [(iq x : O ⊕ₗ ℚ)] < l.map iq ∧
    ((iq x ∈ s.K.E ∧ ∃ t, s.K.R1 (iq x) t ∧ l.map iq ≤ t) ∨ ∃ i : Fin P.n, (iq x : O ⊕ₗ ℚ) = iq (w i) ∧ ((∃ t, (i, t) ∈ mP P ∧
      l.map iq ≤ t.map (ev id fun i => iq (w i))) ∨ (i ∈ μ ∧ (l.map iq ≤ [(iq d : O ⊕ₗ ℚ)] ∨ ∃ t, s.K.R1 (iq d) t ∧ l.map iq ≤ t)))) := Iff.rfl

lemma insO_r2 {w : Fin P.n → ℚ} {x y : ℚ} : (insO s d P μ w).R2 (iq x) (iq y) ↔ s.K.R2 (iq x) (iq y) ∨
    (∃ i : Fin P.n, (iq y : O ⊕ₗ ℚ) = iq (w i) ∧ ∃ x' : O ⊕ₗ ℚ, (x' = iq x ∨ s.K.R2 (iq x) x') ∧ ∃ z, (z, i) ∈ P.Px ∧ x' = iq z) ∨
    ∃ i j : Fin P.n, (iq x : O ⊕ₗ ℚ) = iq (w i) ∧ (iq y : O ⊕ₗ ℚ) = iq (w j) ∧ (i, j) ∈ P.P2 := by
  refine or_congr Iff.rfl (or_congr (exists_congr fun i => and_congr_right fun _ => exists_congr fun x' => and_congr_right fun _ => ?_) Iff.rfl)
  exact mem_mapx

theorem rep_ins (r : Rep D s) (cl : Clo s.K (P.map iq)) (ft : Fit s.K (iq d) (P.map iq) μ) (s' : Stg O) (ok' : Ok emp s')
    (eK : s'.K = insO s d P μ (Fs.pos D.Z d P.n)) (eZ : s'.Z = (D.insert d P μ).Z) (eh : s'.hist = (D.insert d P μ).hist) : Rep (D.insert d P μ) s' := by
  have K := r.ok.inv.laws
  have ps : Pos s.K (iq d) (fun i => (iq (Fs.pos D.Z d P.n i) : O ⊕ₗ ℚ)) := by
    have := r.ok.inv.pos d P.n; unfold wp at this; rwa [r.z, ← pos_eq] at this
  have mem' : ∀ {x : ℚ}, (iq x : O ⊕ₗ ℚ) ∈ s'.K.E ↔ x ∈ (D.insert d P μ).Z := fun {x} => by rw [ok'.inv.eq, eZ]
  have wZ : ∀ i, Fs.pos D.Z d P.n i ∈ (D.insert d P μ).Z := fun i => ins_Z.2 (.inr ⟨i, rfl⟩)
  have g1 := ins_g1 (D := D) (d := d) (P := P) (μ := μ)
  have g2 := ins_g2 (D := D) (d := d) (P := P) (μ := μ)
  generalize Fs.pos D.Z d P.n = w at *
  -- relation 1
  have R1 : ∀ x l, s'.K.R1 (iq x) (l.map iq) ↔ (D.insert d P μ).R1 x l := by
    intro x l
    have p1 : Pt s'.K.E (l.map iq) ↔ (∀ e ∈ l, e ∈ (D.insert d P μ).Z) ∧ l.Pairwise (· ≥ ·) := by
      unfold Pt
      rw [List.pairwise_map]
      refine and_congr ⟨fun h e he => mem'.1 (h _ (List.mem_map_of_mem he)), fun h y hy => ?_⟩ ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact mem'.2 (h e he)
      · exact List.Pairwise.iff_of_mem fun _ _ => not_lt.symm.trans ((not_congr iq_lt).trans not_lt)
    rw [eK, insO_r1, ← eK, p1]
    unfold Fs.R1
    rw [and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (mlt (l := [x])) ?_
    have old : ∀ {y : ℚ}, (∃ t, s.K.R1 (iq y) t ∧ l.map iq ≤ t) → ∃ p ∈ D.g1, p.1 = y ∧ l ≤ p.2 := by
      rintro y ⟨t, h1, h2⟩
      obtain ⟨t, rfl⟩ := r.lst (K.s1 h1).2.1.1
      obtain ⟨-, -, -, p, hp, h3, h4⟩ := (r.r1 _ _).1 h1
      exact ⟨p, hp, h3, (mle.1 h2).trans h4⟩
    constructor
    · rintro (⟨hx, h⟩ | ⟨i, hx, ⟨t, h1, h2⟩ | ⟨hi, h | h⟩⟩)
      · obtain ⟨p, hp, h1, h2⟩ := old h; exact ⟨p, (g1 p).2 (.inl hp), h1, h2⟩
      · obtain ⟨t, ht, rfl⟩ := mem_mP.1 h1
        have h2 : l.map iq ≤ (t.map em).map (ev id fun i => (iq (w i) : O ⊕ₗ ℚ)) := h2
        rw [em_ev] at h2
        exact ⟨_, (g1 _).2 (.inr (.inl ⟨i, t, ht, rfl⟩)), (iq_inj.1 hx).symm, mle.1 h2⟩
      · exact ⟨_, (g1 _).2 (.inr (.inr (.inl ⟨i, hi, rfl⟩))), (iq_inj.1 hx).symm, (mle (l' := [d])).1 h⟩
      · obtain ⟨p, hp, h1, h2⟩ := old h
        exact ⟨_, (g1 _).2 (.inr (.inr (.inr ⟨i, hi, p, hp, h1, rfl⟩))), (iq_inj.1 hx).symm, h2⟩
    · rintro ⟨p, hp, rfl, h⟩
      rcases (g1 p).1 hp with hp | ⟨i, t, ht, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, q, hq, hqd, rfl⟩
      · have := (r.r1 _ _).2 (r.gv p hp)
        exact .inl ⟨(K.s1 this).1, _, this, mle.2 h⟩
      · refine .inr ⟨i, rfl, .inl ⟨t.map em, mem_full.2 ht, ?_⟩⟩
        rw [em_ev]; exact mle.2 h
      · exact .inr ⟨i, rfl, .inr ⟨hi, .inl ((mle (l' := [d])).2 h)⟩⟩
      · refine .inr ⟨i, rfl, .inr ⟨hi, .inr ⟨q.2.map iq, ?_, mle.2 h⟩⟩⟩
        rw [← hqd]; exact (r.r1 _ _).2 (r.gv q hq)
  refine ⟨ok', eZ, eh, R1, fun x y => ?_, fun p hp => ?_⟩
  · rw [eK, insO_r2, g2, r.r2]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · constructor
      · rintro ⟨i, hy, _, h1, z, h2, rfl⟩
        refine ⟨z, i, h2, ?_, h1.imp iq_inj.1 (r.r2 _ _).1, iq_inj.1 hy⟩
        rcases h1 with h1 | h1
        · show x ∈ D.Z
          rw [← iq_inj.1 h1]; exact r.mem.1 (cl.par _ (.inl ⟨i, mem_mapx.2 ⟨z, h2, rfl⟩⟩))
        · exact (r.g2 ((r.r2 _ _).1 h1)).1
      · rintro ⟨z, i, h1, -, h2, h3⟩
        exact ⟨i, iq_inj.2 h3, iq z, h2.imp iq_inj.2 (r.r2 _ _).2, z, h1, rfl⟩
    · constructor
      · rintro ⟨i, j, hx, hy, h⟩; exact ⟨i, j, h, by rw [iq_inj.1 hx, iq_inj.1 hy]⟩
      · rintro ⟨i, j, h, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨i, j, rfl, rfl, h⟩
  · -- the generators are valid
    refine (R1 _ _).1 ?_
    have sub : s.K.E ⊆ s'.K.E := by rw [eK]; exact Set.subset_union_left
    have wE : ∀ i, (iq (w i) : O ⊕ₗ ℚ) ∈ s'.K.E := fun i => mem'.2 (wZ i)
    rw [eK] at sub wE ⊢
    unfold insO at sub wE ⊢
    rcases (g1 p).1 hp with hp | ⟨i, t, ht, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, q, hq, hqd, rfl⟩
    · have q := (r.r1 _ _).2 (r.gv p hp)
      have := K.s1 q
      exact ⟨this.2.1.mono sub, this.2.2, .inl ⟨this.1, _, q, le_rfl⟩⟩
    · have ht' := mem_full.2 ht
      have c := cl.c1 ht'
      have mo := RoadFree.ev_mono (X := {x | (P.map (iq (A := O))).Par x}) (φ := id) ps.mono (fun _ _ _ _ h => h) fun y hy => ps.gt y (cl.par y hy) (ft.lt y hy)
      have ov : ∀ z ∈ t.map em, z ∈ RoadFree.Ov (n := (P.map (iq (A := O))).n) {x | (P.map (iq (A := O))).Par x} := by
        rintro z hz y rfl; exact .inr ⟨i, _, ht', hz⟩
      rw [← em_ev]
      refine ⟨Pt.map ⟨ov, c.1⟩ mo fun z hz => ?_, map_lt_on (l := [ir i]) mo (by simp [RoadFree.Ov]) ov c.2, .inr ⟨i, rfl, .inl ⟨_, ht', le_rfl⟩⟩⟩
      induction z using Lex.rec with | _ z =>
      rcases z with y | j
      · exact .inl (cl.par y (hz y rfl))
      · exact .inr ⟨j, rfl⟩
    · exact ⟨pt_single.2 (sub ft.hd), single_lt_single.2 (ps.lt i), .inr ⟨i, rfl, .inr ⟨hi, .inl le_rfl⟩⟩⟩
    · have q' := (r.r1 _ _).2 (r.gv q hq)
      rw [hqd] at q'
      have := K.s1 q'
      exact ⟨this.2.1.mono sub, (single_lt_single.2 (ps.lt i)).trans this.2.2, .inr ⟨i, rfl, .inr ⟨hi, .inr ⟨_, q', le_rfl⟩⟩⟩⟩

theorem rep_step (r : Rep D s) (t : Fs.Task) : Rep (D.step t) (act emp s (tri t)) := by
  obtain ⟨d, P, μ⟩ := t
  have hm := move_iff (d := d) (P := P) (μ := μ) r
  have ok' := RoadFree.act_ok emp_mod.gd r.ok (tri (d, ⟨P, μ⟩))
  unfold Fs.step
  by_cases h : D.move d P μ
  · rw [if_pos h]
    have h' : Move emp s (tri (d, ⟨P, μ⟩)).1 (tri (d, ⟨P, μ⟩)).2.1 (tri (d, ⟨P, μ⟩)).2.2 := hm.2 h
    obtain ⟨cl, ft⟩ := RoadFree.move_ok emp_mod.gd r.ok h'
    have ew : RoadFree.pos s.Z d P.n = Fs.pos D.Z d P.n := by rw [r.z]; exact (pos_eq _ _ _).symm
    have eq : (act emp s (tri (d, ⟨P, μ⟩))).K = ins s.K (iq d) (P.map iq) μ (wp s.Z d P.n) ∧
        (act emp s (tri (d, ⟨P, μ⟩))).Z = s.Z ∪ Finset.univ.image (RoadFree.pos s.Z d P.n) ∧
        ∀ M, M ∈ (act emp s (tri (d, ⟨P, μ⟩))).hist ↔ M = s.Z ∪ Finset.univ.image (RoadFree.pos s.Z d P.n) ∨ M ∈ s.hist := by
      unfold act; rw [if_pos h']
      refine ⟨rfl, ?_, fun M => ?_⟩
      · show _ = _; congr!
      · refine Finset.mem_insert.trans (or_congr_left (Eq.congr_right ?_)); congr!
    have eZ : s.Z ∪ Finset.univ.image (RoadFree.pos s.Z d P.n) = (D.insert d P μ).Z := by rw [ew, r.z]; rfl
    refine rep_ins r cl ft _ ok' ?_ (eq.2.1.trans eZ) ?_
    · rw [eq.1]; unfold insO wp; rw [ew]; rfl
    · ext M
      rw [eq.2.2, eZ, r.hist]
      exact Finset.mem_insert.symm
  · rw [if_neg h]
    have h' : ¬ Move emp s (tri (d, ⟨P, μ⟩)).1 (tri (d, ⟨P, μ⟩)).2.1 (tri (d, ⟨P, μ⟩)).2.2 := fun q => h (hm.1 q)
    unfold act; rw [if_neg h']; exact r

/-! ### The start, and all stages -/

theorem rep_start (k : ℕ) (e) : Rep (chn k) (run emp (Ck k) e 0) := by
  classical
  have ok := run_ok emp_mod.gd (sta₀ (ck_clo emp k)) e 0
  have eZ : (run emp (Ck k) e 0).Z = (chn k).Z := by
    show Finset.univ.image (fun i : Fin k => ((i : ℕ) : ℚ)) = _
    unfold chn; congr!
  have mem : ∀ {x : ℚ}, (iq x : O ⊕ₗ ℚ) ∈ (run emp (Ck k) e 0).K.E ↔ x ∈ (chn k).Z := fun {x} => by rw [ok.inv.eq, eZ]
  have ze : ∀ i : Fin k, ((i : ℕ) : ℚ) ∈ (chn k).Z := fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have g1 : ∀ p, p ∈ (chn k).g1 ↔ ∃ i j : Fin k, i < j ∧ p = (((i : ℕ) : ℚ), [((j : ℕ) : ℚ)]) := fun p => by
    refine Finset.mem_image.trans ⟨fun ⟨⟨i, j⟩, h, e⟩ => ⟨i, j, (Finset.mem_filter.1 h).2, e.symm⟩, fun ⟨i, j, h, e⟩ => ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, e.symm⟩⟩
  have wq : ∀ i : Fin k, (w0 (n := (Ck k).n) i : O ⊕ₗ ℚ) = iq ((i : ℕ) : ℚ) := fun _ => rfl
  refine ⟨ok, eZ, ?_, fun x l => ?_, fun x y => ?_, fun p hp => ?_⟩
  · show ({(run emp (Ck k) e 0).Z} : Finset (Finset ℚ)) = {(chn k).Z}
    rw [eZ]
  · have fw : (run emp (Ck k) e 0).K.R1 (iq x) (l.map iq) ↔ Pt (run emp (Ck k) e 0).K.E (l.map iq) ∧ [(iq x : O ⊕ₗ ℚ)] < l.map iq ∧
        ((∃ x', iq x = io x' ∧ (x' ∈ emp.G ∨ ∃ l', l.map iq = l'.map io ∧ emp.R1 x' l')) ∨
          ∃ i t, (iq x : O ⊕ₗ ℚ) = w0 i ∧ (i, t) ∈ (Ck k).P1 ∧ l.map iq ≤ t.map (ev io w0)) := Iff.rfl
    rw [fw]
    unfold Fs.R1
    have p1 : Pt (run emp (Ck k) e 0).K.E (l.map iq) ↔ (∀ e ∈ l, e ∈ (chn k).Z) ∧ l.Pairwise (· ≥ ·) := by
      unfold Pt
      rw [List.pairwise_map]
      refine and_congr ⟨fun h e he => mem.1 (h _ (List.mem_map_of_mem he)), fun h y hy => ?_⟩ ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact mem.2 (h e he)
      · exact List.Pairwise.iff_of_mem fun _ _ => not_lt.symm.trans ((not_congr iq_lt).trans not_lt)
    rw [p1, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (mlt (l := [x])) ?_
    constructor
    · rintro (⟨x', h, -⟩ | ⟨i, t, h1, h2, h3⟩)
      · exact absurd h.symm io_ne_iq
      · obtain ⟨j, hj, rfl⟩ := RoadFree.mem_ck1.1 h2
        exact ⟨_, (g1 _).2 ⟨i, j, hj, rfl⟩, (iq_inj.1 h1).symm, (mle (l' := [((j : ℕ) : ℚ)])).1 h3⟩
    · rintro ⟨p, hp, rfl, h⟩
      obtain ⟨i, j, hj, rfl⟩ := (g1 _).1 hp
      exact .inr ⟨i, [ir j], rfl, RoadFree.mem_ck1.2 ⟨j, hj, rfl⟩, (mle (l' := [((j : ℕ) : ℚ)])).2 h⟩
  · have fw : (run emp (Ck k) e 0).K.R2 (iq x) (iq y) ↔ (∃ x' y', iq x = io x' ∧ iq y = io y' ∧ emp.R2 x' y') ∨ (∃ x' i, iq x = io x' ∧ iq y = w0 i ∧ Via emp (Ck k) x' i) ∨
        ∃ i j, (iq x : O ⊕ₗ ℚ) = w0 i ∧ (iq y : O ⊕ₗ ℚ) = w0 j ∧ (i, j) ∈ (Ck k).P2 := Iff.rfl
    rw [fw]
    constructor
    · rintro (⟨x', y', h, -⟩ | ⟨x', i, h, -⟩ | ⟨i, j, h1, h2, h3⟩)
      · exact absurd h.symm io_ne_iq
      · exact absurd h.symm io_ne_iq
      · refine Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, RoadFree.mem_ck2.1 h3⟩, ?_⟩
        rw [iq_inj.1 h1, iq_inj.1 h2]
    · intro h
      obtain ⟨⟨i, j⟩, h3, e⟩ := Finset.mem_image.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact .inr (.inr ⟨i, j, rfl, rfl, RoadFree.mem_ck2.2 (Finset.mem_filter.1 h3).2⟩)
  · obtain ⟨i, j, hj, rfl⟩ := (g1 _).1 hp
    have l : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast hj
    exact ⟨by simpa using ze j, List.pairwise_singleton _ _, single_lt_single.2 l, _, hp, rfl, le_rfl⟩

/-- The list of the tasks, as data for the generation. -/
noncomputable def el (n : ℕ) : Tri O := tri (tk n)

/-- **The list is fair.** -/
theorem el_fair : Fair emp el := by
  classical
  intro t ht m
  obtain ⟨d, P, μ⟩ := t
  let u : O ⊕ₗ ℚ → ℚ := fun y => Sum.elim (fun _ => 0) id (ofLex y)
  have h : (P.map u).map iq = P := by
    rw [RoadFree.map_map]
    refine RoadFree.map_id_of fun x hx => ?_
    rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · exact (ht y hx).elim
    · rfl
  obtain ⟨n, hn, e⟩ := tk_often (d, ⟨P.map u, μ⟩) m
  refine ⟨n, hn, ?_⟩
  show tri (tk n) = _
  rw [e]
  have : ∀ (P' : Tm (O ⊕ₗ ℚ)) (h : P' = P) (μ' : Finset (Fin P'.n)), HEq μ' μ → (⟨P', μ'⟩ : Σ P : Tm (O ⊕ₗ ℚ), Finset (Fin P.n)) = ⟨P, μ⟩ := by
    rintro _ rfl μ' h; rw [eq_of_heq h]
  exact Prod.ext rfl (this _ h _ HEq.rfl)

theorem rep_all (k : ℕ) : ∀ n, Rep (stg k n) (run emp (Ck k) el n)
  | 0 => rep_start k el
  | n + 1 => rep_step (rep_all k n) (tk n)

/-- **The program lists the points of the generated order.** -/
theorem zk_eq (k : ℕ) (q : ℚ) : q ∈ Zk k el ↔ ∃ n, q ∈ (stg k n).Z :=
  exists_congr fun n => (rep_all k n).mem

/-- `C_k^∞` from the program: the non-increasing lists over the listed numbers, in the lexicographic order. -/
def Cp (k : ℕ) : Set (List ℚ) := {l | (∀ q ∈ l, ∃ n, q ∈ (stg k n).Z) ∧ l.Pairwise (· ≥ ·)}

lemma cp_eq (k : ℕ) : Cp k = Cx k el := by
  ext l; exact and_congr_left fun _ => forall₂_congr fun q _ => (zk_eq k q).symm

theorem cp_wo (k : ℕ) : IsWellOrder (Cp k) (· < ·) := by rw [cp_eq]; exact cx_wo k el

/-- **Main theorem.** The type of the core of `R₂⁺` is the supremum of the types of the orders `C_k^∞` listed by the program. -/
theorem core_type_prog : canonicalCoreType 2 true = ⨆ k, haveI := cp_wo k; Ordinal.type ((· < ·) : Cp k → Cp k → Prop) := by
  rw [core_type el_fair]
  refine iSup_congr fun k => ?_
  congr! <;> rw [cp_eq]

/-- Each `C_k^∞` listed by the program is isomorphic to an initial segment of the core, and the core is the union of these segments. -/
theorem core_generated_prog {S : Rows} (hS : presents (· ≤ 2) true S) :
    (∀ k, ∀ l ∈ Cp k, ∀ l' ∈ Cp k, l < l' → val S k el l < val S k el l') ∧ (∀ k, ∀ l ∈ Cp k, val S k el l ∈ sourceCore 2 true S) ∧
    (∀ k, ∀ l ∈ Cp k, ∀ x ∈ sourceCore 2 true S, x < val S k el l → ∃ l' ∈ Cp k, val S k el l' = x) ∧
    ∀ x, x ∈ sourceCore 2 true S ↔ ∃ k, ∃ l ∈ Cp k, val S k el l = x := by
  simp only [cp_eq]; exact core_generated hS el_fair

#print axioms move_iff
#print axioms zk_eq
#print axioms cp_wo
#print axioms core_type_prog
#print axioms core_generated_prog

end LogicUnity.CrossRepo.RoadCoreGen
