import LogicUnity.CrossRepo.RoadCrossRootMainMeasSheDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef

/-!
# What the patterns of closed sets decide

* `ex_mono`, `ex_level`: an existential sentence is false in all iterates, or there is a number k so that it is true exactly along the orders with at least k elements.
  All linear orders and all θ are allowed; in particular the truth is the same along all infinite orders.
* `dat_ax`: a pattern has a copy along a well-order if and only if it is part of a pattern that satisfies the list `Ax` and has not too many closed places after 1.
  `satN`, `satN_primrec`, `sat_fin`, `sat_inf`: a program decides it, with the number of indices as an input.
* `Sp p`: the seeds in the least closed set around the points p. `on_sp`: p lies over them.
* `tup_iff`: **the existential type of finitely many points p is the same along I and along J if and only if no gap of `Sp p` is smaller in I than in J.** Here the
  patterns of closed sets are used: the least closed set around p, with new seeds, is described by one existential formula, and its copies are determined.
* `below_iff`: the points below the seed j are the iterate along the indices below j. `Le1`, `Le1T`: this part is elementary for existential formulas in the part below a
  later seed, or in the whole. `le1_iff`, `le1T_iff`: **if and only if j is not the first index and has no predecessor.**
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set FirstOrder
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainMeasMov (pr_all_lt pr_ex_lt pr_imp)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Existential sentences -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- True along I, then true along every order with at least as many elements. -/
theorem ex_mono {φ : fl.Sentence} (E : φ.IsExistential) (l : ENat.card I ≤ ENat.card J) (T : Nw r h I ⊨ φ) : Nw r' h' J ⊨ φ := by
  obtain ⟨B, H⟩ := fin_supp r h E default default T
  have T' := H B subset_rfl default default (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain ⟨f, hf, -⟩ := emb_fin (B : Set I) B.finite_toSet (univ : Set J) (by
    rw [encard_univ]; refine le_trans ?_ l; rw [← encard_univ]; exact encard_le_encard (subset_univ _))
  have := E.realize_embedding (shE r h r' h' (σ := fun b : B => f ⟨b.1, b.2⟩) fun a b l => hf l) T'
  have e : (shE r h r' h' (σ := fun b : B => f ⟨b.1, b.2⟩) (fun a b l => hf l) ∘ default : Empty → Nw r' h' J) = default := Subsingleton.elim _ _
  have e' : (shE r h r' h' (σ := fun b : B => f ⟨b.1, b.2⟩) (fun a b l => hf l) ∘ default : Fin 0 → Nw r' h' J) = default := Subsingleton.elim _ _
  rw [e, e'] at this
  exact this

end

/-- **An existential sentence sees only the number of indices, up to some finite k.** -/
theorem ex_level {φ : fl.Sentence} (E : φ.IsExistential) :
    (∀ (θ : Cardinal.{u}) (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I], ¬ Nw r h I ⊨ φ) ∨
    ∃ k : ℕ, ∀ (θ : Cardinal.{u}) (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I], Nw r h I ⊨ φ ↔ (k : ℕ∞) ≤ ENat.card I := by
  classical
  by_cases H : ∃ k : ℕ, ∃ (θ : Cardinal.{u}) (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) (_ : LinearOrder I), ENat.card I = k ∧ Nw r h I ⊨ φ
  · refine .inr ⟨Nat.find H, fun θ r h I _ => ⟨fun T => ?_, fun l => ?_⟩⟩
    · obtain ⟨B, G⟩ := fin_supp r h E default default T
      have T' := G B subset_rfl default default (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have c : ENat.card B = B.card := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
      have := Nat.find_min' H ⟨θ, r, h, B, inferInstance, c, T'⟩
      refine le_trans (Nat.cast_le.mpr this) ?_
      rw [← c, ← encard_univ I]
      exact encard_le_encard (subset_univ (B : Set I))
    · obtain ⟨θ', r', h', J, _, c, T⟩ := Nat.find_spec H
      exact ex_mono r' h' r h E (c ▸ l) T
  · refine .inl fun θ r h I _ T => H ?_
    obtain ⟨B, G⟩ := fin_supp r h E default default T
    exact ⟨B.card, θ, r, h, B, inferInstance, by rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe],
      G B subset_rfl default default (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-! ### Patterns decide -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] [WellFoundedLT J]

/-- D is part of E along s: the signs of D are those of E. -/
def PartOf (D E : Dat) (s : Fin D.1 → Fin E.1) : Prop :=
  ∀ f ∈ D.2, ∀ hc : In D.1 f.1, Tr E (min f.1.1 7, s ⟨_, hc.1⟩, s ⟨_, hc.2.1⟩, s ⟨_, hc.2.2⟩) ↔ f.2 = true

theorem part_copy {D E : Dat} {y : Fin E.1 → (plus r h).Iter J} (hy : E = typ r h y) (s : Fin D.1 → Fin E.1) : PartOf D E s ↔ CopY r h D (y ∘ s) := by
  refine forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hc => iff_congr ?_ Iff.rfl
  refine (iff_of_eq (congrArg (fun E' => Tr E' (min f.1.1 7, s ⟨_, hc.1⟩, s ⟨_, hc.2.1⟩, s ⟨_, hc.2.2⟩)) hy)).trans ?_
  refine (tr_typ r h y (by change min f.1.1 7 < 8; omega)).trans ?_
  refine Iff.trans ?_ (yh_comp r h y s f.1 hc).symm
  constructor
  · rintro ⟨hc', t⟩; exact (yh_low7 r h y _ _).mp t
  · intro t; exact ⟨⟨(s _).2, (s _).2, (s _).2⟩, (yh_low7 r h y (f.1.1, s ⟨_, hc.1⟩, s ⟨_, hc.2.1⟩, s ⟨_, hc.2.2⟩) ⟨(s _).2, (s _).2, (s _).2⟩).mpr t⟩

/-- **Truth of a pattern through the list**: D has a copy if and only if it is part of a pattern that satisfies the list and fits. -/
theorem dat_ax (D : Dat) : (∃ x, CopY r h (I := J) D x) ↔ ∃ E, Ax E ∧ (Infinite J ∨ sdN E ≤ Nat.card J) ∧ ∃ s, PartOf D E s := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, y, s, hy, C, e, -⟩ := in_hull r h x
    have P := cp_typ r h hy (cl_cls r h true C)
    obtain ⟨A, c⟩ := (occ_list r h ((wp_iff _).mp P).1).mp ⟨y, typ_copy r h y⟩
    subst e
    exact ⟨typ r h y, A, c, s, (part_copy r h (E := typ r h y) (y := y) rfl s).mpr hx⟩
  · rintro ⟨E, A, c, s, H⟩
    have P := (ax_iff E).mp A
    obtain ⟨y, hy⟩ := (occ_list r h ((wp_iff _).mp P).1).mpr ⟨A, c⟩
    exact ⟨y ∘ s, (part_copy r h (canon_eq r h P.1 hy) s).mp H⟩

/-- The program: D has a copy along an order with m elements. -/
def satN (D : Dat) (m : ℕ) : Prop := ∃ v ∈ minY D, Before D.1 m v

theorem satN_primrec : PrimrecPred fun q : Dat × ℕ => satN q.1 q.2 := by
  have a : PrimrecRel fun (v : List (Tm ℕ)) (q : Dat × ℕ) => Before q.1.1 q.2 v := by
    refine pr_all_lt (P := fun (x : List (Tm ℕ) × Dat × ℕ) a => cmp (nmA x.1 a) [(some x.2.2, [])] = true) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) ?_
    refine Primrec.eq.comp (cmp_pr.comp (nmA_primrec (Primrec.fst.comp Primrec.fst) Primrec.snd) ?_) (Primrec.const true)
    exact Primrec.list_cons.comp ((Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.const [])) (Primrec.const [])
  exact (a.exists_mem_list.comp (minY_primrec.comp Primrec.fst) Primrec.id)

theorem sat_fin [Finite J] (D : Dat) : (∃ x, CopY r h (I := J) D x) ↔ satN D (Nat.card J) := by
  obtain ⟨k, σ, hσ, hk⟩ := exists_begin J
  have ek : Nat.card J = k := by
    have := Nat.card_congr (Equiv.ofBijective (fun j : J => (⟨σ j, (hk _).mpr ⟨j, rfl⟩⟩ : Fin k)) ⟨fun a b e => hσ.injective (Fin.mk.inj e), fun m => by
      obtain ⟨j, e⟩ := (hk m).mp m.2; exact ⟨j, Fin.ext e⟩⟩)
    rw [this, Nat.card_fin]
  rw [ek]
  have bf (v) : Before D.1 k v ↔ ∃ y, shf r h r h σ ∘ y = pts r h D.1 v :=
    (show Before D.1 k v ↔ ∀ a, pts r h D.1 v a < pt r h [(some k, [])] from
      ⟨fun H a => (cmp_iff r h _ _).mp (H a a.2), fun H a ha => (cmp_iff r h _ _).mpr (H ⟨a, ha⟩)⟩).trans (shf_ranges r h r h hσ hk (pts r h D.1 v))
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, l, M⟩ := below_min r h D hx
    obtain ⟨v, hv, e⟩ := (minY_iff r h D _).mp ((min_fin r h r h hσ hk D c).mp M)
    exact ⟨v, hv, (bf v).mpr ⟨c, e⟩⟩
  · rintro ⟨v, hv, b⟩
    obtain ⟨y, e⟩ := (bf v).mp b
    exact ⟨y, ((min_fin r h r h hσ hk D y).mpr (e ▸ (minY_iff r h D _).mpr ⟨v, hv, rfl⟩)).prop⟩

theorem sat_inf [Infinite J] (D : Dat) : (∃ x, CopY r h (I := J) D x) ↔ minY D ≠ [] := by
  refine ⟨fun ⟨x, hx⟩ => min_of_copy r h hx, fun ne => ?_⟩
  obtain ⟨x, hx⟩ := (MainMeasClos.occ_iff r h D).mp ne
  obtain ⟨en, hen⟩ := exists_first (J := J)
  exact ⟨_, (shf_copy r h r h (First.strict hen) D x).mpr hx⟩

end

/-! ### A pattern with parameters as a formula -/

section
variable {α : Type w} {m : ℕ}

/-- The fact c as a formula without quantifiers. -/
theorem at_ex (c : Cd) (hc : In m c) : ∃ ψ : fl.BoundedFormula α m, ψ.IsQF ∧ ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]
    (e : α → Nw r h I) (x : Fin m → Nw r h I), ψ.Realize e x ↔ yh r h x c hc := by
  let a : Fin m := ⟨_, hc.1⟩
  let b : Fin m := ⟨_, hc.2.1⟩
  let d : Fin m := ⟨_, hc.2.2⟩
  have go {n : ℕ} (R : Rl n) (g : Fin n → Fin m) (c' : Cd) (h' : ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]
      (x : Fin m → (plus r h).Iter I), rel r h R (x ∘ g) ↔ fa r h x c') (e' : c' = low7 c) : ∃ ψ : fl.BoundedFormula α m, ψ.IsQF ∧
      ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I] (e : α → Nw r h I) (x : Fin m → Nw r h I), ψ.Realize e x ↔ yh r h x c hc := by
    refine ⟨Language.Relations.boundedFormula (L := fl) R fun i => .var (.inr (g i)), (Language.BoundedFormula.IsAtomic.rel _ _).isQF, fun r h I _ e x => ?_⟩
    rw [Language.BoundedFormula.realize_rel]
    refine (h' r h I x).trans ?_
    subst e'
    exact ⟨fun ⟨_, t⟩ => (yh_low7 r h x c hc).mp t, fun t => ⟨hc, (yh_low7 r h x c hc).mpr t⟩⟩
  obtain ⟨k, a0, b0, d0⟩ := c
  rcases Nat.lt_or_ge k 7 with l | l
  · have e7 : low7 (k, a0, b0, d0) = (k, a0, b0, d0) := by simp only [low7, min_eq_left l.le]
    interval_cases k
    · exact go .lt ![a, b] (0, a, b, d) (fun r h I _ x => (fa_lt r h x a b d).symm) e7.symm
    · exact go .sum ![a, b, d] (1, a, b, d) (fun r h I _ x => (fa_sum r h x a b d).symm) e7.symm
    · exact go .closed ![a] (2, a, b, d) (fun r h I _ x => (fa_closed r h x a b d).symm) e7.symm
    · exact go .one ![a] (3, a, b, d) (fun r h I _ x => (fa_one r h x a b d).symm) e7.symm
    · exact go .ind ![a] (4, a, b, d) (fun r h I _ x => (fa_ind r h x a b d).symm) e7.symm
    · exact go .tim ![a, b, d] (5, a, b, d) (fun r h I _ x => (fa_tim r h x a b d).symm) e7.symm
    · exact go .mark ![a] (6, a, b, d) (fun r h I _ x => (fa_mark r h x a b d).symm) e7.symm
  · exact go .next ![a, b] (7, a, b, d) (fun r h I _ x => (fa_next r h x a b d).symm) (by simp only [low7, min_eq_right l]; rfl)

/-- A list of signed facts as a formula without quantifiers. -/
theorem list_ex : ∀ l : List (Cd × Bool), ∃ ψ : fl.BoundedFormula α m, ψ.IsQF ∧ ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]
    (e : α → Nw r h I) (x : Fin m → Nw r h I), ψ.Realize e x ↔ ∀ f ∈ l, ∀ hc : In m f.1, yh r h x f.1 hc ↔ f.2 = true
  | [] => ⟨⊤, Language.BoundedFormula.IsQF.top, fun r h I _ e x => by simp⟩
  | f :: l => by
    obtain ⟨ψ, q, H⟩ := list_ex l
    by_cases hc : In m f.1
    · obtain ⟨χ, q', H'⟩ := at_ex.{u, v, w} (α := α) f.1 hc
      cases e2 : f.2 with
      | true =>
        refine ⟨χ ⊓ ψ, q'.inf q, fun r h I _ e x => ?_⟩
        rw [Language.BoundedFormula.realize_inf, H, H', List.forall_mem_cons]
        exact and_congr ⟨fun t _ => iff_of_true t e2, fun t => (t hc).mpr e2⟩ Iff.rfl
      | false =>
        refine ⟨χ.not ⊓ ψ, q'.not.inf q, fun r h I _ e x => ?_⟩
        rw [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not, H, H', List.forall_mem_cons]
        exact and_congr ⟨fun t _ => iff_of_false t (by simp [e2]), fun t s => by simpa [e2] using (t hc).mp s⟩ Iff.rfl
    · refine ⟨ψ, q, fun r h I _ e x => ?_⟩
      rw [H, List.forall_mem_cons]
      exact (and_iff_right fun hc' => absurd hc' hc).symm

/-- Equations between variables and parameters. -/
theorem eqs_ex : ∀ l : List (Fin m × α), ∃ ψ : fl.BoundedFormula α m, ψ.IsQF ∧ ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]
    (e : α → Nw r h I) (x : Fin m → Nw r h I), ψ.Realize e x ↔ ∀ f ∈ l, x f.1 = e f.2
  | [] => ⟨⊤, Language.BoundedFormula.IsQF.top, fun r h I _ e x => by simp⟩
  | f :: l => by
    obtain ⟨ψ, q, H⟩ := eqs_ex l
    refine ⟨Language.Term.bdEqual (.var (.inr f.1)) (.var (.inl f.2)) ⊓ ψ, (Language.BoundedFormula.IsAtomic.equal _ _).isQF.inf q, fun r h I _ e x => ?_⟩
    rw [Language.BoundedFormula.realize_inf, H, List.forall_mem_cons, Language.BoundedFormula.realize_bdEqual]
    rfl

theorem exs_ex : ∀ {n : ℕ} (φ : fl.BoundedFormula α n), φ.IsExistential → Language.BoundedFormula.IsExistential φ.exs
  | 0, _, E => E
  | _+1, φ, E => exs_ex φ.ex (.ex E)

/-- **"The points e are at the places s of a copy of D" is an existential formula.** -/
theorem copy_formula {k : ℕ} (D : Dat) (s : Fin k → Fin D.1) : ∃ φ : fl.Formula (Fin k), φ.IsExistential ∧
    ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I] (e : Fin k → Nw r h I),
      φ.Realize e ↔ ∃ x : Fin D.1 → (plus r h).Iter I, CopY r h D x ∧ ∀ a, x (s a) = e a := by
  obtain ⟨ψ, q, H⟩ := list_ex.{u, v, 0} (α := Fin k) (m := D.1) D.2
  obtain ⟨χ, q', H'⟩ := eqs_ex.{u, v, 0} (α := Fin k) (m := D.1) ((List.finRange k).map fun a => (s a, a))
  refine ⟨(ψ ⊓ χ).exs, exs_ex _ (.of_isQF (q.inf q')), fun r h I _ e => ?_⟩
  rw [Language.BoundedFormula.realize_exs]
  refine exists_congr fun x => ?_
  rw [Language.BoundedFormula.realize_inf, H, H']
  refine and_congr Iff.rfl ?_
  simp

end

/-! ### The seeds under finitely many points -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- **The seeds in the least closed set around p.** -/
def Sp {k : ℕ} (p : Fin k → (plus r h).Iter I) : Set I := {i | ∀ S, Cl r h S → range p ⊆ S → pt r h [(some i, [])] ∈ S}

variable [WellFoundedLT I] [WellFoundedLT J]

omit [WellFoundedLT J] in
theorem sp_fin {k : ℕ} (p : Fin k → (plus r h).Iter I) : (Sp r h p).Finite := by
  obtain ⟨v, -, f, C, sub, -⟩ := exists_hull r h (range p) (finite_range p)
  refine Finite.of_finite_image (f := fun i => pt r h [(some i, [])]) (f.subset ?_) fun i _ j _ e => ?_
  · rintro _ ⟨i, hi, rfl⟩; exact hi _ C sub
  · have e : pt r h [(some i, [])] = pt r h [(some j, [])] := e
    rw [pt_seed, pt_seed] at e; exact (plus r h).seed_strict.injective e

omit [WellFoundedLT J] in
theorem on_sp {k : ℕ} (p : Fin k → (plus r h).Iter I) {A : Finset I} (hA : (A : Set I) = Sp r h p) (a : Fin k) : On r h A (p a) := by
  obtain ⟨L, n, e⟩ := normal_name r h (p a)
  refine (on_iff r h A _).mpr ⟨L, e, fun t ht i hi => ?_⟩
  have : i ∈ Sp r h p := fun S C sub => by
    refine ((cl_iff r h S).mp C).2.2 L n (e.symm ▸ sub ⟨a, rfl⟩) _ (mem_hl.mpr (.inr (.inr ⟨t, by rw [n]; exact ht, .inl ⟨[], t.2, rfl, by rw [hi]⟩⟩)))
  exact Finset.mem_coe.mp (hA ▸ this)

theorem nlt_ren {σ : I → J} (hσ : StrictMono σ) (a b : Nm I) : nlt (ren σ a) (ren σ b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [nlt, ren, hσ.lt_iff_lt, hσ.injective.eq_iff]

theorem nrm_ren {σ : I → J} (hσ : StrictMono σ) {L : Tm I} (n : nrm L = L) : nrm (L.map (ren σ)) = L.map (ren σ) := by
  obtain ⟨h1, h2⟩ := (nrm_iff L).mp n
  refine (nrm_iff _).mpr ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨⟨o, l⟩, ht', rfl⟩ := List.mem_map.mp ht
    have : norm l = l := congrArg Prod.snd (h1 _ ht')
    exact Prod.ext rfl this
  · refine List.pairwise_map.mpr (h2.imp fun {a b} t => ?_)
    rw [nlt_ren hσ]; exact t

/-- Shifts keep last cuts. -/
theorem last_shf {σ : I → J} (hσ : StrictMono σ) {p a b : (plus r h).Iter I} (H : Last r h p a b) :
    Last r' h' (shf r h r' h' σ p) (shf r h r' h' σ a) (shf r h r' h' σ b) := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  · exact absurd e (last_ne r h H)
  · obtain ⟨rfl, rfl⟩ := last_unique r h n H
    rw [shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, List.map_append]
    refine last_pt r' h' ?_
    have := nrm_ren hσ n
    rwa [List.map_append] at this

/-- Shifts keep last factorings. -/
theorem fac_shf {σ : I → J} (hσ : StrictMono σ) {p x m : (plus r h).Iter I} (H : Fac r h p x m) :
    Fac r' h' (shf r h r' h' σ p) (shf r h r' h' σ x) (shf r h r' h' σ m) := by
  rcases split_ind r h H.1 with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
  · exact (fac_base r h H.2.1).elim
  · obtain ⟨rfl, rfl⟩ := fac_unique r h n H
    have e : shf r h r' h' σ (pow r h j) = pow r' h' j := shf_pt r h r' h' hσ _
    rw [shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, e]
    have : norm (l ++ [j]) = l ++ [j] := congrArg Prod.snd n
    exact fac_pt r' h' (Prod.ext rfl this)

/-- **A copy of a closed set is fixed on the least closed set around the fixed points.** -/
theorem fix_cl {σ : I → J} (hσ : StrictMono σ) {m : ℕ} {y : Fin m → (plus r' h').Iter J} {x : Fin m → (plus r h).Iter I} (my : StrictMono y) (mx : StrictMono x) (Cy : Cl r' h' (range y))
    (Cx : Cl r h (range x)) (H : ∀ c, fa r h x c ↔ fa r' h' y c) : Cl r h {q | ∃ i, y i = shf r h r' h' σ q ∧ x i = q} := by
  have G : fsT r h x = fsT r' h' y := by
    unfold fsT
    congr 1
    · exact funext fun a => funext fun b => funext fun c => propext ((fa_sum r h x a b c).symm.trans ((H _).trans (fa_sum r' h' y a b c)))
    · exact funext fun a => propext ((fa_closed r h x a a a).symm.trans ((H _).trans (fa_closed r' h' y a a a)))
    · exact funext fun a => propext ((fa_one r h x a a a).symm.trans ((H _).trans (fa_one r' h' y a a a)))
    · exact funext fun a => propext ((fa_ind r h x a a a).symm.trans ((H _).trans (fa_ind r' h' y a a a)))
    · exact funext fun a => funext fun b => funext fun c => propext ((fa_tim r h x a b c).symm.trans ((H _).trans (fa_tim r' h' y a b c)))
    · exact funext fun a => propext ((fa_mark r h x a a a).symm.trans ((H _).trans (fa_mark r' h' y a a a)))
    · exact funext fun a => funext fun b => propext ((fa_next r h x a b a).symm.trans ((H _).trans (fa_next r' h' y a b a)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Cy.zero
    exact ⟨i, by rw [shf_zero r h r' h' hσ, hi], (fa_zero r h x i).mp ((H _).mpr ((fa_zero r' h' y i).mpr hi))⟩
  · obtain ⟨i, hi⟩ := Cy.one
    exact ⟨i, by rw [shf_one r h r' h' hσ, hi], (fa_one r h x i i i).mp ((H _).mpr ((fa_one r' h' y i i i).mpr hi))⟩
  · rintro _ ⟨i, e, rfl⟩ a b L
    obtain ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩ := Cx.sum _ ⟨i, rfl⟩ _ _ L
    have N := (n_iff r h mx Cx).mpr L
    rw [G] at N
    have L1 := (n_iff r' h' my Cy).mp N
    have L2 := last_shf r h r' h' hσ L
    rw [← e] at L2
    obtain ⟨e1, e2⟩ := last_uniq r' h' L1 L2
    exact ⟨⟨j, e1, rfl⟩, ⟨k, e2, rfl⟩⟩
  · rintro _ ⟨i, e, rfl⟩ a b L
    obtain ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩ := Cx.mul _ ⟨i, rfl⟩ _ _ L
    have N := (p_iff r h mx Cx).mpr L
    rw [G] at N
    have L1 := (p_iff r' h' my Cy).mp N
    have L2 := fac_shf r h r' h' hσ L
    rw [← e] at L2
    obtain ⟨e1, e2⟩ := fac_uniq r' h' L1 L2
    exact ⟨⟨j, e1, rfl⟩, ⟨k, e2, rfl⟩⟩

/-- If the existential formulas true of the shifted points are true of the points, no gap is smaller. -/
theorem tup_nec {σ : I → J} (hσ : StrictMono σ) {k : ℕ} (p : Fin k → Nw r h I) {A : Finset I} (hA : (A : Set I) = Sp r h p)
    (H : ∀ φ : fl.Formula (Fin k), φ.IsExistential → φ.Realize (shf r h r' h' σ ∘ p) → φ.Realize p) (z : J) : (GpY σ A z).encard ≤ (Gp σ A z).encard := by
  classical
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  obtain ⟨Z, sub, cZ⟩ := exists_subset_encard_eq hn
  have fZ : Z.Finite := finite_of_encard_eq_coe cZ
  have cF : fZ.toFinset.card = n := by rw [fZ.encard_eq_coe_toFinset_card] at cZ; exact_mod_cast cZ
  let g : Fin n → J := fZ.toFinset.orderEmbOfFin cF
  have mg : StrictMono g := (fZ.toFinset.orderEmbOfFin cF).strictMono
  have hg (j) : g j ∈ GpY σ A z := sub (fZ.mem_toFinset.mp (fZ.toFinset.orderEmbOfFin_mem cF j))
  -- a closed set around the points and the new seeds
  obtain ⟨m, y, s, hy, Cy, e, -⟩ := in_hull r' h' (Fin.append (shf r h r' h' σ ∘ p) fun j => pt r' h' [(some (g j), [])])
  have e1 (a : Fin k) : y (s (Fin.castAdd n a)) = shf r h r' h' σ (p a) := by
    have := congrFun e (Fin.castAdd n a); rw [Fin.append_left] at this; exact this.symm
  have e2 (j : Fin n) : y (s (Fin.natAdd k j)) = pt r' h' [(some (g j), [])] := by
    have := congrFun e (Fin.natAdd k j); rw [Fin.append_right] at this; exact this.symm
  obtain ⟨φ, E, hφ⟩ := copy_formula.{u, v} (typ r' h' y) fun a => s (Fin.castAdd n a)
  obtain ⟨x, hx, ex⟩ := (hφ r h I p).mp (H φ E ((hφ r' h' J _).mpr ⟨y, typ_copy r' h' y, e1⟩))
  -- the copy has the same facts and is closed
  have same (c) : fa r h x c ↔ fa r' h' y c := exists_congr fun hc => (typ_same r' h' r h y x hx c hc).symm
  obtain ⟨-, mx, Cx⟩ := cp_of_copy r h (cp_typ r' h' hy (cl_cls r' h' true Cy)) hx
  have U := fix_cl r h r' h' hσ hy mx Cy (Cx.1 rfl) same
  have ix (j : Fin n) : ∃ i : I, x (s (Fin.natAdd k j)) = pt r h [(some i, [])] := by
    let q : Fin m := s (Fin.natAdd k j)
    have c : Closed r h (x q) := (fa_closed r h x q q q).mp ((same _).mpr ((fa_closed r' h' y q q q).mpr (by rw [e2 j]; exact closed_base r' h' _)))
    have i : Ind r h (x q) := (fa_ind r h x q q q).mp ((same _).mpr ((fa_ind r' h' y q q q).mpr (by rw [e2 j]; exact ind_pt r' h' _)))
    rcases seed_of r h c i with e | H
    · have := (fa_one r' h' y q q q).mp ((same _).mp ((fa_one r h x q q q).mpr e))
      rw [e2] at this
      exact absurd this (one_seed r' h' (g j)).ne'
    · exact H
  choose f hf using ix
  have lt (i j : Fin m) : x i < x j ↔ y i < y j := (fa_lt r h x i j i).symm.trans ((same _).trans (fa_lt r' h' y i j i))
  have mf : StrictMono f := fun i j l => by
    rw [← seed_lt r h, ← hf, ← hf, lt, e2, e2, seed_lt r' h']; exact mg l
  have inG (j) : f j ∈ Gp σ A z := fun a ha => by
    have ha' : a ∈ Sp r h p := hA ▸ Finset.mem_coe.mpr ha
    obtain ⟨i, h1, h2⟩ := ha' _ U (by rintro _ ⟨b, rfl⟩; exact ⟨_, e1 b, ex b⟩)
    rw [shf_seed r h r' h' hσ] at h1
    refine ⟨fun l => ?_, fun l => ?_⟩
    · rw [← seed_lt r h, ← hf, ← h2, lt, h1, e2, seed_lt r' h']; exact (hg j a ha).1 l
    · rw [← seed_lt r h, ← hf, ← h2, lt, h1, e2, seed_lt r' h']; exact (hg j a ha).2 l
  calc (n : ℕ∞) = ENat.card (Fin n) := by simp
    _ ≤ (range f).encard := mf.injective.encard_range
    _ ≤ _ := encard_le_encard (by rintro _ ⟨j, rfl⟩; exact inG j)

/-- **The existential type of finitely many points.** I and J are well-orders, σ : I → J is increasing, p are finitely many points along I, and A is the set of the seeds
in the least closed set around p. The points and their shifts satisfy the same existential formulas if and only if no gap of A has fewer indices in I than in J, where an
infinite gap counts as large enough. -/
theorem tup_iff {σ : I → J} (hσ : StrictMono σ) {k : ℕ} (p : Fin k → Nw r h I) {A : Finset I} (hA : (A : Set I) = Sp r h p) :
    (∀ φ : fl.Formula (Fin k), φ.IsExistential → (φ.Realize (shf r h r' h' σ ∘ p) ↔ φ.Realize p)) ↔
      ∀ z, (∀ a ∈ A, σ a ≠ z) → (GpY σ A z).encard ≤ (Gp σ A z).encard :=
  ⟨fun H z _ => tup_nec r h r' h' hσ p hA (fun φ E => (H φ E).mp) z, fun H _ E => gap_suff r h r' h' hσ A H E p (on_sp r h p hA)⟩

end

/-! ### The seeds -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

theorem before_seed (L : Tm J) (m : J) : pt r h L < pt r h [(some m, [])] ↔ ∀ t ∈ L, ∀ i, t.1 = some i → i < m := by
  classical
  let F := supp (L ++ [((some m, []) : Nm J)])
  obtain ⟨s, g⟩ := fine_nonempty r h F
  have o1 : ∀ t ∈ L, Over F t := fun t ht => over_supp _ (List.mem_append_left _ ht)
  have o2 : ∀ t ∈ [((some m, []) : Nm J)], Over F t := fun t ht => over_supp _ (List.mem_append_right _ ht)
  have mF : m ∈ F := o2 _ List.mem_cons_self m rfl
  have gm := (g.1 m mF).1
  have em : ev s [((some m, []) : Nm J)] = ω ^ (s m : Ordinal.{u}) := by
    rw [gm]; simp [ev, term, MainMeasCalc.val]
  rw [lt_at r h g o1 o2, em]
  constructor
  · intro l t ht i hi
    by_contra c
    have iF := o1 t ht i hi
    have a : (s m : Ordinal.{u}) ≤ s i := by
      rcases (not_lt.mp c).eq_or_lt with e | e
      · rw [e]
      · exact (Subtype.coe_lt_coe.mpr (g.2 m mF i iF e)).le
    have b := term_le_ev s ht
    obtain ⟨o, k⟩ := t
    obtain rfl : o = some i := hi
    have d : (s i : Ordinal.{u}) ≤ term s ((some i, k) : Nm J) := Ordinal.le_mul_left _ (pw_pos _)
    exact absurd l (not_lt.mpr (gm.le.trans (a.trans (d.trans b))))
  · intro H
    rw [ev_sm h g o1]
    refine sm_lt (ex_right h g) fun t ht => ?_
    have := (ex_right h g t (some m, []) (o1 t ht) (o2 _ List.mem_cons_self)).mp (by
      obtain ⟨_ | i, k⟩ := t
      · rfl
      · have := H _ ht i rfl
        simp [nlt, this])
    simpa [ex, MainMeasCalc.val] using this

/-- The inclusion of the indices below j. -/
def inJ (j : J) : Iio j → J := Subtype.val
/-- The inclusion of the indices below i in those below j. -/
def inI {i j : J} (l : i ≤ j) : Iio i → Iio j := fun a => ⟨a.1, lt_of_lt_of_le a.2 l⟩

theorem inJ_strict (j : J) : StrictMono (inJ j) := fun _ _ l => l
theorem inI_strict {i j : J} (l : i ≤ j) : StrictMono (inI l) := fun _ _ l => l

/-- **The points below the seed j are the points of the iterate along the indices below j.** -/
theorem below_iff (j : J) (p : (plus r h).Iter J) : p < pt r h [(some j, [])] ↔ ∃ q, shf r h r h (inJ j) q = p := by
  constructor
  · intro l
    obtain ⟨L, rfl⟩ := all_named r h p
    obtain ⟨L', e⟩ := pull_ren (σ := inJ j) L fun t ht i e => ⟨⟨i, (before_seed r h L j).mp l t ht i e⟩, rfl⟩
    exact ⟨pt r h L', by rw [shf_pt r h r h (inJ_strict j), e]⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨L, rfl⟩ := all_named r h q
    rw [shf_pt r h r h (inJ_strict j), before_seed]
    intro t ht i e
    obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp ht
    cases o with
    | none => exact absurd e (by simp [ren])
    | some a => exact Option.some.inj e ▸ a.2

/-- **The part below the seed j is elementary in the whole iterate, for existential formulas**: the analogue of j ≤₁ ∞. -/
def Le1T (j : J) : Prop := ExEl r h r h (inJ j)

/-- **The part below the seed i is elementary in the part below the seed j, for existential formulas**: the analogue of i ≤₁ j. -/
def Le1 {i j : J} (l : i ≤ j) : Prop := ExEl r h r h (inI l)

/-- j is not the first index and has no predecessor. -/
def Lim (j : J) : Prop := (∃ a, a < j) ∧ ∀ a < j, ∃ b, a < b ∧ b < j

/-- **j ≤₁ ∞ if and only if j is a limit place.** -/
theorem le1T_iff (j : J) : Le1T r h j ↔ Lim j := by
  refine (she_iff r h r h (inJ_strict j)).1.trans ⟨fun C => ?_, fun ⟨⟨a, ha⟩, L⟩ y hy => ?_⟩
  · rcases C j fun x e => absurd x.2 (not_lt.mpr (le_of_eq e.symm)) with ⟨⟨a, _⟩, U⟩ | ⟨⟨a, l⟩, -⟩
    · refine ⟨⟨a.1, a.2⟩, fun b hb => ?_⟩
      obtain ⟨c, l, -⟩ := U ⟨b, hb⟩ hb
      exact ⟨c.1, l, c.2⟩
    · exact absurd (l.trans a.2) (lt_irrefl _)
  · have jy : j ≤ y := not_lt.mp fun l => hy ⟨y, l⟩ rfl
    refine .inl ⟨⟨⟨a, ha⟩, ha.trans_le jy⟩, fun b _ => ?_⟩
    obtain ⟨c, l, hc⟩ := L b.1 b.2
    exact ⟨⟨c, hc⟩, l, hc.trans_le jy⟩

/-- **For i < j: i ≤₁ j if and only if i is a limit place.** So the answer does not depend on j. -/
theorem le1_iff {i j : J} (l : i < j) : Le1 r h l.le ↔ Lim i := by
  refine (she_iff r h r h (inI_strict l.le)).1.trans ⟨fun C => ?_, fun ⟨⟨a, ha⟩, L⟩ y hy => ?_⟩
  · rcases C ⟨i, l⟩ fun x e => absurd x.2 (not_lt.mpr (le_of_eq (congrArg Subtype.val e : x.1 = i).symm)) with ⟨⟨a, _⟩, U⟩ | ⟨⟨a, l⟩, -⟩
    · refine ⟨⟨a.1, a.2⟩, fun b hb => ?_⟩
      obtain ⟨c, l, -⟩ := U ⟨b, hb⟩ hb
      exact ⟨c.1, l, c.2⟩
    · exact absurd ((show i < a.1 from l).trans a.2) (lt_irrefl _)
  · have iy : i ≤ y.1 := not_lt.mp fun l => hy ⟨y.1, l⟩ rfl
    refine .inl ⟨⟨⟨a, ha⟩, show a < y.1 from ha.trans_le iy⟩, fun b _ => ?_⟩
    obtain ⟨c, l, hc⟩ := L b.1 b.2
    exact ⟨⟨c, hc⟩, l, show c < y.1 from hc.trans_le iy⟩

/-- In a well-order with order type function: the limit places are the places with a limit number of predecessors. -/
theorem lim_ordinal {α : Ordinal.{v}} (j : Iio α) : Lim j ↔ Order.IsSuccLimit j.1 := by
  constructor
  · rintro ⟨⟨a, ha⟩, L⟩
    refine ⟨fun m => absurd (m (bot_le : (⊥ : Ordinal) ≤ j.1)) (not_le.mpr (lt_of_le_of_lt bot_le (show a.1 < j.1 from ha))), fun a ha => ?_⟩
    obtain ⟨b, h1, h2⟩ := L ⟨a, lt_trans ha.lt j.2⟩ ha.lt
    exact ha.2 h1 h2
  · intro L
    have pos : 0 < j.1 := by
      refine lt_of_le_of_ne bot_le fun e => L.1 fun x _ => ?_
      rw [← e]; exact bot_le
    refine ⟨⟨⟨0, pos.trans j.2⟩, pos⟩, fun a ha => ?_⟩
    have s := L.succ_lt (show a.1 < j.1 from ha)
    exact ⟨⟨_, s.trans j.2⟩, Order.lt_succ a.1, s⟩

/-- **Initial parts**: the indices below j in a well-order, or any initial part without a last element. -/
theorem she_initial {I : Type v} [LinearOrder I] {σ : I → J} (hσ : StrictMono σ) (ini : ∀ a y, y < σ a → ∃ x, σ x = y) (ne : ¬ Function.Surjective σ) :
    ExEl r h r h σ ↔ Nonempty I ∧ ∀ a : I, ∃ b, a < b := by
  have up (y) (hy : ∀ x, σ x ≠ y) (a) : σ a < y := lt_of_le_of_ne (not_lt.mp fun l => by obtain ⟨x, e⟩ := ini a y l; exact hy x e) (hy a)
  refine (she_iff r h r h hσ).1.trans ⟨fun C => ?_, fun ⟨⟨a⟩, L⟩ y hy => .inl ⟨⟨a, up y hy a⟩, fun a _ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := not_forall.mp ne
    have hy : ∀ x, σ x ≠ y := fun x e => hy ⟨x, e⟩
    rcases C y hy with ⟨⟨a, _⟩, U⟩ | ⟨⟨a, l⟩, -⟩
    · exact ⟨⟨a⟩, fun b => by obtain ⟨c, l, -⟩ := U b (up y hy b); exact ⟨c, l⟩⟩
    · exact absurd (l.trans (up y hy a)) (lt_irrefl _)
  · obtain ⟨b, l⟩ := L a; exact ⟨b, l, up y hy b⟩

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.ex_level
#print axioms LogicUnity.CrossRepo.MainBench.dat_ax
#print axioms LogicUnity.CrossRepo.MainBench.satN_primrec
#print axioms LogicUnity.CrossRepo.MainBench.sat_fin
#print axioms LogicUnity.CrossRepo.MainBench.tup_iff
#print axioms LogicUnity.CrossRepo.MainBench.le1_iff
#print axioms LogicUnity.CrossRepo.MainBench.le1T_iff
#print axioms LogicUnity.CrossRepo.MainBench.lim_ordinal
#print axioms LogicUnity.CrossRepo.MainBench.she_initial
