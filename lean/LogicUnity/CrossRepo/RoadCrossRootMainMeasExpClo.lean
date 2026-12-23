import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpProg

/-!
# Every pattern lies in a closed one

`clo v`: the closure of a tuple of names: the names, the end pieces of their normal forms, and every term with every shorter exponent.
`tyD N x`: all facts about the points x, with the maps j < N, as a pattern.

* `ty_full`: the pattern of a closure is closed. `in_closed`: every copy of a pattern, along every order, is part of a copy of a closed pattern that
  contains the pattern. So no copy is lost by looking at closed patterns only; but the closed pattern depends on the copy, and the pattern itself need
  not have a least copy.
* `rigid`: every copy of the pattern of a closure along a nonempty J comes from an increasing choice of seeds in J. (That such choices give copies is
  `alk_ren`.) This is `recover_plus` for one finite pattern: all j that occur in the exponents must be allowed, and they are finitely many.
* `closure_least`, `reach`: if the seeds are the first ones, the closure is the least copy of its pattern. So every point with first seeds lies in the least
  copy of a closed pattern.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The pattern of all facts -/

/-- The codes of all facts about m points with maps j < N. -/
def codes (N m : ℕ) : List Cd := (List.range (5+N)).flatMap fun k => (List.range m).flatMap fun a => (List.range m).flatMap fun b =>
  (List.range m).map fun c => (k, a, b, c)

theorem mem_codes {N m : ℕ} {c : Cd} : c ∈ codes N m ↔ c.1 < 5 + N ∧ In m c := by
  obtain ⟨k, a, b, d⟩ := c
  simp only [codes, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, In]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, _, h4, rfl, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨_, h1, _, h2, _, h3, _, h4, rfl, rfl, rfl, rfl⟩

/-- All facts, with the signs τ. -/
def allD (N m : ℕ) (τ : Cd → Bool) : Dat := (m, (codes N m).map fun c => (c, τ c))

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

theorem mem_all {N m : ℕ} {τ : Cd → Bool} {x : Fin m → (plus r h).Iter I} (hτ : ∀ c (hc : In m c), τ c = true ↔ fholds r h x (factx c hc))
    (f : Fx m) (b : Bool) : ((f, b) : Fx m × Bool) ∈ (patx (allD N m τ) : List (Fx m × Bool)) ↔
      f.In (· < N) ∧ (fholds r h x f ↔ b = true) := by
  have M := mem_patx (D := allD N m τ) (g := (f, b))
  refine M.trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, hi, e⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hc := mem_codes.mp hc
    refine ⟨?_, (hτ c hi).symm⟩
    simp only [factx]
    split_ifs
    · trivial
    · trivial
    · change c.1 - 5 < N
      omega
  · rintro ⟨h1, h2⟩
    obtain ⟨hi, e⟩ := factx_codex f
    refine ⟨(codex f, τ (codex f)), List.mem_map_of_mem (mem_codes.mpr ⟨?_, hi⟩), hi, ?_⟩
    · rcases f with (⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩ <;> simp only [codex, code]
      any_goals omega
      have : j < N := h1
      omega
    · refine Prod.ext e.symm ?_
      have := hτ _ hi
      rw [e, h2] at this
      exact Bool.eq_iff_iff.mpr this.symm

theorem cop_all {N m : ℕ} {τ : Cd → Bool} {x : Fin m → (plus r h).Iter I} (hτ : ∀ c (hc : In m c), τ c = true ↔ fholds r h x (factx c hc))
    (y : Fin m → (plus r' h').Iter J) : Cop r' h' (patx (allD N m τ) : List (Fx m × Bool)) y ↔ Alk r h r' h' (· < N) x y := by
  classical
  constructor
  · intro H f hf
    have := H (f, decide (fholds r h x f)) ((mem_all r h hτ f _).mpr ⟨hf, by simp⟩)
    exact (this.trans decide_eq_true_iff).symm
  · rintro H ⟨f, b⟩ hf
    obtain ⟨h1, h2⟩ := (mem_all r h hτ f b).mp hf
    exact (H f h1).symm.trans h2

end

/-! ### The closure -/

/-- The end pieces of a list. -/
def ends {A : Type v} (L : List A) : List (List A) := (List.range (L.length + 1)).map fun k => L.drop k

/-- The beginnings of a list. -/
def begs {A : Type v} (L : List A) : List (List A) := (List.range (L.length + 1)).map fun k => L.take k

theorem mem_ends {A : Type v} {L K : List A} : K ∈ ends L ↔ ∃ K', L = K' ++ K := by
  simp only [ends, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨L.take k, (List.take_append_drop k L).symm⟩
  · rintro ⟨K', rfl⟩; exact ⟨K'.length, by simp, by simp⟩

theorem mem_begs {A : Type v} {L K : List A} : K ∈ begs L ↔ ∃ K', L = K ++ K' := by
  simp only [begs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨L.drop k, (List.take_append_drop k L).symm⟩
  · rintro ⟨K', rfl⟩; exact ⟨K.length, by simp, by simp⟩

section
variable {I : Type v} [LinearOrder I]

/-- **The closure of a tuple of names.** -/
def clo (v : List (Tm I)) : List (Tm I) :=
  v ++ ((v.flatMap fun L => ends (nrm L)) ++ (v.flatMap nrm).flatMap fun t => (begs t.2).map fun l => [(t.1, l)])

theorem mem_clo {v : List (Tm I)} {K : Tm I} : K ∈ clo v ↔ K ∈ v ∨ (∃ L ∈ v, ∃ K', nrm L = K' ++ K) ∨
    ∃ L ∈ v, ∃ t ∈ nrm L, ∃ l l', t.2 = l ++ l' ∧ K = [(t.1, l)] := by
  simp only [clo, List.mem_append, List.mem_flatMap, List.mem_map, mem_ends, mem_begs]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨t, ⟨L, hL, ht⟩, l, ⟨l', e⟩, rfl⟩; exact ⟨L, hL, t, ht, l, l', e, rfl⟩
  · rintro ⟨L, hL, t, ht, l, l', e, rfl⟩; exact ⟨t, ⟨L, hL, ht⟩, l, ⟨l', e⟩, rfl⟩

/-- End pieces and beginnings are in normal form. -/
theorem nrm_end {L K K' : Tm I} (e : nrm L = K' ++ K) : nrm K = K := by
  have := (nrm_iff _).mp (nrm_idem L)
  rw [e] at this
  exact (nrm_iff _).mpr ⟨fun t ht => this.1 t (List.mem_append_right _ ht), (List.pairwise_append.mp this.2).2.1⟩

theorem nrm_beg {L : Tm I} {t : Nm I} (ht : t ∈ nrm L) {l l' : List ℕ} (e : t.2 = l ++ l') : nrm [((t.1, l) : Nm I)] = [(t.1, l)] := by
  have n : nf t = t := ((nrm_iff _).mp (nrm_idem L)).1 t ht
  have d : (norm t.2).Pairwise (· ≥ ·) := norm_dec t.2
  rw [show norm t.2 = t.2 from congrArg Prod.snd n, e] at d
  have : norm l = l := norm_of_dec (List.pairwise_append.mp d).1
  exact (nrm_iff _).mpr ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact Prod.ext rfl this, List.pairwise_singleton _ _⟩

end

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

/-- The points of a list of names. -/
noncomputable def ptl (v : List (Tm I)) (a : Fin v.length) : (plus r h).Iter I := pt r h v[a]

theorem ptl_mem {v : List (Tm I)} {K : Tm I} (hK : K ∈ v) : ∃ a, ptl r h v a = pt r h K ∧ v[a] = K := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hK
  exact ⟨⟨k, hk⟩, congrArg (pt r h) e, e⟩

open Classical in
/-- **All facts about the points x**, with maps j < N. -/
noncomputable def tyD (N : ℕ) {m : ℕ} (x : Fin m → (plus r h).Iter I) : Dat := allD N m fun c => decide (∃ hc : In m c, fholds r h x (factx c hc))

/-- The signed facts. -/
noncomputable def ty (N : ℕ) {m : ℕ} (x : Fin m → (plus r h).Iter I) : List (Fx m × Bool) := patx (tyD r h N x)

open Classical in
theorem sign_ty {m : ℕ} (x : Fin m → (plus r h).Iter I) (c : Cd) (hc : In m c) :
    decide (∃ hc : In m c, fholds r h x (factx c hc)) = true ↔ fholds r h x (factx c hc) := by
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨hc, e⟩⟩

theorem mem_ty {N m : ℕ} {x : Fin m → (plus r h).Iter I} {f : Fx m} {b : Bool} : (f, b) ∈ ty r h N x ↔
    f.In (· < N) ∧ (fholds r h x f ↔ b = true) := mem_all r h (sign_ty r h x) f b

theorem cop_ty {N m : ℕ} {x : Fin m → (plus r h).Iter I} (y : Fin m → (plus r' h').Iter J) :
    Cop r' h' (ty r h N x) y ↔ Alk r h r' h' (· < N) x y := cop_all r h r' h' (sign_ty r h x) y

theorem true_ty {N m : ℕ} {x : Fin m → (plus r h).Iter I} {f : Fx m} (h1 : f.In (· < N)) (h2 : fholds r h x f) : (f, true) ∈ ty r h N x :=
  (mem_ty r h).mpr ⟨h1, by simpa using h2⟩

theorem ty_within (N : ℕ) {m : ℕ} (x : Fin m → (plus r h).Iter I) : Within (· < N) (ty r h N x) := fun f hf => ((mem_ty r h (f := f.1) (b := f.2)).mp hf).1

/-- **The pattern of a closure is closed.** -/
theorem ty_full (N : ℕ) (v : List (Tm I)) : Full (ty r h N (ptl r h (clo v))) := by
  classical
  constructor
  swap
  · intro a b _ _ _
    exact ⟨decide (ptl r h (clo v) a < ptl r h (clo v) b), (mem_ty r h).mpr ⟨trivial, by simp [fholds, holds]⟩⟩
  -- a point with the name 0
  have zero {a : Fin (clo v).length} (e : ptl r h (clo v) a = pt r h []) : Built (ty r h N (ptl r h (clo v))) a :=
    .zero a (true_ty r h trivial (by
      change iadd r h (ptl r h (clo v) a) (ptl r h (clo v) a) = ptl r h (clo v) a
      rw [e, iadd_pt]; rfl))
  have single {a : Fin (clo v).length} {t : Nm I} (e : ptl r h (clo v) a = pt r h [t]) : Built (ty r h N (ptl r h (clo v))) a :=
    .ind a (true_ty r h trivial (by change Ind r h _; rw [e]; exact ind_pt r h t))
  -- the end pieces
  have ends : ∀ K : Tm I, ∀ L ∈ v, ∀ K', nrm L = K' ++ K → ∀ a, ptl r h (clo v) a = pt r h K → Built (ty r h N (ptl r h (clo v))) a := by
    intro K
    induction K with
    | nil => exact fun _ _ _ _ a e => zero e
    | cons t K ih =>
      intro L hL K' e a ea
      have e2 : nrm L = (K' ++ [t]) ++ K := by rw [e, List.append_assoc]; rfl
      obtain ⟨b, eb, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, by rw [e]; simp, t.2, [], (List.append_nil _).symm, rfl⟩)) : [(t.1, t.2)] ∈ clo v)
      obtain ⟨c, ec, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inl ⟨L, hL, _, e2⟩)) : K ∈ clo v)
      refine .sum b c a (true_ty r h trivial ?_) (single eb) (ih L hL _ e2 c ec)
      change iadd r h (ptl r h (clo v) b) (ptl r h (clo v) c) = ptl r h (clo v) a
      rw [ea, eb, ec, iadd_pt]; rfl
  intro a
  rcases mem_clo.mp (List.getElem_mem a.2) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t, ht, l, l', e, e'⟩
  · -- the names themselves: the same point as the normal form
    obtain ⟨c, ec, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inl ⟨_, m, [], rfl⟩)) : nrm (clo v)[a.1] ∈ clo v)
    exact ends _ _ m [] rfl a ((pt_eq_iff r h _ _).mpr (nrm_idem _).symm)
  · exact ends _ L hL K' e a rfl
  · exact single (congrArg (pt r h) e')

end

/-! ### Every pattern lies in a closed one -/

/-- Points renamed. -/
def Fx.map {n m : ℕ} (e : Fin n → Fin m) : Fx n → Fx m
  | .base (.lt a b) => .base (.lt (e a) (e b))
  | .base (.sum a b c) => .base (.sum (e a) (e b) (e c))
  | .base (.closed a) => .base (.closed (e a))
  | .base (.one a) => .base (.one (e a))
  | .ind a => .ind (e a)
  | .mul j a b => .mul j (e a) (e b)

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

theorem fholds_map {n m : ℕ} (e : Fin n → Fin m) (y : Fin m → (plus r h).Iter I) (f : Fx n) :
    fholds r h y (f.map e) ↔ fholds r h (y ∘ e) f := by
  rcases f with (⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩ <;> exact Iff.rfl

theorem in_map {n m : ℕ} (e : Fin n → Fin m) {S : ℕ → Prop} {f : Fx n} (hf : f.In S) : (f.map e).In S := by
  rcases f with (⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩
  exacts [trivial, trivial, trivial, trivial, trivial, hf]

/-- **Every copy of a pattern is part of a copy of a closed pattern that contains the pattern.** The closed pattern Q is on m points, e places the n points
among them, and every signed fact of P is one of Q. If P has only maps with j < N, so has Q; for N = 0 there are none. -/
theorem in_closed {n : ℕ} {N : ℕ} {P : List (Fx n × Bool)} (hN : Within (· < N) P) (x : Fin n → (plus r h).Iter I) (hx : Cop r h P x) :
    ∃ (m : ℕ) (Q : List (Fx m × Bool)) (e : Fin n → Fin m) (X : Fin m → (plus r h).Iter I), Function.Injective e ∧ Full Q ∧ Within (· < N) Q ∧
      Cop r h Q X ∧ X ∘ e = x ∧ ∀ f ∈ P, (f.1.map e, f.2) ∈ Q := by
  choose L hL using fun a => all_named r h (x a)
  let v : List (Tm I) := List.ofFn L
  have len : n ≤ (clo v).length := by simp [clo, v]
  let e : Fin n → Fin (clo v).length := fun a => ⟨a, a.2.trans_le len⟩
  have ex : ptl r h (clo v) ∘ e = x := funext fun a => by
    rw [← hL a]
    refine congrArg (pt r h) ?_
    change (clo v)[a.1]'_ = L a
    rw [List.getElem_of_eq (show clo v = v ++ _ from rfl), List.getElem_append_left (by simp [v])]
    simp [v]
  refine ⟨_, ty r h N (ptl r h (clo v)), e, ptl r h (clo v), fun a b c => Fin.ext (Fin.mk.inj c), ty_full r h N v, ty_within r h N _,
    (cop_ty r h r h _).mpr fun _ _ => Iff.rfl, ex, fun f hf => (mem_ty r h).mpr ⟨in_map e (hN f hf), ?_⟩⟩
  rw [fholds_map, ex]
  exact hx f hf

/-! ### The copies of a closure -/

/-- The seeds of the names. -/
def Sd (v : List (Tm I)) (i : I) : Prop := ∃ L ∈ v, ∃ t ∈ nrm L, t.1 = some i

/-- The powers in the exponents are below N. -/
def Pw (N : ℕ) (v : List (Tm I)) : Prop := ∀ L ∈ v, ∀ t ∈ nrm L, ∀ k ∈ t.2, k < N

/-- Every tuple of names has a bound for the powers. -/
theorem exists_pw (v : List (Tm I)) : ∃ N, Pw N v := by
  refine ⟨(((v.flatMap nrm).flatMap Prod.snd).foldr max 0) + 1, fun L hL t ht k hk => Nat.lt_succ_of_le (le_foldr_max ?_)⟩
  exact List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨L, hL, ht⟩, hk⟩

/-- **A closure has no copies but the shifts**: a copy along J of all facts about a closure, with j up to the powers that occur, comes from an
increasing choice of seeds in J. -/
theorem rigid [Nonempty J] {N : ℕ} {v : List (Tm I)} (hN : Pw N v) {y : Fin (clo v).length → (plus r' h').Iter J}
    (hy : Cop r' h' (ty r h N (ptl r h (clo v))) y) : ∃ σ : I → J, (∀ i i', Sd v i → Sd v i' → i < i' → σ i < σ i') ∧
      ∀ a, y a = pt r' h' ((nrm (clo v)[a]).map (ren σ)) := by
  classical
  have al := (cop_ty r h r' h' y).mp hy
  set X := ptl r h (clo v) with hX
  have same {a b} (e : X a = X b) : y a = y b := by
    have h1 := (al (.base (.lt a b)) trivial).not.mp (by change ¬ X a < X b; rw [e]; exact lt_irrefl _)
    have h2 := (al (.base (.lt b a)) trivial).not.mp (by change ¬ X b < X a; rw [e]; exact lt_irrefl _)
    exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  have sum {a b c} (e : iadd r h (X a) (X b) = X c) : iadd r' h' (y a) (y b) = y c := (al (.base (.sum a b c)) trivial).mp e
  have zero {a} (e : X a = pt r h []) : y a = pt r' h' [] := by
    have e1 : iadd r' h' (y a) (y a) = y a := sum (by rw [e, iadd_pt]; rfl)
    by_contra ne
    obtain ⟨t, l1, l2, -⟩ := head_sample r' h' ne
    obtain ⟨L, eL⟩ := all_named r' h' (y a)
    rw [← eL, iadd_pt] at e1
    obtain ⟨s, g, e1⟩ := sample_eq r' h' _ _ (supp L) e1
    rw [ev_append] at e1
    have z : ev s L = 0 := add_left_cancel (e1.trans (add_zero _).symm)
    rw [← eL] at ne
    refine ne (le_antisymm (not_lt.mp fun c => ?_) (zero_le r' h' _))
    rw [lt_at r' h' g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
    exact lt_irrefl _ c
  -- the seeds
  have seeds (i : I) : ∃ j : J, Sd v i → ∀ a, X a = pt r h [(some i, [])] → y a = pt r' h' [(some j, [])] := by
    by_cases hi : Sd v i
    swap
    · exact ⟨Classical.arbitrary J, fun c => absurd c hi⟩
    obtain ⟨L, hL, t, ht, e⟩ := hi
    obtain ⟨p, ep, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, [], t.2, rfl, rfl⟩)) : [(t.1, [])] ∈ clo v)
    rw [e] at ep
    have c : Closed r' h' (y p) := (al (.base (.closed p)) trivial).mp (by change Closed r h (X p); rw [hX, ep]; exact closed_base r h _)
    have nd : Ind r' h' (y p) := (al (.ind p) trivial).mp (by change Ind r h (X p); rw [hX, ep]; exact ind_pt r h _)
    have n1 : y p ≠ pt r' h' [(none, [])] := (al (.base (.one p)) trivial).not.mp (by
      change X p ≠ _
      rw [hX, ep]
      intro e
      have := (pt_eq_iff r h _ _).mp e
      have : ([(some i, [])] : Tm I) = [(none, [])] := this
      simp at this)
    rcases (closed_iff r' h' _).mp c with c | c | ⟨j, c⟩
    · exact absurd c (ind_ne r' h' nd)
    · exact absurd c n1
    · exact ⟨j, fun _ a ea => by rw [same (ea.trans ep.symm), c, pt_seed]⟩
  choose σ hσ using seeds
  -- the terms with shorter exponents
  have terms : ∀ L ∈ v, ∀ t ∈ nrm L, ∀ l l', t.2 = l ++ l' → ∀ a, X a = pt r h [(t.1, l)] → y a = pt r' h' [(t.1.map σ, l)] := by
    intro L hL t ht l
    induction l using List.reverseRecOn with
    | nil =>
      intro l' _ a ea
      cases c : t.1 with
      | none =>
        rw [c] at ea
        exact (al (.base (.one a)) trivial).mp ea
      | some i =>
        rw [c] at ea
        exact hσ i ⟨L, hL, t, ht, c⟩ a ea
    | append_singleton l j ih =>
      intro l' e a ea
      have e2 : t.2 = l ++ ([j] ++ l') := by rw [e, List.append_assoc]
      obtain ⟨b, eb, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, l, _, e2, rfl⟩)) : [(t.1, l)] ∈ clo v)
      have hj : j < N := hN L hL t ht j (by rw [e]; simp)
      have m : imul r' h' j (y b) = y a := (al (.mul j b a) hj).mp (by
        change imul r h j (X b) = X a
        rw [ea, hX, eb, imul_pt])
      rw [← m, ih _ e2 b eb, imul_pt]
  -- the end pieces
  have ends : ∀ K : Tm I, ∀ L ∈ v, ∀ K', nrm L = K' ++ K → ∀ a, X a = pt r h K → y a = pt r' h' (K.map (ren σ)) := by
    intro K
    induction K with
    | nil => exact fun _ _ _ _ a e => zero e
    | cons t K ih =>
      intro L hL K' e a ea
      have e2 : nrm L = (K' ++ [t]) ++ K := by rw [e, List.append_assoc]; rfl
      have ht : t ∈ nrm L := by rw [e]; simp
      obtain ⟨b, eb, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, t.2, [], (List.append_nil _).symm, rfl⟩)) : [(t.1, t.2)] ∈ clo v)
      obtain ⟨c, ec, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inl ⟨L, hL, _, e2⟩)) : K ∈ clo v)
      have := sum (a := b) (b := c) (c := a) (by rw [hX, eb, ec, iadd_pt, ← hX, ea]; rfl)
      rw [← this, terms L hL t ht t.2 [] (List.append_nil _).symm b eb, ih L hL _ e2 c ec, iadd_pt]
      rfl
  refine ⟨σ, fun i i' hi hi' l => ?_, fun a => ?_⟩
  · have name {i} (hi : Sd v i) : ∃ p, X p = pt r h [(some i, [])] := by
      obtain ⟨L, hL, t, ht, e⟩ := hi
      obtain ⟨p, ep, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, [], t.2, rfl, rfl⟩)) : [(t.1, [])] ∈ clo v)
      exact ⟨p, by rw [← e]; exact ep⟩
    obtain ⟨p, ep⟩ := name hi
    obtain ⟨q, eq⟩ := name hi'
    have := (al (.base (.lt p q)) trivial).mp (by
      change X p < X q
      rw [ep, eq, pt_seed, pt_seed]; exact (plus r h).seed_strict l)
    have : y p < y q := this
    rw [hσ i hi p ep, hσ i' hi' q eq, pt_seed, pt_seed] at this
    exact (plus r' h').seed_strict.lt_iff_lt.mp this
  · rcases mem_clo.mp (List.getElem_mem a.2) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t, ht, l, l', e, e'⟩
    · exact ends _ _ m [] rfl a ((pt_eq_iff r h _ _).mpr (nrm_idem _).symm)
    · have n : nrm (clo v)[a] = (clo v)[a] := nrm_end e
      rw [n]; exact ends _ L hL K' e a rfl
    · have e' : (clo v)[a] = [(t.1, l)] := e'
      rw [e', nrm_beg ht e]
      exact terms L hL t ht l l' e a (congrArg (pt r h) e')

/-- Raising the seeds raises the points. -/
theorem ren_ge {σ : I → I} {K : Tm I} (hK : ∀ t ∈ K, ∀ i, t.1 = some i → i ≤ σ i) : pt r h K ≤ pt r h (K.map (ren σ)) := by
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (K ++ K.map (ren σ)))
  have o : ∀ t ∈ K ++ K.map (ren σ), Over (supp (K ++ K.map (ren σ))) t := fun t ht => over_supp _ ht
  rw [← not_lt, lt_at r h g (fun t ht => o t (List.mem_append_right _ ht)) (fun t ht => o t (List.mem_append_left _ ht)), not_lt]
  have : ∀ K' : Tm I, (∀ t ∈ K', t ∈ K) → ev s K' ≤ ev s (K'.map (ren σ)) := by
    intro K'
    induction K' with
    | nil => exact fun _ => le_rfl
    | cons t K' ih =>
      intro H
      refine add_le_add ?_ (ih fun x hx => H x (List.mem_cons_of_mem _ hx))
      have ht := H t List.mem_cons_self
      obtain ⟨_ | i, l⟩ := t
      · exact le_rfl
      · have le := hK _ ht i rfl
        have m1 := o _ (List.mem_append_left _ ht) i rfl
        have m2 := o _ (List.mem_append_right _ (List.mem_map_of_mem ht)) (σ i) rfl
        have : (s i : Ordinal.{u}) ≤ s (σ i) := by
          rcases le.eq_or_lt with c | c
          · rw [← c]
          · exact (Subtype.coe_lt_coe.mpr (g.2 i m1 _ m2 c)).le
        exact mul_le_mul_left this _
  exact this K fun _ h => h

/-- **A closure whose seeds are the first ones is the least copy of its pattern**, along ω. -/
theorem closure_least {N : ℕ} {v : List (Tm ℕ)} (hN : Pw N v) (hv : ∀ i, Sd v i → ∀ k < i, Sd v k) :
    IsLeast' r h (ty r h N (ptl r h (clo v))) (ptl r h (clo v)) := by
  refine ⟨(cop_ty r h r h _).mpr fun _ _ => Iff.rfl, fun y hy a => ?_⟩
  obtain ⟨σ, h1, h2⟩ := rigid r h r h hN hy
  have up : ∀ i, Sd v i → i ≤ σ i := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      have hi' := hv _ hi i (Nat.lt_succ_self i)
      exact Nat.succ_le_of_lt ((ih hi').trans_lt (h1 i (i+1) hi' hi (Nat.lt_succ_self i)))
  rw [h2 a]
  have e : ptl r h (clo v) a = pt r h (nrm (clo v)[a]) := (pt_eq_iff r h _ _).mpr (nrm_idem _).symm
  rw [e]
  refine ren_ge r h fun t ht i hi => up i ?_
  rcases mem_clo.mp (List.getElem_mem a.2) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t', ht', l, l', e, e'⟩
  · exact ⟨_, m, t, ht, hi⟩
  · have n : nrm (clo v)[a] = (clo v)[a] := nrm_end e
    rw [n] at ht
    exact ⟨L, hL, t, by rw [e]; exact List.mem_append_right _ ht, hi⟩
  · have e' : (clo v)[a] = [(t'.1, l)] := e'
    rw [e', nrm_beg ht' e, List.mem_singleton] at ht
    exact ⟨L, hL, t', ht', by rw [← hi, ht]⟩

/-- **Every point along ω whose seeds are the first ones lies in the least copy of a closed pattern.** -/
theorem reach (L : Tm ℕ) (hL : ∀ t ∈ nrm L, ∀ i, t.1 = some i → ∀ k < i, ∃ t ∈ nrm L, t.1 = some k) :
    ∃ (m : ℕ) (Q : List (Fx m × Bool)) (X : Fin m → (plus r h).Iter ℕ) (a : Fin m), Full Q ∧ IsLeast' r h Q X ∧ X a = pt r h L := by
  obtain ⟨N, hN⟩ := exists_pw [L]
  obtain ⟨a, ea, -⟩ := ptl_mem r h (mem_clo.mpr (.inl List.mem_cons_self) : L ∈ clo [L])
  refine ⟨_, _, _, a, ty_full r h N [L], closure_least r h hN ?_, ea⟩
  rintro i ⟨L', hL', t, ht, e⟩ k hk
  rw [List.mem_singleton.mp hL'] at ht
  obtain ⟨t', ht', e'⟩ := hL t ht i e k hk
  exact ⟨L, List.mem_cons_self, t', ht', e'⟩

/-! ### Finitely many closed patterns for each pattern -/

/-- **Copies are read off from the least copies of closed patterns**: below each copy x along ω of a pattern P lies the restriction of the least copy of a closed
pattern that contains P. -/
theorem below_closed {n : ℕ} {N : ℕ} {P : List (Fx n × Bool)} (hN : Within (· < N) P) (x : Fin n → (plus r h).Iter ℕ) (hx : Cop r h P x) :
    ∃ (m : ℕ) (Q : List (Fx m × Bool)) (e : Fin n → Fin m) (X : Fin m → (plus r h).Iter ℕ), Full Q ∧ Within (· < N) Q ∧ (∀ f ∈ P, (f.1.map e, f.2) ∈ Q) ∧
      IsLeast' r h Q X ∧ Cop r h P (X ∘ e) ∧ ∀ a, (X ∘ e) a ≤ x a := by
  obtain ⟨m, Q, e, Y, -, F, w, hY, eY, sub⟩ := in_closed r h hN x hx
  obtain ⟨X, lX⟩ := least_nat r h F ⟨Y, hY⟩
  refine ⟨m, Q, e, X, F, w, sub, lX, fun f hf => ?_, fun a => ?_⟩
  · rw [← fholds_map]; exact lX.1 _ (sub f hf)
  · rw [← eY]; exact lX.2 Y hY (e a)

end

end LogicUnity.CrossRepo.MainMeasExp
