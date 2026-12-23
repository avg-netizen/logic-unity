import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumFn

/-!
# The points of the iterates of the structure with addition

A name is a finite list of names from `RoadCrossRootMainMeasCalcName`: such a name t is a seed i or 0, plus an ordinal
δ < ω^ω; as a member of the list it stands for ω^(seed i + δ), which is seed i · ω^δ, or for ω^δ. The list stands for
the sum. `all_named`: every point of every iterate has a name.
`const_iff`: the constants of the structure are the ordinals below ω^(ω^ω).
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl exists_val Nm)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v}

/-- A name: a list of terms. -/
abbrev Tm (I : Type v) := List (Nm I)

/-- The value of a term at a sample of the seeds. -/
noncomputable def term (s : I → Pt θ) : Nm I → Ordinal.{u}
  | (none, l) => ω ^ val l
  | (some i, l) => s i * ω ^ val l

theorem term_lt (h : ℵ₀ < θ) (s : I → Pt θ) (t : Nm I) : term s t < θ.ord := by
  obtain ⟨_ | i, l⟩ := t
  · exact opow_lt h (val_lt_ord h l)
  · exact mul_lt h (s i).2 (opow_lt h (val_lt_ord h l))

/-- The value of a name at a sample. -/
noncomputable def ev (s : I → Pt θ) : Tm I → Ordinal.{u}
  | [] => 0
  | t :: L => term s t + ev s L

theorem ev_lt (h : ℵ₀ < θ) (s : I → Pt θ) : ∀ L : Tm I, ev s L < θ.ord
  | [] => (ord_limit h).bot_lt
  | t :: L => isPrincipal_add_ord h.le (term_lt h s t) (ev_lt h s L)

theorem ev_append (s : I → Pt θ) : ∀ L L' : Tm I, ev s (L ++ L') = ev s L + ev s L'
  | [], _ => (zero_add _).symm
  | t :: L, L' => by rw [List.cons_append, ev, ev, ev_append s L L', add_assoc]

/-- The names of the constants tv C. -/
theorem ev_none (s : I → Pt θ) : ∀ C : List (List ℕ), ev s (C.map fun l => ((none, l) : Nm I)) = tv C
  | [] => rfl
  | l :: C => by rw [List.map_cons, ev, tv, ev_none s C]; rfl

/-- The names of the points seed i · tv C. -/
theorem ev_some (s : I → Pt θ) (i : I) :
    ∀ C : List (List ℕ), ev s (C.map fun l => ((some i, l) : Nm I)) = s i * tv C
  | [] => (mul_zero _).symm
  | l :: C => by rw [List.map_cons, ev, tv, ev_some s i C, mul_add]; rfl

/-- The function of the sample. -/
noncomputable def evPt (L : Tm I) (s : I → Pt θ) : Pt θ := ⟨ev s L, ev_lt h s L⟩

variable [LinearOrder I]

theorem evPt_mem : ∀ L : Tm I, evPt h L ∈ (plus r h).names I
  | [] => ⟨0, _, Fin.elim0, zero_fn r h 0, rfl⟩
  | (o, l) :: L => by
    have hc := opow_lt h (val_lt_ord h l)
    have h1 : (fun s : I → Pt θ => (⟨term s (o, l), term_lt h s _⟩ : Pt θ)) ∈ (plus r h).names I := by
      obtain _ | i := o
      · refine ⟨0, _, Fin.elim0, (mulFn_pow r h l).comp hc (one_fn r h 0), ?_⟩
        funext s
        exact Subtype.ext (one_mul _).symm
      · exact ⟨1, _, fun _ => i, mulFn_pow r h l hc, rfl⟩
    exact (plus r h).comp_names (add_fn r h) ![_, evPt h L] (by
      intro k; fin_cases k
      exacts [h1, evPt_mem L])

/-- **The point with a name.** -/
noncomputable def pt (L : Tm I) : (plus r h).Iter I := (plus r h).el (evPt h L) (evPt_mem r h L)

theorem pt_seed (i : I) : pt r h [(some i, [])] = (plus r h).seed i := by
  refine ((plus r h).el_eq (hf := evPt_mem r h _) (hg := (plus r h).coord_names i)).mpr ?_
  refine AE.mono (ae_univ _) fun s _ => Subtype.ext ?_
  change (s i : Ordinal.{u}) * ω ^ (0 : Ordinal.{u}) + 0 = s i
  rw [opow_zero, mul_one, add_zero]

/-- The seed at i is good and beyond the earlier ones, for almost all samples. -/
theorem ae_good (k : ℕ) {n : ℕ} {a : Fin n → I} {i : I} (l : ∀ j, a j < i) :
    (plus r h).ae {s : I → Pt θ | Gd h k (s i) ∧ ∀ j, s (a j) < s i} :=
  (plus r h).ae_snoc l (fun t => {x | Gd h k x ∧ ∀ j, t j < x})
    (ae_of_forall _ fun s => most r h k (s ∘ a))

/-! ### Every point has a name -/

theorem fin_ae {κ : Type} (F : Finset κ) (T : κ → Set (I → Pt θ)) (ht : ∀ c ∈ F, (plus r h).Tame (T c))
    (H : (plus r h).ae {s | ∃ c ∈ F, s ∈ T c}) : ∃ c ∈ F, (plus r h).ae (T c) := by
  classical
  by_contra no
  push Not at no
  have key : ∀ G ⊆ F, (plus r h).ae {s | ∀ c ∈ G, s ∉ T c} := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; exact AE.mono (ae_univ _) fun s _ c hc => absurd hc (Finset.notMem_empty c)
    | insert c G _ ih =>
      intro sub
      have c1 := ((plus r h).dich (ht c (sub (Finset.mem_insert_self _ _)))).resolve_left
        (no c (sub (Finset.mem_insert_self _ _)))
      refine AE.mono (AE.inter c1 (ih ((Finset.subset_insert _ _).trans sub))) fun s m d hd => ?_
      rcases Finset.mem_insert.mp hd with rfl | hd
      exacts [m.1, m.2 d hd]
  obtain ⟨s, ⟨c, hc, m⟩, m'⟩ := (plus r h).ae_ne (AE.inter H (key F subset_rfl))
  exact m' c hc m

/-- A value with last index i is seed i · c plus a value with the earlier indices. -/
theorem block {n : ℕ} {f : (Fin (n+1) → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn (n+1)) {a : Fin (n+1) → I}
    (ha : StrictMono a) : ∃ (C : List (List ℕ)) (g : (Fin n → Pt θ) → Pt θ), g ∈ (plus r h).fn n ∧
      (plus r h).ae {s : I → Pt θ | (f (s ∘ a) : Ordinal.{u}) =
        s (a (Fin.last n)) * tv C + g (s ∘ a ∘ Fin.castSucc)} := by
  classical
  obtain ⟨k, hk⟩ := hf
  have hf : f ∈ (plus r h).fn (n+1) := ⟨k, hk⟩
  have lt : ∀ j, (a ∘ Fin.castSucc) j < a (Fin.last n) := fun j => ha (Fin.castSucc_lt_last j)
  set i := a (Fin.last n)
  have G := ae_good r h k lt
  -- the finitely many coefficients
  have fin := isolated_finite θ k
  have ex (c : Ordinal.{u}) (hc : c ∈ fin.toFinset) : ∃ C, tv C = c :=
    exists_tv c (isolated_lt h k ((Set.Finite.mem_toFinset _).mp hc).1 ((Set.Finite.mem_toFinset _).mp hc).2)
  choose! N hN using ex
  let F : Finset (List (List ℕ)) := fin.toFinset.image N
  let B (C : List (List ℕ)) (t : Fin (n+1) → Pt θ) : Pt θ := sub (f t) (mulPt h (tv_lt_ord h C) (t (Fin.last n)))
  have hB (C) : B C ∈ (plus r h).fn (n+1) := sub_fn r h hf ((mul_fn r h C).comp _ ((plus r h).coord _))
  let R (C : List (List ℕ)) : Set (Fin (n+1) → Pt θ) :=
    {t | f t < mulPt h (tv_lt_ord h C) (t (Fin.last n))}ᶜ ∩ {t | B C t < t (Fin.last n)}
  have hR (C) : R C ∈ (plus r h).rel (n+1) := (plus r h).inter
    ((plus r h).compl ((plus r h).lt hf ((mul_fn r h C).comp _ ((plus r h).coord _))))
    ((plus r h).lt (hB C) ((plus r h).coord _))
  obtain ⟨C, -, hC⟩ := fin_ae r h F (fun C => {s : I → Pt θ | s ∘ a ∈ R C}) (fun C _ => ⟨_, _, a, hR C, rfl⟩) (by
    refine AE.mono G fun s ⟨g, l⟩ => ?_
    have x0 : 0 < (s i : Ordinal.{u}) := g.limit.bot_lt
    have w : sn (s ∘ a ∘ Fin.castSucc) (s i) = s ∘ a := sn_comp s a
    have co := coeff h hk g (s := s ∘ a ∘ Fin.castSucc) l
    rw [w] at co
    have m : (f (s ∘ a) : Ordinal.{u}) / s i ∈ fin.toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨(MainMeasCalc.div_le_self' _ _).trans_lt (f (s ∘ a)).2, co⟩
    refine ⟨_, Finset.mem_image_of_mem N m, ?_, ?_⟩
    · change ¬ ((f (s ∘ a) : Ordinal.{u}) < s i * tv (N _))
      rw [not_lt]
      rw [hN _ m]
      exact Ordinal.mul_div_le _ _
    · change (f (s ∘ a) : Ordinal.{u}) - s i * tv (N _) < s i
      rw [hN _ m]
      rw [← Ordinal.mod_def]
      exact Ordinal.mod_lt _ x0.ne')
  obtain ⟨g, hg, H⟩ := (plus r h).press (hB C)
  refine ⟨C, g, hg, ?_⟩
  have D := (plus r h).drop_last (hB C) H ha le_rfl (AE.mono hC fun s m => m.2)
  refine AE.mono (AE.inter hC D) fun s m => ?_
  have e : (B C (s ∘ a) : Ordinal.{u}) = g (s ∘ a ∘ Fin.castSucc) := congrArg Subtype.val m.2
  have c : ¬ ((f (s ∘ a) : Ordinal.{u}) < s i * tv C) := m.1.1
  rw [mem_setOf_eq, ← e]
  exact (Ordinal.add_sub_cancel_of_le (not_lt.mp c)).symm

/-- A constant of the structure lies below ω^(ω^ω). -/
theorem const_named {f : (Fin 0 → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn 0) : ∃ C, ∀ s, (f s : Ordinal.{u}) = tv C := by
  obtain ⟨k, hk⟩ := hf
  have hk : ∀ t t' : Fin 1 → Pt θ, tp θ.ord k (vl t) = tp θ.ord k (vl t') → t 0 = f (t ∘ Fin.castSucc) →
    t' 0 = f (t' ∘ Fin.castSucc) := hk
  have sg (s : Fin 0 → Pt θ) : f s = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
  have lt := isolated_lt h k (f Fin.elim0).2 fun c' hc' e => by
    have := tp_vars (fun _ : Fin 1 => (2 : Fin 3)) e
    have := hk (fun _ => f Fin.elim0) (fun _ => ⟨c', hc'⟩) this (sg _).symm
    exact congrArg Subtype.val (this.trans (sg _))
  obtain ⟨C, hC⟩ := exists_tv _ lt
  exact ⟨C, fun s => by rw [sg, hC]⟩

/-- **The constants of the structure are the ordinals below ω^(ω^ω).** -/
theorem const_iff (c : Pt θ) : (fun _ : Fin 0 → Pt θ => c) ∈ (plus r h).fn 0 ↔
    (c : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  constructor
  · intro m
    obtain ⟨C, hC⟩ := const_named r h m
    exact (hC Fin.elim0) ▸ tv_lt C
  · intro l
    obtain ⟨C, hC⟩ := exists_tv _ l
    have := (mul_fn r h C).comp (tv_lt_ord h C) (one_fn r h 0)
    convert this using 2
    exact Subtype.ext (((one_mul _).trans hC).symm)

/-- **Every point has a name.** -/
theorem all_named (p : (plus r h).Iter I) : ∃ L, pt r h L = p := by
  have key : ∀ (n : ℕ) (f : (Fin n → Pt θ) → Pt θ) (a : Fin n → I), f ∈ (plus r h).fn n → StrictMono a →
      ∃ L : Tm I, (plus r h).ae {s : I → Pt θ | ev s L = f (s ∘ a)} := by
    intro n
    induction n with
    | zero =>
      intro f a hf _
      obtain ⟨C, hC⟩ := const_named r h hf
      exact ⟨C.map fun l => (none, l), AE.mono (ae_univ _) fun s _ => by rw [mem_setOf_eq, ev_none, hC]⟩
    | succ n ih =>
      intro f a hf ha
      obtain ⟨C, g, hg, e⟩ := block r h hf ha
      obtain ⟨L, hL⟩ := ih g (a ∘ Fin.castSucc) hg (ha.comp Fin.strictMono_castSucc)
      refine ⟨(C.map fun l => (some (a (Fin.last n)), l)) ++ L, AE.mono (AE.inter e hL) fun s m => ?_⟩
      have m2 : ev s L = g (s ∘ a ∘ Fin.castSucc) := m.2
      rw [mem_setOf_eq, ev_append, ev_some, m2]
      exact m.1.symm
  obtain ⟨n, f, a, hf, ha, e⟩ := (plus r h).name_increasing p
  obtain ⟨L, hL⟩ := key n f a hf ha
  refine ⟨L, ?_⟩
  rw [e]
  exact ((plus r h).el_eq (hf := evPt_mem r h L)).mpr (AE.mono hL fun s m => Subtype.ext m)

end LogicUnity.CrossRepo.MainMeasSum
