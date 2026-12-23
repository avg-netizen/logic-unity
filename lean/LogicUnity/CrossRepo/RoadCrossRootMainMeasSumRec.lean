import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp

/-!
# Shifts, and what recovers them

* `ext_name`: a shift of the seeds renames the seeds in the names.
* `mul_not_plain`: seed·ω is a point and not a sum of seeds and a constant.
* `iadd`, `imul j`: addition and x ↦ x·ω^(ω^j) in the iterates. `Closed`: no smaller point is moved past p by the
  maps `imul j`. `closed_iff`: these are 0, 1 and the seeds.
* `recover_plus`: a map between iterates is a shift iff it keeps sums, the maps `imul j`, 1 and the closed points.
* `raise_map`, `later_map`, `bottom_map`: none of the last three conditions can be left out, even for maps that
  keep the order. (`raise_map`, `later_map`: maps of an iterate into itself; `bottom_map`: into the iterate along
  `WithBot I`, with a new first index.)
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl val_norm norm norm_dec ltL_iff Nm nf nlt ren)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type v} [LinearOrder I] [LinearOrder J]

theorem ev_ren (σ : I → J) (s : J → Pt θ) : ∀ L : Tm I, ev s (L.map (ren σ)) = ev (s ∘ σ) L
  | [] => rfl
  | (o, l) :: L => by
    rw [List.map_cons, ev, ev, ev_ren σ s L]
    cases o <;> rfl

/-- **Shifts of the seeds act on names by renaming.** -/
theorem ext_name {σ : I → J} (hσ : StrictMono σ) (L : Tm I) :
    (plus r h).ext hσ (pt r h L) = pt r h (L.map (ren σ)) := by
  rw [pt, (plus r h).ext_el hσ]
  refine ((plus r h).el_eq (hg := evPt_mem r h _)).mpr (AE.mono (ae_univ _) fun s _ => Subtype.ext ?_)
  exact (ev_ren σ s L).symm

/-- The name uses seeds and constants only. -/
def Plain (L : Tm I) : Prop := ∀ t ∈ L, t.1 ≠ none → t.2 = []

/-- **seed·ω is a point and not a sum of seeds and a constant.** -/
theorem mul_not_plain (i : I) (L : Tm I) (hL : Plain L) : pt r h L ≠ pt r h [(some i, [0])] := by
  intro e
  have e := (pt_eq_iff r h _ _).mp e
  have m : ((some i, [0]) : Nm I) ∈ nrm L := by rw [e]; exact List.mem_cons_self
  obtain ⟨⟨o, l⟩, ht, e⟩ := nrm_mem m
  have e1 : some i = o := congrArg Prod.fst e
  have e2 : [0] = norm l := congrArg Prod.snd e
  have := hL _ ht (by rw [← e1]; simp)
  simp only at this
  rw [this] at e2
  exact List.cons_ne_nil _ _ (e2.trans rfl)

/-! ### Addition and multiplication in the iterate -/

/-- Addition of points. -/
noncomputable def iadd (p q : (plus r h).Iter I) : (plus r h).Iter I :=
  (plus r h).el _ ((plus r h).comp_names (add_fn r h) ![(plus r h).nm p, (plus r h).nm q]
    (by intro k; fin_cases k; exacts [(plus r h).nm_mem p, (plus r h).nm_mem q]))

theorem pow_lt (h : ℵ₀ < θ) (j : ℕ) : (ω : Ordinal.{u}) ^ W j < θ.ord := opow_lt h (W_lt h j)

/-- x ↦ x·ω^(ω^j) on points. -/
noncomputable def imul (j : ℕ) (p : (plus r h).Iter I) : (plus r h).Iter I :=
  (plus r h).el _ ((plus r h).comp_names (mulFn_step r h j (pow_lt h j)) (fun _ => (plus r h).nm p)
    fun _ => (plus r h).nm_mem p)

theorem iadd_pt (L L' : Tm I) : iadd r h (pt r h L) (pt r h L') = pt r h (L ++ L') := by
  refine ((plus r h).el_eq (hg := evPt_mem r h _)).mpr ?_
  refine AE.mono (AE.inter ((plus r h).nm_el (evPt_mem r h L)) ((plus r h).nm_el (evPt_mem r h L'))) fun s m => ?_
  have m1 : (plus r h).nm (pt r h L) s = evPt h L s := m.1
  have m2 : (plus r h).nm (pt r h L') s = evPt h L' s := m.2
  change add h ((plus r h).nm (pt r h L) s) ((plus r h).nm (pt r h L') s) = _
  rw [m1, m2]
  exact Subtype.ext (ev_append s L L').symm

theorem imul_ev (j : ℕ) (L : Tm I) :
    (plus r h).ae {s | ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j} := by
  refine AE.mono (AE.inter ((plus r h).nm_el (evPt_mem r h L)) ((plus r h).nm_el ((plus r h).comp_names
    (mulFn_step r h j (pow_lt h j)) (fun _ => (plus r h).nm (pt r h L)) fun _ => (plus r h).nm_mem _))) fun s m => ?_
  have m1 : (plus r h).nm (pt r h L) s = evPt h L s := m.1
  have m2 : (plus r h).nm (imul r h j (pt r h L)) s = mulPt h (pow_lt h j) ((plus r h).nm (pt r h L) s) := m.2
  rw [mem_setOf_eq, m2, m1]
  rfl

theorem val_append : ∀ l l' : List ℕ, val.{u} (l ++ l') = val l + val l'
  | [], _ => (zero_add _).symm
  | k :: l, l' => by rw [List.cons_append, val, val, val_append l l', add_assoc]

theorem nm_ev (L : Tm I) : (plus r h).ae {s | ((plus r h).nm (pt r h L) s : Ordinal.{u}) = ev s L} :=
  AE.mono ((plus r h).nm_el (evPt_mem r h L)) fun _ m => congrArg Subtype.val m

theorem eq_of_ev {p q : (plus r h).Iter I}
    (H : (plus r h).ae {s | ((plus r h).nm p s : Ordinal.{u}) = (plus r h).nm q s}) : p = q := by
  rw [← (plus r h).el_nm p, ← (plus r h).el_nm q]
  exact (plus r h).el_eq.mpr (AE.mono H fun s m => Subtype.ext m)

theorem lt_iff_ev {p q : (plus r h).Iter I} :
    p < q ↔ (plus r h).ae {s | ((plus r h).nm p s : Ordinal.{u}) < (plus r h).nm q s} := by
  conv_lhs => rw [← (plus r h).el_nm p, ← (plus r h).el_nm q]
  exact (plus r h).el_lt

theorem imul_pt (j : ℕ) (o : Option I) (l : List ℕ) :
    imul r h j (pt r h [(o, l)]) = pt r h [(o, l ++ [j])] := by
  refine eq_of_ev r h (AE.mono (AE.inter (imul_ev r h j [(o, l)]) (nm_ev r h [(o, l ++ [j])])) fun s m => ?_)
  have m1 : ((plus r h).nm (imul r h j (pt r h [(o, l)])) s : Ordinal.{u}) = ev s [(o, l)] * ω ^ W j := m.1
  have m2 : ((plus r h).nm (pt r h [(o, l ++ [j])]) s : Ordinal.{u}) = ev s [(o, l ++ [j])] := m.2
  rw [mem_setOf_eq, m1, m2]
  have w : val.{u} (l ++ [j]) = val l + W j := by rw [val_append, val, val, add_zero]
  cases o <;> simp only [ev, term, add_zero, w, opow_add, mul_assoc]

/-! ### Closed points -/

/-- No smaller point is moved to p or past it by a map `imul j`. -/
def Closed (p : (plus r h).Iter I) : Prop := ∀ j, ∀ q < p, imul r h j q < p

theorem val_lt_W (l : List ℕ) : ∃ m : ℕ, val.{u} l < W m := by
  obtain ⟨c, hc, l1⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp (val_dl.{u} l)
  obtain ⟨m, rfl⟩ := lt_omega0.mp hc
  exact ⟨m, by rwa [W, ← opow_natCast]⟩

theorem ex_append {s : I → Pt θ} (o : Option I) (l : List ℕ) : ex s (o, l) = ex s (o, []) + val l := by
  cases o
  · exact (zero_add _).symm
  · exact congrArg (· + val l) (add_zero _).symm

/-- A closed point is 0, 1 or a seed. -/
theorem closed_cases {p : (plus r h).Iter I} (c : Closed r h p) : p = pt r h [] ∨ ∃ o, p = pt r h [(o, [])] := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm] at c ⊢
  have d := (nrm_iff _).mp (nrm_idem L)
  generalize nrm L = N at c d ⊢
  cases N with
  | nil => exact .inl rfl
  | cons t N =>
    obtain ⟨o, l⟩ := t
    refine .inr ⟨o, ?_⟩
    set L := (o, l) :: N
    have G := ae_fine r h (supp L)
    have hO : ∀ t ∈ L, Over (supp L) t := fun t ht => over_supp L ht
    have hb : ∀ t ∈ ([(o, [])] : Tm I), Over (supp L) t := by
      intro t ht i hi
      rw [List.mem_singleton.mp ht] at hi
      exact hO (o, l) List.mem_cons_self i hi
    obtain ⟨m, hm⟩ := val_lt_W.{u} l
    have big : pt r h L < imul r h m (pt r h [(o, [])]) := by
      refine (lt_iff_ev r h).mpr (AE.mono (AE.inter G (AE.inter (nm_ev r h L) (imul_ev r h m [(o, [])]))) fun s n => ?_)
      have g : Fine h (supp L) s := n.1
      have n1 : ((plus r h).nm (pt r h L) s : Ordinal.{u}) = ev s L := n.2.1
      have n2 : ((plus r h).nm (imul r h m (pt r h [(o, [])])) s : Ordinal.{u}) = ev s [(o, [])] * ω ^ W m := n.2.2
      have e1 : sm (ex s) [(o, [])] = ω ^ ex s (o, []) := add_zero _
      rw [mem_setOf_eq, n1, n2, ev_sm h g hO, ev_sm h g hb, e1, ← opow_add]
      have R := ex_right h g
      refine sm_lt R fun a ha => ?_
      have le : ex s a ≤ ex s (o, l) := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact (R.false (hO _ List.mem_cons_self) (hO a ha)).mp ((List.pairwise_cons.mp d.2).1 a ha')
      refine le.trans_lt ?_
      rw [ex_append]
      exact (add_lt_add_iff_left _).mpr hm
    refine le_antisymm (not_lt.mp fun l' => lt_asymm big (c m _ l')) (not_lt.mp fun l' => ?_)
    obtain ⟨s, g, l'⟩ := (plus r h).ae_ne (AE.inter G (((plus r h).el_lt (hf := evPt_mem r h _)
      (hg := evPt_mem r h _)).mp l'))
    have l' : ev s L < ev s [(o, [])] := l'
    rw [ev_sm h g hO, ev_sm h g hb, sm, sm, sm, add_zero, ex_append] at l'
    exact absurd l' (not_lt.mpr ((opow_le_opow_right omega0_pos le_self_add).trans le_self_add))

theorem closed_zero : Closed r h (pt r h ([] : Tm I)) := fun _ q hq => by
  obtain ⟨s, m⟩ := (plus r h).ae_ne (AE.inter ((lt_iff_ev r h).mp hq) (nm_ev r h []))
  have m1 : ((plus r h).nm q s : Ordinal.{u}) < (plus r h).nm (pt r h []) s := m.1
  have m2 : ((plus r h).nm (pt r h []) s : Ordinal.{u}) = 0 := m.2
  rw [m2] at m1
  exact absurd m1 not_lt_zero

/-- 1 and the seeds are closed. -/
theorem closed_base (o : Option I) : Closed r h (pt r h [(o, [])]) := fun j q hq => by
  obtain ⟨L, rfl⟩ := all_named r h q
  refine (lt_iff_ev r h).mpr (AE.mono (AE.inter (ae_fine r h (supp [((o, []) : Nm I)])) (AE.inter ((lt_iff_ev r h).mp hq)
    (AE.inter (nm_ev r h L) (AE.inter (nm_ev r h [(o, [])]) (imul_ev r h j L))))) fun s n => ?_)
  have g : Fine h (supp [((o, []) : Nm I)]) s := n.1
  have n1 : ((plus r h).nm (pt r h L) s : Ordinal.{u}) < (plus r h).nm (pt r h [(o, [])]) s := n.2.1
  have n2 : ((plus r h).nm (pt r h L) s : Ordinal.{u}) = ev s L := n.2.2.1
  have n3 : ((plus r h).nm (pt r h [(o, [])]) s : Ordinal.{u}) = ev s [(o, [])] := n.2.2.2.1
  have n4 : ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j := n.2.2.2.2
  rw [n2, n3] at n1
  rw [mem_setOf_eq, n3, n4]
  cases o with
  | none =>
    have e : ev s [((none, []) : Nm I)] = 1 := by simp [ev, term, val]
    rw [e] at n1 ⊢
    rw [Order.lt_one_iff.mp n1, zero_mul]
    exact one_pos
  | some i =>
    have e : ev s [((some i, []) : Nm I)] = s i := by simp [ev, term, val]
    have gi := g.1 i (over_supp [((some i, []) : Nm I)] List.mem_cons_self i rfl)
    rw [e] at n1 ⊢
    have n1' := n1
    rw [← gi.1] at n1'
    obtain ⟨c, hc, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero gi.limit).mp n1'
    have p := isPrincipal_add_omega0_opow (s i : Ordinal.{u})
    rw [gi.1] at p
    have wj : W j < (s i : Ordinal.{u}) :=
      lt_of_lt_of_le (by rw [W, ← opow_natCast]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 j))
        (omega_lt_good h gi)
    refine (mul_le_mul_left l.le _).trans_lt ?_
    rw [← opow_add]
    conv_rhs => rw [← gi.1]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (p hc wj)

/-- **The closed points are 0, 1 and the seeds.** -/
theorem closed_iff (p : (plus r h).Iter I) :
    Closed r h p ↔ p = pt r h [] ∨ p = pt r h [(none, [])] ∨ ∃ i, p = (plus r h).seed i := by
  constructor
  · intro c
    rcases closed_cases r h c with e | ⟨_ | i, e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨i, by rw [e, pt_seed]⟩)
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact closed_zero r h
    · exact closed_base r h none
    · rw [← pt_seed]; exact closed_base r h (some i)

/-! ### Recovery -/

/-- Equal points have equal values at some fine sample. -/
theorem sample_eq (L L' : Tm I) (F : Finset I) (e : pt r h L = pt r h L') :
    ∃ s : I → Pt θ, Fine h F s ∧ ev s L = ev s L' := by
  obtain ⟨s, g, m⟩ := (plus r h).ae_ne (AE.inter (ae_fine r h F)
    (((plus r h).el_eq (hf := evPt_mem r h L) (hg := evPt_mem r h L')).mp e))
  exact ⟨s, g, congrArg Subtype.val m⟩

/-- The conditions of the recovery theorem: g keeps sums, the maps `imul j`, 1 and closed points. -/
structure Keeps (g : (plus r h).Iter I → (plus r h).Iter J) : Prop where
  add : ∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)
  mul : ∀ j p, g (imul r h j p) = imul r h j (g p)
  one : g (pt r h [(none, [])]) = pt r h [(none, [])]
  closed : ∀ p, Closed r h p → Closed r h (g p)

theorem term_seed (s : I → Pt θ) (i : I) : term s (some i, []) = s i := by simp [term, val]

theorem ext_keeps {σ : I → J} (hσ : StrictMono σ) : Keeps r h ((plus r h).ext hσ) where
  add p q := by
    obtain ⟨L, rfl⟩ := all_named r h p
    obtain ⟨L', rfl⟩ := all_named r h q
    rw [iadd_pt, ext_name, ext_name, ext_name, iadd_pt, List.map_append]
  mul j p := by
    obtain ⟨L, rfl⟩ := all_named r h p
    have e := (plus r h).ext_el hσ ((plus r h).comp_names (mulFn_step r h j (pow_lt h j))
      (fun _ => (plus r h).nm (pt r h L)) fun _ => (plus r h).nm_mem _)
    refine Eq.trans e (((plus r h).el_eq).mpr ?_)
    have m := (plus r h).nm_el ((plus r h).names_map hσ ((plus r h).nm_mem (pt r h L)))
    refine AE.mono m fun s m => ?_
    have m : (plus r h).nm ((plus r h).ext hσ (pt r h L)) s = (plus r h).nm (pt r h L) (s ∘ σ) := m
    rw [mem_setOf_eq]
    exact congrArg (mulPt h (pow_lt h j)) m.symm
  one := ext_name r h hσ _
  closed p c := by
    rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · rw [ext_name]; exact closed_zero r h
    · rw [ext_name]; exact closed_base r h (o.map σ)

/-- **Recovery**: a map between iterates is a shift of the seeds iff it keeps sums, the maps x ↦ x·ω^(ω^j), 1 and the
closed points. -/
theorem recover_plus (g : (plus r h).Iter I → (plus r h).Iter J) :
    Keeps r h g ↔ ∃ (σ : I → J) (hσ : StrictMono σ), g = (plus r h).ext hσ := by
  constructor
  swap
  · rintro ⟨σ, hσ, rfl⟩; exact ext_keeps r h hσ
  intro K
  have z : g (pt r h []) = pt r h [] := by
    have e := K.add (pt r h []) (pt r h [])
    rw [iadd_pt, List.nil_append] at e
    obtain ⟨L, hL⟩ := all_named r h (g (pt r h []))
    rw [← hL, iadd_pt] at e
    rw [← hL]
    refine ((plus r h).el_eq (hf := evPt_mem r h _) (hg := evPt_mem r h _)).mpr ?_
    refine AE.mono (((plus r h).el_eq (hf := evPt_mem r h _) (hg := evPt_mem r h _)).mp e) fun s m => Subtype.ext ?_
    have m : ev s L = ev s (L ++ L) := congrArg Subtype.val m
    rw [ev_append] at m
    exact (add_eq_left.mp m.symm)
  have sd (i : I) : ∃ j, g (pt r h [(some i, [])]) = pt r h [(some j, [])] := by
    have ab : iadd r h (pt r h [(none, [])]) (pt r h [((some i, []) : Nm I)]) = pt r h [(some i, [])] := by
      rw [iadd_pt]
      refine ((plus r h).el_eq (hf := evPt_mem r h _) (hg := evPt_mem r h _)).mpr ?_
      refine AE.mono (ae_fine r h {i}) fun s m => Subtype.ext ?_
      have gi := m.1 i (Finset.mem_singleton_self i)
      change term s (none, []) + (term s (some i, []) + 0) = term s (some i, []) + 0
      rw [add_zero, term_seed]
      have : (term s ((none, []) : Nm I)) < ω ^ (s i : Ordinal.{u}) := by
        rw [gi.1]
        exact (by simpa [term, val] using one_lt_omega0.trans_le (omega0_le_of_isSuccLimit gi.limit))
      exact pw_absorb this gi.1.le
    have e := K.add (pt r h [(none, [])]) (pt r h [(some i, [])])
    rw [ab, K.one] at e
    rcases closed_cases r h (K.closed _ (closed_base r h (some i))) with c | ⟨_ | j, c⟩
    · rw [c, iadd_pt] at e
      obtain ⟨s, -, e⟩ := sample_eq r h _ _ ∅ e
      simp [ev, term, val] at e
    · rw [c, iadd_pt] at e
      obtain ⟨s, -, e⟩ := sample_eq r h _ _ ∅ e
      have e : term s ((none, []) : Nm J) + 0 = term s (none, []) + (term s (none, []) + 0) := e
      have := add_left_cancel e
      simp [term, val] at this
    · exact ⟨j, c⟩
  choose σ hσ using sd
  have mono : StrictMono σ := fun i j l => by
    have ab : iadd r h (pt r h [((some i, []) : Nm I)]) (pt r h [(some j, [])]) = pt r h [(some j, [])] := by
      rw [iadd_pt]
      refine ((plus r h).el_eq (hf := evPt_mem r h _) (hg := evPt_mem r h _)).mpr ?_
      refine AE.mono (ae_fine r h {i, j}) fun s m => Subtype.ext ?_
      have gj := m.1 j (by simp)
      change term s (some i, []) + (term s (some j, []) + 0) = term s (some j, []) + 0
      rw [add_zero, term_seed, term_seed]
      exact pw_absorb (by rw [gj.1]; exact m.2 i (by simp) j (by simp) l) gj.1.le
    have e := K.add (pt r h [(some i, [])]) (pt r h [(some j, [])])
    rw [ab, hσ, hσ, iadd_pt] at e
    obtain ⟨s, m, e⟩ := sample_eq r h _ _ {σ i, σ j} e
    have e : term s (some (σ j), []) + 0 = term s (some (σ i), []) + (term s (some (σ j), []) + 0) := e
    rw [add_zero, term_seed, term_seed] at e
    refine not_le.mp fun le => ?_
    have le : (s (σ j) : Ordinal.{u}) ≤ s (σ i) := by
      rcases le.eq_or_lt with c | c
      · rw [c]
      · exact (Subtype.coe_lt_coe.mpr (m.2 _ (by simp) _ (by simp) c)).le
    have p := (m.1 (σ j) (by simp)).limit.bot_lt
    exact absurd ((add_lt_add_iff_left (s (σ i) : Ordinal.{u})).mpr p) (not_lt.mpr (by
      rw [bot_eq_zero, add_zero, ← e]; exact le))
  have tm (o : Option I) (l : List ℕ) : g (pt r h [(o, l)]) = pt r h [(o.map σ, l)] := by
    induction l using List.reverseRecOn with
    | nil => cases o with
      | none => exact K.one
      | some i => exact hσ i
    | append_singleton l j ih => rw [← imul_pt, K.mul, ih, imul_pt]
  have all (L : Tm I) : g (pt r h L) = pt r h (L.map (ren σ)) := by
    induction L with
    | nil => exact z
    | cons t L ih =>
      rw [show t :: L = [t] ++ L from rfl, ← iadd_pt, K.add, ih, tm, iadd_pt]
      rfl
  refine ⟨σ, mono, funext fun p => ?_⟩
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [all, ext_name]

/-! ### None of the conditions can be left out -/

/-- A map of terms that keeps their comparison keeps the order of the points. -/
theorem keep {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (L L' : Tm I) :
    pt r h (L.map τ) < pt r h (L'.map τ) ↔ pt r h L < pt r h L' := by
  let A := (L ++ L') ++ (L ++ L').map nf
  let F := supp (A.map τ)
  have ovr {a : Nm I} (ha : a ∈ A) : Over F (τ a) := over_supp _ (List.mem_map_of_mem ha)
  have key (s : J → Pt θ) (g : Fine h F s) : ev s (L.map τ) < ev s (L'.map τ) ↔ cmp L L' = true := by
    have R : Right (nlt (I := I)) (fun a => ex s (τ a)) (fun a => Over F (τ a)) := fun a b ha hb => by
      rw [← hτ]; exact ex_right h g _ _ ha hb
    have sm_map (N : Tm I) : sm (ex s) (N.map τ) = sm (fun a => ex s (τ a)) N := by
      induction N with
      | nil => rfl
      | cons a N ih => rw [List.map_cons, sm, sm, ih]
    -- the value of a term and of its normal form agree, also after τ
    obtain ⟨s', g'⟩ := fine_nonempty r h (supp (I := I) A)
    have hn : ∀ t ∈ L ++ L', ex s (τ (nf t)) = ex s (τ t) := fun t ht => by
      have m1 : t ∈ A := List.mem_append_left _ ht
      have m2 : nf t ∈ A := List.mem_append_right _ (List.mem_map_of_mem ht)
      have R' := ex_right h g'
      have o1 := over_supp A m1
      have o2 := over_supp A m2
      have e := ex_nf s' t
      exact le_antisymm ((R.false (ovr m1) (ovr m2)).mp ((R'.false o1 o2).mpr e.le))
        ((R.false (ovr m2) (ovr m1)).mp ((R'.false o2 o1).mpr e.ge))
    have nr : ∀ N : Tm I, (∀ t ∈ N, t ∈ L ++ L') → (∀ t ∈ nrm N, Over F (τ t)) ∧ Down nlt (nrm N) ∧
        sm (fun a => ex s (τ a)) (nrm N) = sm (fun a => ex s (τ a)) N := by
      intro N
      induction N with
      | nil => exact fun _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl⟩
      | cons t N ih =>
        intro H
        obtain ⟨h1, h2, h3⟩ := ih fun x hx => H x (by simp [hx])
        have ht : Over F (τ (nf t)) := ovr (List.mem_append_right _ (List.mem_map_of_mem (H t (by simp))))
        refine ⟨fun x hx => ?_, down_put R ht h1 h2, ?_⟩
        · rcases put_mem hx with rfl | hx
          exacts [ht, h1 x hx]
        · change sm _ (put nlt (nf t) (nrm N)) = _
          rw [sm_put R ht h1, h3, hn t (H t (by simp))]
          rfl
    obtain ⟨a1, a2, a3⟩ := nr L fun t ht => List.mem_append_left _ ht
    obtain ⟨b1, b2, b3⟩ := nr L' fun t ht => List.mem_append_right _ ht
    have o (N : Tm I) (hN : ∀ t ∈ N, t ∈ L ++ L') : ∀ t ∈ N.map τ, Over F t := fun t ht => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact ovr (List.mem_append_left _ (hN a ha))
    rw [ev_sm h g (o L fun t ht => List.mem_append_left _ ht), ev_sm h g (o L' fun t ht => List.mem_append_right _ ht),
      sm_map, sm_map, ← a3, ← b3]
    exact (ltG_iff R a1 b1 a2 b2).symm
  have G := ae_fine r h F
  rw [← cmp_iff r h L L']
  refine ((plus r h).el_lt (hf := evPt_mem r h _) (hg := evPt_mem r h _)).trans ⟨fun m => ?_, fun c => ?_⟩
  · obtain ⟨s, g, l⟩ := (plus r h).ae_ne (AE.inter G m)
    exact (key s g).mp l
  · exact AE.mono G fun s g => (key s g).mpr c

/-- The map of the points given by a map of the terms. -/
noncomputable def tmap (τ : Nm I → Nm J) (p : (plus r h).Iter I) : (plus r h).Iter J :=
  pt r h ((all_named r h p).choose.map τ)

theorem tmap_pt {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (L : Tm I) :
    tmap r h τ (pt r h L) = pt r h (L.map τ) := by
  have e := (all_named r h (pt r h L)).choose_spec
  refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
  · exact absurd ((keep r h hτ _ _).mp l) (by rw [e]; exact lt_irrefl _)
  · exact absurd ((keep r h hτ _ _).mp l) (by rw [e]; exact lt_irrefl _)

theorem tmap_strict {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) : StrictMono (tmap r h τ) := by
  intro p q l
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨L', rfl⟩ := all_named r h q
  rw [tmap_pt r h hτ, tmap_pt r h hτ]
  exact (keep r h hτ L L').mpr l

theorem tmap_add {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (p q : (plus r h).Iter I) :
    tmap r h τ (iadd r h p q) = iadd r h (tmap r h τ p) (tmap r h τ q) := by
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨L', rfl⟩ := all_named r h q
  rw [iadd_pt, tmap_pt r h hτ, tmap_pt r h hτ, tmap_pt r h hτ, iadd_pt, List.map_append]

theorem imul_nil (j : ℕ) : imul r h j (pt r h ([] : Tm I)) = pt r h [] := by
  refine eq_of_ev r h (AE.mono (AE.inter (imul_ev r h j []) (nm_ev r h [])) fun s m => ?_)
  have m1 : ((plus r h).nm (imul r h j (pt r h [])) s : Ordinal.{u}) = 0 * ω ^ W j := m.1
  have m2 : ((plus r h).nm (pt r h []) s : Ordinal.{u}) = 0 := m.2
  rw [mem_setOf_eq, m1, m2, zero_mul]

/-- The product of a name in normal form with ω^(ω^j) is the product of its first term. -/
theorem imul_head (j : ℕ) (o : Option I) (l : List ℕ) (N : Tm I) (d : Down nlt ((o, l) :: N)) :
    imul r h j (pt r h ((o, l) :: N)) = pt r h [(o, l ++ [j])] := by
  rw [← imul_pt]
  set L := (o, l) :: N
  have hO : ∀ t ∈ L, Over (supp L) t := fun t ht => over_supp L ht
  refine eq_of_ev r h (AE.mono (AE.inter (ae_fine r h (supp L)) (AE.inter (imul_ev r h j L) (imul_ev r h j [(o, l)]))) fun s m => ?_)
  have g : Fine h (supp L) s := m.1
  have m1 : ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j := m.2.1
  have m2 : ((plus r h).nm (imul r h j (pt r h [(o, l)])) s : Ordinal.{u}) = ev s [(o, l)] * ω ^ W j := m.2.2
  have hb : ∀ t ∈ ([(o, l)] : Tm I), Over (supp L) t := fun t ht => hO t (by
    rw [List.mem_singleton.mp ht]; exact List.mem_cons_self)
  rw [mem_setOf_eq, m1, m2, ev_sm h g hO, ev_sm h g hb]
  have R := ex_right h g
  set a := ex s (o, l)
  have e1 : sm (ex s) [(o, l)] = ω ^ a := add_zero _
  rw [e1]
  refine le_antisymm ?_ (mul_le_mul_left (le_self_add : ω ^ a ≤ sm (ex s) L) _)
  -- the sum lies below ω^(a+1), so below ω^a·n for some n
  have lt : sm (ex s) L < ω ^ (a + 1) := sm_lt R fun x hx => Order.lt_add_one_iff.mpr (by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (R.false (hO _ List.mem_cons_self) (hO x hx)).mp ((List.pairwise_cons.mp d).1 x hx'))
  rw [← Order.succ_eq_add_one, opow_succ] at lt
  obtain ⟨n', hn, l2⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp lt
  obtain ⟨n, rfl⟩ := lt_omega0.mp hn
  refine (mul_le_mul_left l2.le _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  obtain ⟨b, hb⟩ : ∃ b, W.{u} j = 1 + b := ⟨W j - 1, (Ordinal.add_sub_cancel_of_le
    (Order.one_le_iff_pos.mpr (W_pos j))).symm⟩
  rw [hb, opow_add, opow_one, ← mul_assoc]
  exact mul_le_mul_left (Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0 |>.mpr fun d hd => by
    obtain ⟨k, rfl⟩ := lt_omega0.mp hd
    exact_mod_cast (natCast_lt_omega0 _).le) _

/-- A map of terms that keeps the comparison and works on the seed only keeps the maps `imul j`. -/
theorem tmap_mul {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b)
    (happ : ∀ o l j, τ (o, l ++ [j]) = ((τ (o, l)).1, (τ (o, l)).2 ++ [j])) (j : ℕ) (p : (plus r h).Iter I) :
    tmap r h τ (imul r h j p) = imul r h j (tmap r h τ p) := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm]
  have d := ((nrm_iff _).mp (nrm_idem L)).2
  generalize nrm L = N at d ⊢
  cases N with
  | nil => rw [imul_nil, tmap_pt r h hτ, List.map_nil, imul_nil]
  | cons t N =>
    obtain ⟨o, l⟩ := t
    have d' : Down nlt (((o, l) :: N).map τ) := by
      refine List.pairwise_map.mpr (d.imp fun {a b} hab => ?_)
      rw [hτ]; exact hab
    rw [imul_head r h j o l N d, tmap_pt r h hτ, tmap_pt r h hτ, List.map_cons, List.map_nil, happ]
    rw [List.map_cons] at d' ⊢
    exact (imul_head r h j _ _ _ d').symm

theorem ltL_eq {a b c d : List ℕ} (H : val.{0} a < val b ↔ val.{0} c < val d) :
    MainMeasCalc.ltL (norm a) (norm b) = MainMeasCalc.ltL (norm c) (norm d) := by
  rw [Bool.eq_iff_iff, ltL_iff.{0} (norm_dec a) (norm_dec b), ltL_iff.{0} (norm_dec c) (norm_dec d), val_norm, val_norm,
    val_norm, val_norm, H]

/-- The exponent δ goes to ω·δ. -/
def raise (t : Nm I) : Nm I := (t.1, t.2.map (· + 1))

theorem val_raise : ∀ l : List ℕ, val.{u} (l.map (· + 1)) = ω * val l
  | [] => (mul_zero _).symm
  | k :: l => by rw [List.map_cons, val, val, val_raise l, mul_add, W, W, pow_succ']

theorem raise_nlt (a b : Nm I) : nlt (raise a) (raise b) = nlt a b := by
  have H (l l' : List ℕ) := ltL_eq (a := l.map (· + 1)) (b := l'.map (· + 1)) (c := l) (d := l') (by
    rw [val_raise, val_raise, mul_lt_mul_iff_right₀ omega0_pos])
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [raise, nlt, H]

/-- **Order, sums, 1 and all seeds fixed do not give a shift.** -/
theorem raise_map (I : Type v) [LinearOrder I] : ∃ g : (plus r h).Iter I → (plus r h).Iter I, StrictMono g ∧
    (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧ g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    (∀ i, g ((plus r h).seed i) = (plus r h).seed i) ∧ (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (raise_nlt (I := I))
  refine ⟨tmap r h raise, tmap_strict r h raise_nlt, tmap_add r h raise_nlt, T _, fun i => ?_, fun p c => ?_, ?_⟩
  · rw [← pt_seed, T]; rfl
  · rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · rw [T]; exact c
    · rw [T]; exact c
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [0])])
    rw [T, ext_name] at e
    obtain ⟨s, -, e⟩ := sample_eq r h _ _ ∅ e
    have e : (ω : Ordinal.{u}) ^ (ω ^ 1 + 0 : Ordinal.{u}) + 0 = ω ^ (ω ^ 0 + 0 : Ordinal.{u}) + 0 := e
    simp only [add_zero, pow_one, pow_zero] at e
    exact absurd ((opow_right_inj one_lt_omega0).mp e) one_lt_omega0.ne'

/-- Seed i goes to seed i times ω. -/
def later (t : Nm I) : Nm I := (t.1, if t.1.isSome then 0 :: t.2 else t.2)

theorem later_nlt (a b : Nm I) : nlt (later a) (later b) = nlt a b := by
  have H (l l' : List ℕ) := ltL_eq (a := 0 :: l) (b := 0 :: l') (c := l) (d := l') (by
    rw [val, val, add_lt_add_iff_left])
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [later, nlt, H]

/-- **Order, sums, the maps `imul j` and 1 do not give a shift.** -/
theorem later_map (I : Type v) [LinearOrder I] [Nonempty I] : ∃ g : (plus r h).Iter I → (plus r h).Iter I, StrictMono g ∧
    (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧ (∀ j p, g (imul r h j p) = imul r h j (g p)) ∧
    g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (later_nlt (I := I))
  refine ⟨tmap r h later, tmap_strict r h later_nlt, tmap_add r h later_nlt, tmap_mul r h later_nlt ?_, T _, ?_⟩
  · rintro (_ | i) l j <;> simp [later]
  · intro σ hσ e
    let i : I := Classical.arbitrary I
    have e := congrFun e (pt r h [(some i, [])])
    rw [T, ext_name] at e
    refine mul_not_plain r h i [(some (σ i), [])] ?_ e.symm
    intro t ht _
    rw [List.mem_singleton.mp ht]

/-- 1 goes to a new first seed. -/
def bottom : Nm I → Nm (WithBot I)
  | (none, l) => (some ⊥, l)
  | (some i, l) => (some (i : WithBot I), l)

theorem bottom_nlt (a b : Nm I) : nlt (bottom a) (bottom b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [bottom, nlt]

/-- **Order, sums, the maps `imul j` and closed points do not give a shift.** The map goes into the iterate with a new
first index; it sends 1 to the new seed. -/
theorem bottom_map (I : Type v) [LinearOrder I] : ∃ g : (plus r h).Iter I → (plus r h).Iter (WithBot I), StrictMono g ∧
    (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧ (∀ j p, g (imul r h j p) = imul r h j (g p)) ∧
    (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → WithBot I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (bottom_nlt (I := I))
  refine ⟨tmap r h bottom, tmap_strict r h bottom_nlt, tmap_add r h bottom_nlt, tmap_mul r h bottom_nlt ?_, fun p c => ?_, ?_⟩
  · rintro (_ | i) l j <;> rfl
  · rcases closed_cases r h c with rfl | ⟨_ | i, rfl⟩
    · rw [T]; exact closed_zero r h
    · rw [T]; exact closed_base r h (some ⊥)
    · rw [T]; exact closed_base r h (some (i : WithBot I))
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [])])
    rw [T, ext_name] at e
    obtain ⟨s, m, e⟩ := sample_eq r h _ _ {⊥} e
    have e : term s (some (⊥ : WithBot I), []) + 0 = term s ((none, []) : Nm (WithBot I)) + 0 := e
    rw [add_zero, add_zero, term_seed] at e
    have g := (m.1 ⊥ (Finset.mem_singleton_self _)).limit
    rw [e] at g
    have e1 : term s ((none, []) : Nm (WithBot I)) = 1 := by simp [term, val]
    rw [e1] at g
    exact absurd (omega0_le_of_isSuccLimit g) (not_le.mpr one_lt_omega0)

end LogicUnity.CrossRepo.MainMeasSum
