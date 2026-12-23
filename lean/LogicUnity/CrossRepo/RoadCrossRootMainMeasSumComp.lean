import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumName
import Mathlib.Computability.Primrec.List

/-!
# Normal form and comparison of the names with addition

* `nrm`: every term is put in the normal form of `RoadCrossRootMainMeasCalcName`, and terms before a larger one
  are dropped. `pt_eq_iff`: two names have the same point iff their normal forms are equal. `nrm_iff`: a name is
  normal iff its terms are normal and do not increase.
* `cmp`: the comparison from the left. `cmp_iff`: it is right in every iterate, for every θ and every linear order.
* `nrm_primrec`, `cmp_primrec`: both are primitive recursive if the order of the indices is.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl val_norm norm norm_dec norm_of_dec ltL_iff val_inj Nm nf nf_idem nlt nlt_primrec nf_primrec)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Lists over a compared type -/

section Lists
variable {A : Type v} (lt : A → A → Bool)

/-- Put a term before a list, unless a larger one follows. -/
def put (a : A) (L : List A) : List A :=
  List.casesOn (motive := fun _ => List A) L [a] fun b L' => if lt a b then b :: L' else a :: b :: L'

/-- One step of the comparison. -/
def step (st : List A × Option Bool) (b : A) : List A × Option Bool :=
  Option.casesOn (motive := fun _ => List A × Option Bool) st.2
    (List.casesOn (motive := fun _ => List A × Option Bool) st.1 ([], some true)
      fun a L => if lt a b then (L, some true) else if lt b a then (L, some false) else (L, none))
    fun x => (st.1, some x)

/-- The comparison from the left. -/
def ltG (L L' : List A) : Bool := decide ((L'.foldl (step lt) (L, none)).2 = some true)

theorem foldl_some (x : Bool) : ∀ L' L : List A, (L'.foldl (step lt) (L, some x)).2 = some x
  | [], _ => rfl
  | _ :: L', L => foldl_some x L' L

theorem ltG_nil (L : List A) : ltG lt L [] = false := rfl

theorem ltG_nil_cons (b : A) (L' : List A) : ltG lt [] (b :: L') = true :=
  decide_eq_true (foldl_some lt true L' [] : (List.foldl (step lt) ([], none) (b :: L')).2 = some true)

theorem ltG_cons (a b : A) (L L' : List A) : ltG lt (a :: L) (b :: L') = true ↔
    lt a b = true ∨ (lt a b = false ∧ lt b a = false ∧ ltG lt L L' = true) := by
  have e : List.foldl (step lt) (a :: L, none) (b :: L') =
      List.foldl (step lt) (if lt a b then (L, some true) else if lt b a then (L, some false) else (L, none)) L' := rfl
  unfold ltG
  rw [e]
  cases h1 : lt a b
  · cases h2 : lt b a
    · simp
    · simp [foldl_some]
  · simp [foldl_some]

/-- The sum of the powers. -/
noncomputable def sm (φ : A → Ordinal.{u}) : List A → Ordinal.{u}
  | [] => 0
  | a :: L => ω ^ φ a + sm φ L

variable {lt} {φ : A → Ordinal.{u}}

/-- lt decides the order of the values of the terms in P. -/
def Right (lt : A → A → Bool) (φ : A → Ordinal.{u}) (P : A → Prop) : Prop :=
  ∀ a b, P a → P b → (lt a b = true ↔ φ a < φ b)

/-- The terms do not increase. -/
def Down (lt : A → A → Bool) (L : List A) : Prop := L.Pairwise fun a b => lt a b = false

variable {P : A → Prop} (R : Right lt φ P)
include R

theorem Right.false {a b : A} (ha : P a) (hb : P b) : lt a b = false ↔ φ b ≤ φ a := by
  rw [← not_lt, ← R a b ha hb, Bool.not_eq_true]

theorem sm_put {a : A} {L : List A} (ha : P a) (hL : ∀ b ∈ L, P b) : sm φ (put lt a L) = ω ^ φ a + sm φ L := by
  cases L with
  | nil => rfl
  | cons b L =>
    simp only [put]
    split
    · next c =>
      have l := (R a b ha (hL b (by simp))).mp c
      exact (pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr l) le_self_add).symm
    · rfl

theorem down_put {a : A} {L : List A} (ha : P a) (hL : ∀ b ∈ L, P b) (d : Down lt L) : Down lt (put lt a L) := by
  cases L with
  | nil => exact List.pairwise_singleton _ _
  | cons b L =>
    simp only [put]
    split
    · exact d
    · next c =>
      have c := (Bool.not_eq_true _).mp c
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, d⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact c
      · have h1 := (R.false ha (hL b (by simp))).mp c
        have h2 := (R.false (hL b (by simp)) (hL x hx)).mp ((List.pairwise_cons.mp d).1 x hx')
        exact (R.false ha (hL x hx)).mpr (h2.trans h1)

theorem sm_lt {k : Ordinal.{u}} : ∀ {L : List A}, (∀ a ∈ L, φ a < k) → sm φ L < ω ^ k
  | [], _ => pw_pos k
  | a :: L, h => isPrincipal_add_omega0_opow k ((opow_lt_opow_iff_right one_lt_omega0).mpr (h a (by simp)))
      (sm_lt fun b hb => h b (by simp [hb]))

/-- **The comparison of nonincreasing lists is the order of the sums.** -/
theorem ltG_iff : ∀ {L L' : List A}, (∀ a ∈ L, P a) → (∀ a ∈ L', P a) → Down lt L → Down lt L' →
    (ltG lt L L' = true ↔ sm φ L < sm φ L')
  | L, [], _, _, _, _ => by simp [ltG_nil, sm]
  | [], b :: L', _, _, _, _ => by
    simp only [ltG_nil_cons, true_iff]
    exact (pw_pos _).trans_le le_self_add
  | a :: L, b :: L', h, h', d, d' => by
    have pa := h a (by simp)
    have pb := h' b (by simp)
    have small {a b : A} {L L' : List A} (h : ∀ x ∈ a :: L, P x) (d : Down lt (a :: L)) (k : φ a < φ b) :
        sm φ (a :: L) < sm φ (b :: L') := by
      refine lt_of_lt_of_le (sm_lt R fun x hx => ?_) (le_self_add : ω ^ φ b ≤ _)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact k
      · exact ((R.false (h a (by simp)) (h x hx)).mp ((List.pairwise_cons.mp d).1 x hx')).trans_lt k
    rw [ltG_cons, R a b pa pb, R.false pa pb, R.false pb pa]
    rcases lt_trichotomy (φ a) (φ b) with k | k | k
    · exact iff_of_true (.inl k) (small h d k)
    · rw [sm, sm, k, add_lt_add_iff_left, ← ltG_iff (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx]))
        (List.pairwise_cons.mp d).2 (List.pairwise_cons.mp d').2]
      simp
    · refine iff_of_false ?_ (lt_asymm (small h' d' k))
      rintro (c | c)
      exacts [lt_asymm c k, absurd c.2.1 (not_le.mpr k)]

/-- Nonincreasing lists with the same sum have the same values. -/
theorem sm_inj : ∀ {L L' : List A}, (∀ a ∈ L, P a) → (∀ a ∈ L', P a) → Down lt L → Down lt L' →
    sm φ L = sm φ L' → L.map φ = L'.map φ
  | [], [], _, _, _, _, _ => rfl
  | [], b :: L', _, _, _, _, e => absurd e ((pw_pos (φ b)).trans_le le_self_add).ne
  | a :: L, [], _, _, _, _, e => absurd e.symm ((pw_pos (φ a)).trans_le le_self_add).ne
  | a :: L, b :: L', h, h', d, d', e => by
    have n1 := fun c => ((ltG_iff R h h' d d').mp c).ne e
    have n2 := fun c => ((ltG_iff R h' h d' d).mp c).ne e.symm
    rw [ltG_cons, R _ _ (h a (by simp)) (h' b (by simp))] at n1
    rw [ltG_cons, R _ _ (h' b (by simp)) (h a (by simp))] at n2
    have k : φ a = φ b := le_antisymm (not_lt.mp fun c => n2 (.inl c)) (not_lt.mp fun c => n1 (.inl c))
    rw [sm, sm, k] at e
    rw [List.map_cons, List.map_cons, k, sm_inj (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx]))
      (List.pairwise_cons.mp d).2 (List.pairwise_cons.mp d').2 (add_left_cancel e)]

end Lists

/-! ### Names -/

section
variable {I : Type v} [LinearOrder I]

/-- **The normal form.** -/
def nrm (L : Tm I) : Tm I := (L.map nf).foldr (put nlt) []

/-- **The comparison.** -/
def cmp (L L' : Tm I) : Bool := ltG nlt (nrm L) (nrm L')

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The exponent of a term at a sample. -/
noncomputable def ex (s : I → Pt θ) : Nm I → Ordinal.{u}
  | (none, l) => val l
  | (some i, l) => s i + val l

/-- A sample is good for a finite set of indices: the seeds are fixed points of ω^x and increase. -/
def Fine (h : ℵ₀ < θ) (F : Finset I) (s : I → Pt θ) : Prop :=
  (∀ i ∈ F, Gd h 0 (s i)) ∧ ∀ i ∈ F, ∀ j ∈ F, i < j → s i < s j

theorem ae_fine (F : Finset I) : (plus r h).ae {s : I → Pt θ | Fine h F s} := by
  have all {κ : Type v} (G : Finset κ) (T : κ → Set (I → Pt θ)) (H : ∀ c ∈ G, (plus r h).ae (T c)) :
      (plus r h).ae {s | ∀ c ∈ G, s ∈ T c} := (Filter.biInter_finset_mem (f := (plus r h).prod I) G).mpr H |> fun m => by
    refine AE.mono (show (plus r h).ae _ from m) fun s hs c hc => ?_
    exact mem_iInter₂.mp hs c hc
  refine AE.inter (all F _ fun i _ => AE.mono (ae_good r h 0 (a := Fin.elim0) (i := i) fun j => j.elim0) fun s m => m.1) ?_
  refine all F (fun i => {s | ∀ j ∈ F, i < j → s i < s j}) fun i _ => all F (fun j => {s | i < j → s i < s j}) fun j _ => ?_
  by_cases l : i < j
  · exact AE.mono ((plus r h).ae_index l) fun s m _ => m
  · exact AE.mono (ae_univ _) fun s _ c => absurd c l

/-- The index of a term lies in F. -/
def Over (F : Finset I) (t : Nm I) : Prop := ∀ i, t.1 = some i → i ∈ F

/-- The indices of a name. -/
def supp (L : Tm I) : Finset I := (L.filterMap Prod.fst).toFinset

theorem over_supp (L : Tm I) {t : Nm I} (ht : t ∈ L) : Over (supp L) t := fun i hi => by
  rw [supp, List.mem_toFinset, List.mem_filterMap]
  exact ⟨t, ht, hi⟩

theorem omega_lt_good {k : ℕ} {x : Pt θ} (g : Gd h k x) : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ x := by
  have l := g.limit
  have : ω ≤ (x : Ordinal.{u}) := omega0_le_of_isSuccLimit l
  exact (opow_le_opow_right omega0_pos this).trans g.1.le

/-- The comparison of terms is right at a good sample. -/
theorem ex_right {F : Finset I} {s : I → Pt θ} (g : Fine h F s) : Right (nlt (I := I)) (ex s) (Over F) := by
  have key (l l' : List ℕ) : MainMeasCalc.ltL (norm l) (norm l') = true ↔ val.{u} l < val l' := by
    rw [ltL_iff (norm_dec l) (norm_dec l'), val_norm, val_norm]
  have big {i j : I} (hi : i ∈ F) (hj : j ∈ F) (l : i < j) (c c' : List ℕ) :
      (s i : Ordinal.{u}) + val c < s j + val c' := by
    refine lt_of_lt_of_le ?_ le_self_add
    have p := isPrincipal_add_omega0_opow (s j : Ordinal.{u})
    rw [(g.1 j hj).1] at p
    exact p (g.2 i hi j hj l) ((val_dl c).trans_le (omega_lt_good h (g.1 j hj)))
  rintro ⟨_ | i, l⟩ ⟨_ | j, l'⟩ hi hj
  · exact key l l'
  · have hj := hj j rfl
    exact iff_of_true rfl ((val_dl l).trans_le ((omega_lt_good h (g.1 j hj)).trans le_self_add))
  · have hi := hi i rfl
    exact iff_of_false (by simp [nlt])
      (not_lt.mpr (((val_dl l').trans_le (omega_lt_good h (g.1 i hi))).le.trans le_self_add))
  · have hi := hi i rfl
    have hj := hj j rfl
    simp only [nlt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ex, key]
    rcases lt_trichotomy i j with c | rfl | c
    · exact iff_of_true (.inl c) (big hi hj c _ _)
    · simp
    · refine iff_of_false ?_ (lt_asymm (big hj hi c _ _))
      rintro (d | d)
      exacts [lt_asymm c d, c.ne' d.1]

theorem ex_nf (s : I → Pt θ) (t : Nm I) : ex s (nf t) = ex s t := by
  obtain ⟨_ | i, l⟩ := t
  · exact val_norm l
  · exact congrArg (fun x => (s i : Ordinal.{u}) + x) (val_norm l)

theorem over_nf {F : Finset I} {t : Nm I} (ht : Over F t) : Over F (nf t) := ht

/-- At a good sample the value of a name is the sum of the powers. -/
theorem ev_sm {F : Finset I} {s : I → Pt θ} (g : Fine h F s) : ∀ {L : Tm I}, (∀ t ∈ L, Over F t) → ev s L = sm (ex s) L
  | [], _ => rfl
  | t :: L, H => by
    rw [ev, sm, ev_sm g fun t ht => H t (by simp [ht])]
    congr 1
    obtain ⟨_ | i, l⟩ := t
    · rfl
    · have := (g.1 i (H (some i, l) List.mem_cons_self i rfl)).1
      change (s i : Ordinal.{u}) * _ = ω ^ ((s i : Ordinal.{u}) + val l)
      rw [opow_add, this]

theorem put_mem {t x : Nm I} {L : Tm I} (h : x ∈ put nlt t L) : x = t ∨ x ∈ L := by
  cases L with
  | nil => exact .inl (List.mem_singleton.mp h)
  | cons b L =>
    simp only [put] at h
    split at h
    · exact .inr h
    · exact List.mem_cons.mp h

/-- The terms of the normal form are normal forms of terms. -/
theorem nrm_mem : ∀ {L : Tm I} {x : Nm I}, x ∈ nrm L → ∃ t ∈ L, x = nf t
  | [], x, hx => absurd hx (List.not_mem_nil)
  | t :: L, x, hx => by
    rcases put_mem hx with rfl | hx
    · exact ⟨t, by simp, rfl⟩
    · obtain ⟨t', h', e⟩ := nrm_mem (L := L) hx
      exact ⟨t', by simp [h'], e⟩

/-- The normal form keeps the sum, for any exponents φ whose order nlt decides. -/
theorem nrm_gen {φ : Nm I → Ordinal.{u}} {P : Nm I → Prop} (R : Right (nlt (I := I)) φ P) (hn : ∀ t, φ (nf t) = φ t) :
    ∀ {L : Tm I}, (∀ t ∈ L, P (nf t)) → (∀ t ∈ nrm L, P t) ∧ Down nlt (nrm L) ∧ sm φ (nrm L) = sm φ L
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl⟩
  | t :: L, H => by
    obtain ⟨h1, h2, h3⟩ := nrm_gen R hn (L := L) fun t ht => H t (by simp [ht])
    have ht : P (nf t) := H t (by simp)
    refine ⟨fun x hx => ?_, down_put R ht h1 h2, ?_⟩
    · rcases put_mem hx with rfl | hx
      exacts [ht, h1 x hx]
    · change sm φ (put nlt (nf t) (nrm L)) = _
      rw [sm_put R ht h1, h3, hn]
      rfl

theorem nrm_spec {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {L : Tm I} (H : ∀ t ∈ L, Over F t) :
    (∀ t ∈ nrm L, Over F t) ∧ Down nlt (nrm L) ∧ sm (ex s) (nrm L) = sm (ex s) L :=
  nrm_gen (ex_right h g) (ex_nf s) fun t ht => over_nf (H t ht)

theorem fine_nonempty (r : θ.IsRegular) (h : ℵ₀ < θ) (F : Finset I) : ∃ s : I → Pt θ, Fine h F s :=
  (plus r h).ae_ne (ae_fine r h F)

theorem over_left (L L' : Tm I) : ∀ t ∈ L, Over (supp L ∪ supp L') t := fun _ ht i hi =>
  Finset.mem_union_left _ (over_supp L ht i hi)
theorem over_right (L L' : Tm I) : ∀ t ∈ L', Over (supp L ∪ supp L') t := fun _ ht i hi =>
  Finset.mem_union_right _ (over_supp L' ht i hi)

theorem cmp_fine {L L' : Tm I} {s : I → Pt θ} (g : Fine h (supp L ∪ supp L') s) :
    cmp L L' = true ↔ ev s L < ev s L' := by
  obtain ⟨a1, a2, a3⟩ := nrm_spec h g (over_left L L')
  obtain ⟨b1, b2, b3⟩ := nrm_spec h g (over_right L L')
  rw [cmp, ltG_iff (ex_right h g) a1 b1 a2 b2, a3, b3, ← ev_sm h g (over_left L L'), ← ev_sm h g (over_right L L')]

/-- **The comparison is right in every iterate**, for every regular uncountable θ and every linear order of the
indices. -/
theorem cmp_iff (L L' : Tm I) : cmp L L' = true ↔ pt r h L < pt r h L' := by
  rw [pt, pt, (plus r h).el_lt (hf := evPt_mem r h L) (hg := evPt_mem r h L')]
  have G := ae_fine r h (supp L ∪ supp L')
  constructor
  · intro c
    exact AE.mono G fun s g => (cmp_fine h g).mp c
  · intro m
    obtain ⟨s, g, l⟩ := (plus r h).ae_ne (AE.inter G m)
    exact (cmp_fine h g).mpr l

/-- Terms in normal form with the same exponent at a good sample are equal. -/
theorem ex_inj {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {t t' : Nm I} (ht : Over F t) (ht' : Over F t')
    (e : ex s (nf t) = ex s (nf t')) : nf t = nf t' := by
  have R := ex_right h g
  have n1 := (R.false (over_nf ht) (over_nf ht')).mpr e.ge
  have n2 := (R.false (over_nf ht') (over_nf ht)).mpr e.le
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · exact Prod.ext rfl (val_inj (norm_dec l) (norm_dec l') e)
  · simp [nf, nlt] at n1
  · simp [nf, nlt] at n2
  · have : i = j := by
      refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
      · simp [nf, nlt, c] at n2
      · simp [nf, nlt, c] at n1
    subst this
    exact Prod.ext rfl (val_inj (norm_dec l) (norm_dec l') (add_left_cancel e))

theorem map_inj_on {A B : Type*} (f : A → B) : ∀ {L L' : List A}, (∀ a ∈ L, ∀ b ∈ L', f a = f b → a = b) →
    L.map f = L'.map f → L = L'
  | [], [], _, _ => rfl
  | [], _ :: _, _, e => by simp at e
  | _ :: _, [], _, e => by simp at e
  | a :: L, b :: L', H, e => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at e
    rw [H a (by simp) b (by simp) e.1, map_inj_on f (fun x hx y hy => H x (by simp [hx]) y (by simp [hy])) e.2]

/-- **Canonical form**: two names have the same point iff their normal forms are equal. -/
theorem pt_eq_iff (L L' : Tm I) : pt r h L = pt r h L' ↔ nrm L = nrm L' := by
  constructor
  · intro e
    obtain ⟨s, g, e⟩ := (plus r h).ae_ne (AE.inter (ae_fine r h (supp L ∪ supp L'))
      (((plus r h).el_eq (hf := evPt_mem r h L) (hg := evPt_mem r h L')).mp e))
    have e : ev s L = ev s L' := congrArg Subtype.val e
    obtain ⟨a1, a2, a3⟩ := nrm_spec h g (over_left L L')
    obtain ⟨b1, b2, b3⟩ := nrm_spec h g (over_right L L')
    rw [ev_sm h g (over_left L L'), ev_sm h g (over_right L L'), ← a3, ← b3] at e
    refine map_inj_on (ex s) (fun x hx y hy exy => ?_) (sm_inj (ex_right h g) a1 b1 a2 b2 e)
    obtain ⟨t, ht, rfl⟩ := nrm_mem hx
    obtain ⟨t', ht', rfl⟩ := nrm_mem hy
    exact ex_inj h g (over_left L L' t ht) (over_right L L' t' ht') exy
  · intro e
    have n1 := (cmp_iff r h L L').not
    have n2 := (cmp_iff r h L' L).not
    have irr (N : Tm I) (M : Tm I) (e : nrm N = nrm M) : ¬ cmp N M = true := by
      rw [cmp_iff r h, ← cmp_iff r h, cmp, e]
      intro c
      have : cmp M M = true := c
      exact lt_irrefl _ ((cmp_iff r h M M).mp this)
    exact le_antisymm (not_lt.mp (n2.mp (irr _ _ e.symm))) (not_lt.mp (n1.mp (irr _ _ e)))

/-- **Recognition**: a name is normal iff its terms are normal and do not increase. -/
theorem nrm_iff : ∀ L : Tm I, nrm L = L ↔ (∀ t ∈ L, nf t = t) ∧ Down nlt L
  | [] => iff_of_true rfl ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | t :: L => by
    have len : ∀ L : Tm I, (nrm L).length ≤ L.length := by
      intro L
      induction L with
      | nil => exact le_rfl
      | cons t L ih =>
        change (put nlt (nf t) (nrm L)).length ≤ _
        cases e : nrm L with
        | nil => simp [put]
        | cons b M =>
          rw [e] at ih
          simp only [put]
          split <;> simp at ih ⊢ <;> omega
    constructor
    · intro e
      have e' : put nlt (nf t) (nrm L) = t :: L := e
      have r₁ := isRegular_aleph_one.{0}
      have h₁ := aleph0_lt_aleph_one.{0}
      obtain ⟨s, g⟩ := fine_nonempty r₁ h₁ (supp (t :: L))
      have sp := nrm_spec h₁ g fun x hx => over_supp (t :: L) hx
      rw [e] at sp
      refine ⟨fun x hx => ?_, sp.2.1⟩
      rw [← e] at hx
      obtain ⟨y, -, rfl⟩ := nrm_mem hx
      exact nf_idem y
    · rintro ⟨H, d⟩
      have ih := (nrm_iff L).mpr ⟨fun x hx => H x (by simp [hx]), (List.pairwise_cons.mp d).2⟩
      change put nlt (nf t) (nrm L) = t :: L
      rw [ih, H t (by simp)]
      cases L with
      | nil => rfl
      | cons b L => simp only [put, (List.pairwise_cons.mp d).1 b (by simp)]; rfl

theorem nrm_idem (L : Tm I) : nrm (nrm L) = nrm L := by
  have r₁ := isRegular_aleph_one.{0}
  have h₁ := aleph0_lt_aleph_one.{0}
  obtain ⟨s, g⟩ := fine_nonempty r₁ h₁ (supp L)
  exact (nrm_iff _).mpr ⟨fun x hx => by obtain ⟨y, -, rfl⟩ := nrm_mem hx; exact nf_idem y,
    (nrm_spec _ g fun x hx => over_supp L hx).2.1⟩

end

/-! ### The programs -/

section Prog
variable {A : Type v} [Primcodable A] {lt : A → A → Bool} (hl : Primrec₂ lt)
include hl

theorem put_primrec : Primrec₂ (put lt) := by
  have a : Primrec fun q : (A × List A) × (A × List A) => q.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun q : (A × List A) × (A × List A) => q.2.1 := Primrec.fst.comp Primrec.snd
  have t : Primrec fun q : (A × List A) × (A × List A) => q.2.1 :: q.2.2 :=
    Primrec.list_cons.comp b (Primrec.snd.comp Primrec.snd)
  have c : Primrec fun q : (A × List A) × (A × List A) =>
      if lt q.1.1 q.2.1 then q.2.1 :: q.2.2 else q.1.1 :: q.2.1 :: q.2.2 :=
    Primrec.ite (Primrec.eq.comp (hl.comp a b) (Primrec.const true)) t (Primrec.list_cons.comp a t)
  exact Primrec.list_casesOn (f := fun p : A × List A => p.2) (g := fun p => [p.1]) Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) c.to₂

theorem step_primrec : Primrec₂ (step lt) := by
  have a : Primrec fun q : ((List A × Option Bool) × A) × (A × List A) => q.2.1 := Primrec.fst.comp Primrec.snd
  have b : Primrec fun q : ((List A × Option Bool) × A) × (A × List A) => q.1.2 := Primrec.snd.comp Primrec.fst
  have t : Primrec fun q : ((List A × Option Bool) × A) × (A × List A) => q.2.2 := Primrec.snd.comp Primrec.snd
  have o : Primrec fun q : (List A × Option Bool) × A => q.1.2 := Primrec.snd.comp Primrec.fst
  have m : Primrec fun q : (List A × Option Bool) × A => q.1.1 := Primrec.fst.comp Primrec.fst
  have cons : Primrec fun q : ((List A × Option Bool) × A) × (A × List A) =>
      if lt q.2.1 q.1.2 then (q.2.2, some true) else if lt q.1.2 q.2.1 then (q.2.2, some false)
        else (q.2.2, (none : Option Bool)) :=
    Primrec.ite (Primrec.eq.comp (hl.comp a b) (Primrec.const true)) (Primrec.pair t (Primrec.const _))
      (Primrec.ite (Primrec.eq.comp (hl.comp b a) (Primrec.const true)) (Primrec.pair t (Primrec.const _))
        (Primrec.pair t (Primrec.const _)))
  have new : Primrec fun q : (List A × Option Bool) × A =>
      List.casesOn (motive := fun _ => List A × Option Bool) q.1.1 ([], some true)
        fun a t => if lt a q.2 then (t, some true) else if lt q.2 a then (t, some false) else (t, none) :=
    Primrec.list_casesOn m (Primrec.const _) cons.to₂
  have old : Primrec₂ fun (q : (List A × Option Bool) × A) (x : Bool) => (q.1.1, some x) :=
    Primrec.pair (m.comp Primrec.fst) (Primrec.option_some.comp Primrec.snd)
  exact Primrec.option_casesOn o new old

theorem ltG_primrec : Primrec₂ (ltG lt) := by
  have f : Primrec fun p : List A × List A => p.2.foldl (step lt) (p.1, none) :=
    Primrec.list_foldl (h := fun (_ : List A × List A) (q : (List A × Option Bool) × A) => step lt q.1 q.2)
      Primrec.snd (Primrec.pair Primrec.fst (Primrec.const none))
      ((step_primrec hl).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.eq.comp (Primrec.snd.comp f) (Primrec.const (some true))).decide

end Prog

section
variable {I : Type v} [LinearOrder I] [Primcodable I] (hI : PrimrecRel fun i j : I => i < j)
include hI

/-- **The normal form is primitive recursive**, if the order of the indices is. -/
theorem nrm_primrec : Primrec (nrm : Tm I → Tm I) :=
  Primrec.list_foldr (h := fun (_ : Tm I) (p : Nm I × Tm I) => put nlt p.1 p.2)
    (Primrec.list_map Primrec.id (nf_primrec.comp Primrec.snd).to₂) (Primrec.const [])
    ((put_primrec (nlt_primrec hI)).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- **The comparison is primitive recursive**, if the order of the indices is. -/
theorem cmp_primrec : Primrec₂ (cmp : Tm I → Tm I → Bool) :=
  (ltG_primrec (nlt_primrec hI)).comp ((nrm_primrec hI).comp Primrec.fst) ((nrm_primrec hI).comp Primrec.snd)

end

/-- For indices in ℕ. -/
theorem cmp_computable : Computable₂ (cmp : Tm ℕ → Tm ℕ → Bool) := (cmp_primrec Primrec.nat_lt).to_comp

theorem nrm_computable : Computable (nrm : Tm ℕ → Tm ℕ) := (nrm_primrec Primrec.nat_lt).to_comp

end LogicUnity.CrossRepo.MainMeasSum
