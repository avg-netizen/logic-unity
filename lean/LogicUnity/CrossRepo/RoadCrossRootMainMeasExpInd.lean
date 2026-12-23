import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatProg

/-!
# Indecomposable points

* `Ind`: a point that is not 0 and not a sum of two smaller ones. `ind_iff`: these are the points with a name of one term.
* `isum`: the sum of a list of points. `sum_lt`, `sum_eq`: whether one sum of indecomposable points is smaller than another, or equal to it,
  depends only on the order of the summands, also between iterates along different orders and for different θ.
* `mul_mono`, `mul_catch`, `mul_lead`: the maps `imul j` and the order. `mul_catch`: from u up to u·ω^(ω^j) the map `imul j` is constant.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nlt ren norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w x

/-! ### Sums of powers depend on the order of the exponents only -/

section
variable {A : Type v}

theorem sm_same {φ ψ : A → Ordinal.{u}} {P : A → Prop} (H : ∀ a b, P a → P b → (φ a < φ b ↔ ψ a < ψ b)) {L L' : List A}
    (hL : ∀ a ∈ L, P a) (hL' : ∀ a ∈ L', P a) : sm φ L < sm φ L' ↔ sm ψ L < sm ψ L' := by
  classical
  let lt : A → A → Bool := fun a b => decide (φ a < φ b)
  have R1 : Right lt φ P := fun a b _ _ => decide_eq_true_iff
  have R2 : Right lt ψ P := fun a b ha hb => decide_eq_true_iff.trans (H a b ha hb)
  have key : ∀ L : List A, (∀ a ∈ L, P a) → ∃ N, (∀ a ∈ N, P a) ∧ Down lt N ∧ sm φ N = sm φ L ∧ sm ψ N = sm ψ L := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl, rfl⟩
    | cons a L ih =>
      intro H
      obtain ⟨N, h1, h2, h3, h4⟩ := ih fun b hb => H b (List.mem_cons_of_mem _ hb)
      have ha := H a List.mem_cons_self
      refine ⟨put lt a N, fun b hb => ?_, down_put R1 ha h1 h2, ?_, ?_⟩
      · cases N with
        | nil => rw [List.mem_singleton.mp hb]; exact ha
        | cons c N =>
          have : put lt a (c :: N) = if lt a c then c :: N else a :: c :: N := rfl
          rw [this] at hb
          split at hb
          · exact h1 b hb
          · rcases List.mem_cons.mp hb with rfl | hb
            exacts [ha, h1 b hb]
      · rw [sm_put R1 ha h1, h3, sm]
      · rw [sm_put R2 ha h1, h4, sm]
  obtain ⟨N, a1, a2, a3, a4⟩ := key L hL
  obtain ⟨N', b1, b2, b3, b4⟩ := key L' hL'
  rw [← a3, ← a4, ← b3, ← b4, ← ltG_iff R1 a1 b1 a2 b2, ← ltG_iff R2 a1 b1 a2 b2]

theorem sm_map {B : Type w} (φ : B → Ordinal.{u}) (f : A → B) : ∀ L : List A, sm φ (L.map f) = sm (φ ∘ f) L
  | [] => rfl
  | a :: L => by rw [List.map_cons, sm, sm, sm_map φ f L]; rfl

end

/-! ### Points -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The sum of a list of points. -/
noncomputable def isum (l : List ((plus r h).Iter I)) : (plus r h).Iter I := l.foldr (iadd r h) (pt r h [])

theorem isum_pt : ∀ L : Tm I, isum r h (L.map fun t => pt r h [t]) = pt r h L
  | [] => rfl
  | t :: L => by
    have : isum r h ((t :: L).map fun t => pt r h [t]) = iadd r h (pt r h [t]) (isum r h (L.map fun t => pt r h [t])) := rfl
    rw [this, isum_pt L, iadd_pt]; rfl

theorem isum_append (l l' : List ((plus r h).Iter I)) : isum r h (l ++ l') = iadd r h (isum r h l) (isum r h l') := by
  have ex : ∀ l : List ((plus r h).Iter I), ∃ L, isum r h l = pt r h L := fun l => by
    obtain ⟨L, e⟩ := all_named r h (isum r h l); exact ⟨L, e.symm⟩
  induction l with
  | nil =>
    obtain ⟨L, e⟩ := ex l'
    rw [List.nil_append, e, isum, List.foldr_nil, iadd_pt, List.nil_append]
  | cons p l ih =>
    have e1 : isum r h ((p :: l) ++ l') = iadd r h p (isum r h (l ++ l')) := rfl
    have e2 : isum r h (p :: l) = iadd r h p (isum r h l) := rfl
    obtain ⟨L, e⟩ := ex l
    obtain ⟨L', e'⟩ := ex l'
    obtain ⟨K, rfl⟩ := all_named r h p
    rw [e1, e2, ih, e, e', iadd_pt, iadd_pt, iadd_pt, iadd_pt, List.append_assoc]

/-- 0 is the least point. -/
theorem zero_le (p : (plus r h).Iter I) : pt r h [] ≤ p := nt_zero_le r h p

/-- Sums are monotone. -/
theorem add_mono {p p' q q' : (plus r h).Iter I} (a : p ≤ p') (b : q ≤ q') : iadd r h p q ≤ iadd r h p' q' := by
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨L', rfl⟩ := all_named r h p'
  obtain ⟨K, rfl⟩ := all_named r h q
  obtain ⟨K', rfl⟩ := all_named r h q'
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ L' ++ K ++ K'))
  have o : ∀ t ∈ L ++ L' ++ K ++ K', Over (supp (L ++ L' ++ K ++ K')) t := fun t ht => over_supp _ ht
  simp only [List.mem_append] at o
  have a := not_lt.mpr a
  have b := not_lt.mpr b
  rw [lt_at r h g (fun t ht => o t (by tauto)) (fun t ht => o t (by tauto)), not_lt] at a b
  rw [iadd_pt, iadd_pt, ← not_lt, lt_at r h g (fun t ht => o t (by have := List.mem_append.mp ht; tauto))
    (fun t ht => o t (by have := List.mem_append.mp ht; tauto)), not_lt, ev_append, ev_append]
  exact add_le_add a b

theorem isum_mono {A : Type w} {p q : A → (plus r h).Iter I} : ∀ {w : List A}, (∀ a ∈ w, p a ≤ q a) →
    isum r h (w.map p) ≤ isum r h (w.map q)
  | [], _ => le_rfl
  | a :: _, H => add_mono r h (H a List.mem_cons_self) (isum_mono fun b hb => H b (List.mem_cons_of_mem _ hb))

/-- **Indecomposable**: not 0, and the points below are closed under sums. -/
def Ind (p : (plus r h).Iter I) : Prop := pt r h [] < p ∧ ∀ q < p, ∀ q' < p, iadd r h q q' < p

theorem pt_pos (t : Nm I) (L : Tm I) : pt r h [] < pt r h (t :: L) := by
  refine lt_of_le_of_ne (zero_le r h _) fun e => ?_
  obtain ⟨s, g, e⟩ := sample_eq r h _ _ (supp (t :: L)) e
  rw [ev_sm h g fun t ht => over_supp _ ht] at e
  have e : 0 = ω ^ ex s t + sm (ex s) L := e
  exact absurd (le_self_add.trans e.ge) (not_le.mpr (pw_pos _))

theorem ind_pt (t : Nm I) : Ind r h (pt r h [t]) := by
  refine ⟨pt_pos r h t [], fun q hq q' hq' => ?_⟩
  obtain ⟨L, rfl⟩ := all_named r h q
  obtain ⟨L', rfl⟩ := all_named r h q'
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ L' ++ [t]))
  have o : ∀ x ∈ L ++ L' ++ [t], Over (supp (L ++ L' ++ [t])) x := fun t ht => over_supp _ ht
  simp only [List.mem_append] at o
  have e : ev s [t] = ω ^ ex s t := by rw [ev_sm h g fun t ht => o t (.inr ht)]; exact add_zero _
  rw [lt_at r h g (fun t ht => o t (by tauto)) (fun t ht => o t (.inr ht)), e] at hq hq'
  rw [iadd_pt, lt_at r h g (fun t ht => o t (by have := List.mem_append.mp ht; tauto)) (fun t ht => o t (.inr ht)), e, ev_append]
  exact isPrincipal_add_omega0_opow _ hq hq'

/-- **The indecomposable points are those with a name of one term.** -/
theorem ind_iff (p : (plus r h).Iter I) : Ind r h p ↔ ∃ t, p = pt r h [t] := by
  constructor
  swap
  · rintro ⟨t, rfl⟩; exact ind_pt r h t
  rintro ⟨pos, H⟩
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm] at pos H ⊢
  have d := (nrm_iff _).mp (nrm_idem L)
  generalize nrm L = N at pos H d ⊢
  match N, pos, H, d with
  | [], pos, _, _ => exact absurd pos (lt_irrefl _)
  | [t], _, _, _ => exact ⟨t, rfl⟩
  | t :: t' :: N, _, H, d =>
    exfalso
    obtain ⟨s, g⟩ := fine_nonempty r h (supp (t :: t' :: N))
    have o : ∀ x ∈ t :: t' :: N, Over (supp (t :: t' :: N)) x := fun t ht => over_supp _ ht
    have o1 : ∀ x ∈ [t], Over (supp (t :: t' :: N)) x := fun x hx => o x (by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    have o2 : ∀ x ∈ t' :: N, Over (supp (t :: t' :: N)) x := fun x hx => o x (List.mem_cons_of_mem _ hx)
    have pos' : 0 < sm (ex s) (t' :: N) := (pw_pos _).trans_le le_self_add
    have a : pt r h [t] < pt r h (t :: t' :: N) := by
      rw [lt_at r h g o1 o, ev_sm h g o1, ev_sm h g o]
      exact (add_lt_add_iff_left _).mpr pos'
    have b : pt r h (t' :: N) < pt r h (t :: t' :: N) := by
      rw [lt_at r h g o2 o, ev_sm h g o2, ev_sm h g o]
      have small : sm (ex s) (t' :: N) < ω ^ Order.succ (ex s t) := sm_lt (ex_right h g) fun x hx =>
        Order.lt_succ_of_le (((ex_right h g).false (o _ List.mem_cons_self) (o2 x hx)).mp ((List.pairwise_cons.mp d.2).1 x hx))
      refine lt_of_le_of_ne le_add_self fun e => ?_
      have := Ordinal.add_eq_right_iff_mul_omega0_le.mp e.symm
      rw [← opow_succ] at this
      exact absurd small (not_lt.mpr this)
    have := H _ a _ b
    rw [iadd_pt] at this
    exact lt_irrefl _ this

theorem ind_ne {p : (plus r h).Iter I} (i : Ind r h p) : p ≠ pt r h [] := i.1.ne'

/-- A nonzero closed point is indecomposable. -/
theorem closed_ind {p : (plus r h).Iter I} (c : Closed r h p) : p = pt r h [] ∨ Ind r h p :=
  (closed_cases r h c).imp id fun ⟨_, e⟩ => (ind_iff r h p).mpr ⟨_, e⟩

theorem isum_nil_iff {A : Type w} {p : A → (plus r h).Iter I} {w : List A} (H : ∀ a ∈ w, Ind r h (p a)) :
    isum r h (w.map p) = pt r h [] ↔ w = [] := by
  constructor
  · intro e
    cases w with
    | nil => rfl
    | cons a w =>
      have : p a ≤ isum r h ((a :: w).map p) := by
        have e : isum r h ((a :: w).map p) = iadd r h (p a) (isum r h (w.map p)) := rfl
        rw [e]
        obtain ⟨L, e⟩ := all_named r h (p a)
        have := add_mono r h (le_refl (p a)) (zero_le r h (isum r h (w.map p)))
        rwa [← e, iadd_pt, List.append_nil, e] at this
      rw [e] at this
      exact absurd (H a List.mem_cons_self).1 (not_lt.mpr this)
  · rintro rfl; rfl

/-- Every summand lies below the sum. -/
theorem le_isum {A : Type w} {p : A → (plus r h).Iter I} : ∀ {w : List A} {a : A}, a ∈ w → p a ≤ isum r h (w.map p)
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: w, a, ha => by
    have e : isum r h ((b :: w).map p) = iadd r h (p b) (isum r h (w.map p)) := rfl
    obtain ⟨L, eL⟩ := all_named r h (p b)
    obtain ⟨K, eK⟩ := all_named r h (isum r h (w.map p))
    rw [e]
    rcases List.mem_cons.mp ha with rfl | ha
    · have := add_mono r h (le_refl (p a)) (zero_le r h (isum r h (w.map p)))
      rwa [← eL, iadd_pt, List.append_nil, eL] at this
    · refine (le_isum ha).trans ?_
      have := add_mono r h (zero_le r h (p b)) (le_refl (isum r h (w.map p)))
      rwa [← eK, iadd_pt, List.nil_append, eK] at this

/-- A sum of points below an indecomposable point stays below it. -/
theorem isum_lt {A : Type w} {p : A → (plus r h).Iter I} {q : (plus r h).Iter I} (i : Ind r h q) :
    ∀ {w : List A}, (∀ a ∈ w, p a < q) → isum r h (w.map p) < q
  | [], _ => i.1
  | a :: _, H => i.2 _ (H a List.mem_cons_self) _ (isum_lt i fun b hb => H b (List.mem_cons_of_mem _ hb))

/-- An indecomposable sum is one of its summands. -/
theorem isum_ind {A : Type w} {p : A → (plus r h).Iter I} {w : List A} (i : Ind r h (isum r h (w.map p))) :
    ∃ a ∈ w, isum r h (w.map p) = p a := by
  by_contra no
  push Not at no
  exact lt_irrefl _ (isum_lt r h i fun a ha => lt_of_le_of_ne (le_isum r h ha) (no a ha).symm)

end

/-! ### The order of sums -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {A : Type x}

/-- Sums of indecomposable points at a sample. -/
theorem sample_sum {p : A → (plus r h).Iter I} (W : List A) (H : ∀ a ∈ W, Ind r h (p a)) :
    ∃ φ : A → Ordinal.{u}, (∀ a ∈ W, ∀ b ∈ W, p a < p b ↔ φ a < φ b) ∧
      ∀ w w' : List A, (∀ a ∈ w, a ∈ W) → (∀ a ∈ w', a ∈ W) → (isum r h (w.map p) < isum r h (w'.map p) ↔ sm φ w < sm φ w') := by
  classical
  have ex' (a : A) : ∃ t : Nm I, a ∈ W → p a = pt r h [t] := by
    by_cases ha : a ∈ W
    · obtain ⟨t, e⟩ := (ind_iff r h _).mp (H a ha); exact ⟨t, fun _ => e⟩
    · exact ⟨(none, []), fun h => absurd h ha⟩
  choose t ht using ex'
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (W.map t))
  have o (w : List A) (hw : ∀ a ∈ w, a ∈ W) : ∀ x ∈ w.map t, Over (supp (W.map t)) x := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact over_supp _ (List.mem_map_of_mem (hw a ha))
  have e (w : List A) (hw : ∀ a ∈ w, a ∈ W) : isum r h (w.map p) = pt r h (w.map t) := by
    rw [← isum_pt, List.map_map]
    exact congrArg _ (List.map_congr_left fun a ha => ht a (hw a ha))
  have key : ∀ w w' : List A, (∀ a ∈ w, a ∈ W) → (∀ a ∈ w', a ∈ W) →
      (isum r h (w.map p) < isum r h (w'.map p) ↔ sm (ex s ∘ t) w < sm (ex s ∘ t) w') := fun w w' hw hw' => by
    rw [e w hw, e w' hw', lt_at r h g (o w hw) (o w' hw'), ev_sm h g (o w hw), ev_sm h g (o w' hw'), sm_map, sm_map]
  refine ⟨ex s ∘ t, fun a ha b hb => ?_, key⟩
  have m (a : A) (ha : a ∈ W) : ∀ x ∈ [a], x ∈ W := fun x hx => by rw [List.mem_singleton.mp hx]; exact ha
  have := key [a] [b] (m a ha) (m b hb)
  have one (a : A) (ha : a ∈ W) : isum r h ([a].map p) = p a := by
    rw [e [a] (m a ha), ht a ha]; rfl
  rw [one a ha, one b hb] at this
  rw [this]
  simp only [sm, add_zero]
  exact opow_lt_opow_iff_right one_lt_omega0

/-- **Sums of indecomposable points compare as the order of the summands says.** -/
theorem sum_lt {p : A → (plus r h).Iter I} {q : A → (plus r' h').Iter J} {w w' : List A}
    (hp : ∀ a ∈ w ++ w', Ind r h (p a)) (hq : ∀ a ∈ w ++ w', Ind r' h' (q a))
    (H : ∀ a ∈ w ++ w', ∀ b ∈ w ++ w', p a < p b ↔ q a < q b) :
    isum r h (w.map p) < isum r h (w'.map p) ↔ isum r' h' (w.map q) < isum r' h' (w'.map q) := by
  obtain ⟨φ, f1, f2⟩ := sample_sum r h _ hp
  obtain ⟨ψ, g1, g2⟩ := sample_sum r' h' _ hq
  have a1 : ∀ a ∈ w, a ∈ w ++ w' := fun a ha => List.mem_append_left _ ha
  have a2 : ∀ a ∈ w', a ∈ w ++ w' := fun a ha => List.mem_append_right _ ha
  rw [f2 w w' a1 a2, g2 w w' a1 a2]
  exact sm_same (P := fun a => a ∈ w ++ w') (fun a b ha hb => (f1 a ha b hb).symm.trans ((H a ha b hb).trans (g1 a ha b hb))) a1 a2

theorem sum_eq {p : A → (plus r h).Iter I} {q : A → (plus r' h').Iter J} {w w' : List A}
    (hp : ∀ a ∈ w ++ w', Ind r h (p a)) (hq : ∀ a ∈ w ++ w', Ind r' h' (q a))
    (H : ∀ a ∈ w ++ w', ∀ b ∈ w ++ w', p a < p b ↔ q a < q b) :
    isum r h (w.map p) = isum r h (w'.map p) ↔ isum r' h' (w.map q) = isum r' h' (w'.map q) := by
  have sw : ∀ a, a ∈ w' ++ w → a ∈ w ++ w' := fun a ha => by
    rw [List.mem_append] at ha ⊢; exact ha.symm
  have a := sum_lt r h r' h' hp hq H
  have b := sum_lt r h r' h' (w := w') (w' := w) (fun a ha => hp a (sw a ha)) (fun a ha => hq a (sw a ha))
    fun a ha b hb => H a (sw a ha) b (sw b hb)
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, a, b]

end

/-! ### The maps x ↦ x·ω^(ω^j) and the order -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem mul_mono (j : ℕ) {p q : (plus r h).Iter I} (l : p ≤ q) : imul r h j p ≤ imul r h j q := by
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨L', rfl⟩ := all_named r h q
  refine not_lt.mp fun c => ?_
  obtain ⟨s, m1, m2, m3, m4⟩ := (plus r h).ae_ne (AE.inter ((lt_iff_ev r h).mp c) (AE.inter (imul_ev r h j L)
    (AE.inter (imul_ev r h j L') (ae_fine r h (supp L ∪ supp L')))))
  have m1 : ((plus r h).nm (imul r h j (pt r h L')) s : Ordinal.{u}) < (plus r h).nm (imul r h j (pt r h L)) s := m1
  have m2 : ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j := m2
  have m3 : ((plus r h).nm (imul r h j (pt r h L')) s : Ordinal.{u}) = ev s L' * ω ^ W j := m3
  have m4 : Fine h (supp L ∪ supp L') s := m4
  have l := not_lt.mpr l
  rw [lt_at r h m4 (over_right L L') (over_left L L'), not_lt] at l
  rw [m2, m3] at m1
  exact absurd m1 (not_lt.mpr (mul_le_mul_left l _))

/-- A nonzero point at a sample: its first exponent, and the product. -/
theorem head_sample {p : (plus r h).Iter I} (hp : p ≠ pt r h []) : ∃ t : Nm I, pt r h [t] ≤ p ∧
    (∀ t', pt r h [t] < pt r h [t'] → p < pt r h [t']) ∧ ∀ j, imul r h j p = pt r h [(t.1, t.2 ++ [j])] := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm] at hp ⊢
  have d := (nrm_iff _).mp (nrm_idem L)
  generalize nrm L = N at hp d ⊢
  match N, hp, d with
  | [], hp, _ => exact absurd rfl hp
  | (o, l) :: N, _, d =>
    have e : pt r h ((o, l) :: N) = isum r h (((o, l) :: N).map fun t => pt r h [t]) := (isum_pt r h _).symm
    refine ⟨(o, l), ?_, fun t' lt => ?_, fun j => imul_head r h j o l N d.2⟩
    · rw [e]; exact le_isum r h (p := fun t => pt r h [t]) List.mem_cons_self
    · rw [e]
      refine isum_lt r h (ind_pt r h t') fun t ht => lt_of_le_of_lt ?_ lt
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · have d1 := (List.pairwise_cons.mp d.2).1 t ht
        obtain ⟨s, g⟩ := fine_nonempty r h (supp ((o, l) :: N))
        have o1 : ∀ x ∈ [((o, l) : Nm I)], Over (supp ((o, l) :: N)) x := fun x hx =>
          over_supp _ (by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        have o2 : ∀ x ∈ [t], Over (supp ((o, l) :: N)) x := fun x hx =>
          over_supp _ (by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ ht)
        rw [← not_lt, lt_at r h g o1 o2, not_lt, ev_sm h g o1, ev_sm h g o2]
        simp only [sm, add_zero]
        exact opow_le_opow_right omega0_pos (((ex_right h g).false (o1 _ List.mem_cons_self) (o2 _ List.mem_cons_self)).mp d1)

theorem mul_zero' (j : ℕ) : imul r h j (pt r h ([] : Tm I)) = pt r h [] := imul_nil r h j

/-- A nonzero product is indecomposable. -/
theorem mul_ind (j : ℕ) {p : (plus r h).Iter I} (hp : p ≠ pt r h []) : Ind r h (imul r h j p) := by
  obtain ⟨t, -, -, e⟩ := head_sample r h hp
  rw [e]; exact ind_pt r h _

/-- The points of one term at a sample. -/
theorem one_lt {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {t t' : Nm I} (a : Over F t) (b : Over F t') :
    pt r h [t] < pt r h [t'] ↔ ex s t < ex s t' := by
  have o1 : ∀ x ∈ [t], Over F x := fun x hx => by rw [List.mem_singleton.mp hx]; exact a
  have o2 : ∀ x ∈ [t'], Over F x := fun x hx => by rw [List.mem_singleton.mp hx]; exact b
  rw [lt_at r h g o1 o2, ev_sm h g o1, ev_sm h g o2]
  simp only [sm, add_zero]
  exact opow_lt_opow_iff_right one_lt_omega0

theorem ex_mul (s : I → Pt θ) (t : Nm I) (j : ℕ) : ex s (t.1, t.2 ++ [j]) = ex s t + W j := by
  obtain ⟨o, l⟩ := t
  rw [ex_append, ex_append (s := s) o l, val_append, add_assoc]
  simp [val]

theorem lt_mul (j : ℕ) {p : (plus r h).Iter I} (hp : p ≠ pt r h []) : p < imul r h j p := by
  obtain ⟨t, -, a, e⟩ := head_sample r h hp
  rw [e]
  refine a _ ?_
  obtain ⟨s, g⟩ := fine_nonempty r h (supp [t])
  have o := over_supp [t] List.mem_cons_self
  rw [one_lt r h g o (show Over _ (t.1, t.2 ++ [j]) from o), ex_mul]
  exact lt_add_of_pos_right _ (W_pos j)

/-- **Between u and u·ω^(ω^j) the product is constant.** -/
theorem mul_catch (j : ℕ) {p q : (plus r h).Iter I} (a : p ≤ q) (b : q < imul r h j p) : imul r h j q = imul r h j p := by
  by_cases hp : p = pt r h []
  · rw [hp, mul_zero'] at b
    exact absurd b (not_lt.mpr (zero_le r h q))
  have hq : q ≠ pt r h [] := fun e => hp (le_antisymm (e ▸ a) (zero_le r h p))
  obtain ⟨t, a1, a2, a3⟩ := head_sample r h hp
  obtain ⟨t', b1, b2, b3⟩ := head_sample r h hq
  obtain ⟨s, g⟩ := fine_nonempty r h (supp [t, t'])
  have o1 : Over (supp [t, t']) t := over_supp _ (by simp)
  have o2 : Over (supp [t, t']) t' := over_supp _ (by simp)
  have le : ex s t ≤ ex s t' := by
    refine not_lt.mp fun c => ?_
    have := b2 t ((one_lt r h g o2 o1).mpr c)
    exact absurd (a1.trans a) (not_le.mpr this)
  have lt : ex s t' < ex s t + W j := by
    rw [a3] at b
    have := b1.trans_lt b
    rwa [one_lt r h g o2 (show Over _ (t.1, t.2 ++ [j]) from o1), ex_mul] at this
  rw [a3, b3]
  have key : ex s (t'.1, t'.2 ++ [j]) = ex s (t.1, t.2 ++ [j]) := by
    rw [ex_mul, ex_mul]
    obtain ⟨ρ, e⟩ := exists_add_of_le le
    rw [e] at lt ⊢
    have hρ : ρ < W j := (add_lt_add_iff_left _).mp lt
    rw [add_assoc]
    congr 1
    exact (MainMeasCalc.W_principal j).add_eq_right_of_le hρ le_rfl
  refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
  · rw [one_lt r h g (show Over _ (t.1, t.2 ++ [j]) from o1) (show Over _ (t'.1, t'.2 ++ [j]) from o2), key] at c
    exact lt_irrefl _ c
  · rw [one_lt r h g (show Over _ (t'.1, t'.2 ++ [j]) from o2) (show Over _ (t.1, t.2 ++ [j]) from o1), key] at c
    exact lt_irrefl _ c

/-- **The product of a sum is the product of its largest summand.** -/
theorem mul_lead {A : Type w} (j : ℕ) {p : A → (plus r h).Iter I} {w : List A} {a : A} (ha : a ∈ w) (i : Ind r h (p a))
    (H : ∀ b ∈ w, p b ≤ p a) : imul r h j (isum r h (w.map p)) = imul r h j (p a) :=
  mul_catch r h j (le_isum r h ha) (isum_lt r h (mul_ind r h j (ind_ne r h i)) fun b hb => (H b hb).trans_lt (lt_mul r h j (ind_ne r h i)))

/-- **Two pairs with the same order**: whether the second point is the product of the first is kept by the minimum. -/
theorem mul_min (j : ℕ) {p p' q q' : (plus r h).Iter I} (o : p < q ↔ p' < q') {c : Prop} (a : imul r h j p = q ↔ c)
    (b : imul r h j p' = q' ↔ c) : imul r h j (min p p') = min q q' ↔ c := by
  have mono := fun {p q : (plus r h).Iter I} (l : p ≤ q) => mul_mono r h j l
  -- one mixed case; the other one is the same with the pairs exchanged
  have mix : ∀ {p p' q q' : (plus r h).Iter I}, (p < q ↔ p' < q') → (imul r h j p = q ↔ c) → (imul r h j p' = q' ↔ c) →
      p ≤ p' → q' ≤ q → (imul r h j p = q' ↔ c) := by
    intro p p' q q' o a b l1 l2
    constructor
    · intro e
      by_contra hc
      have a := mt a.mp hc
      have b := mt b.mp hc
      by_cases c1 : p' < q'
      · exact b (by rw [mul_catch r h j l1 (e ▸ c1), e])
      · by_cases hp : p = pt r h []
        · have : ¬ p < q := fun l => c1 (o.mp l)
          rw [hp, mul_zero'] at a
          rw [hp] at this
          exact a (le_antisymm (zero_le r h q) (not_lt.mp this))
        · have l := lt_mul r h j hp
          rw [e] at l
          exact c1 (o.mp (l.trans_le l2))
    · intro hc
      have a := a.mpr hc
      have b := b.mpr hc
      refine le_antisymm (b ▸ mono l1) (a ▸ l2)
  rcases le_total p p' with l1 | l1 <;> rcases le_total q q' with l2 | l2
  · rw [min_eq_left l1, min_eq_left l2]; exact a
  · rw [min_eq_left l1, min_eq_right l2]; exact mix o a b l1 l2
  · rw [min_eq_right l1, min_eq_left l2]; exact mix o.symm b a l1 l2
  · rw [min_eq_right l1, min_eq_right l2]; exact b

end

end LogicUnity.CrossRepo.MainMeasExp
