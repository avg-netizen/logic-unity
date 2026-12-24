import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpPat
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef

/-!
# The level of the finite closed sets for moving maps

The level `mrp`: the worlds are all ordinals α as index orders, the patterns are the finite structures with the laws (`Good`), the copies are the tuples for which exactly the facts of the
pattern hold (`Copy`). The embeddings are the maps g that take each step by ω^ε to a step by ω^(h ε), h increasing (`Scales`): this does not speak of patterns.

* `mrp_rep`: **the representation theorem.** The copies are exactly the finite closed sets of points; two finite closed sets, also in different worlds, are copies of one pattern iff they are
  isomorphic for the two relations; every finite structure with the laws has a copy in every world α ≥ ω^ω.
* `mrp_passes`: the five parts of `Level.Passes`, for all ordinals α. `mrp_few`, `mrp_lies`, `mrp_types_closed`, `mrp_not_types`.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc pl plc_succ pl_dl cast_strict leB leB_iff leB_primrec pr_mem sm_app sm_val)
open LogicUnity.CrossRepo.MainBench (Level Lang computablePred_of)

set_option autoImplicit false

universe u v

/-! ### Programs -/

section
variable {A : Type*} [Primcodable A]

theorem pr_q {D : A → Dat} {i j k l : A → ℕ} (hD : Primrec D) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) (hl : Primrec l) :
    PrimrecPred fun a => (i a, j a, k a, l a) ∈ (D a).2.1 :=
  pr_mem (Primrec.pair hi (Primrec.pair hj (Primrec.pair hk hl))) (Primrec.fst.comp (Primrec.snd.comp hD))

theorem pr_d {D : A → Dat} {i j : A → ℕ} (hD : Primrec D) (hi : Primrec i) (hj : Primrec j) : PrimrecPred fun a => (i a, j a) ∈ (D a).2.2 :=
  pr_mem (Primrec.pair hi hj) (Primrec.snd.comp (Primrec.snd.comp hD))

theorem pr_iff {p q : A → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => (p a ↔ q a) :=
  ((pr_imp hp hq).and (pr_imp hq hp)).of_eq fun _ => iff_iff_implies_and_implies.symm

theorem law_primrec {D : A → Dat} {i j k l : A → ℕ} (hD : Primrec D) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) (hl : Primrec l) :
    PrimrecPred fun a => Law (D a).1 (fun i j k l => (i, j, k, l) ∈ (D a).2.1) (fun i j => (i, j) ∈ (D a).2.2) (i a) (j a) (k a) (l a) := by
  have n : Primrec fun a => (D a).1 := Primrec.fst.comp hD
  have s {f : A → ℕ} (hf : Primrec f) : Primrec fun a => f a + 1 := Primrec.succ.comp hf
  have st {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => (f a, f a + 1, g a, g a + 1) ∈ (D a).2.1 := pr_q hD hf (s hf) hg (s hg)
  have F {B : Type} [Primcodable B] {f : A → B} (hf : Primrec f) : Primrec fun x : A × ℕ => f x.1 := hf.comp Primrec.fst
  have FD : Primrec fun x : A × ℕ => D x.1 := hD.comp Primrec.fst
  have S : Primrec fun x : A × ℕ => x.2 := Primrec.snd
  have big {f : A → ℕ} (hf : Primrec f) : PrimrecPred fun x : A × ℕ => (x.2, x.2 + 1, f x.1, f x.1 + 1) ∈ (D x.1).2.1 :=
    pr_q FD S (Primrec.succ.comp S) (F hf) (Primrec.succ.comp (F hf))
  have q := pr_q hD hi hj hk hl
  refine (pr_imp (pr_lt (s hi) n) (pr_imp (pr_lt (s hj) n) (pr_imp (pr_lt (s hk) n) (pr_imp (st hi hj) (pr_imp (st hj hk) (st hi hk)))))).and
    ((pr_imp (pr_lt (s hi) n) (pr_imp (pr_lt (s hj) n) ((st hi hj).or (st hj hi)))).and ((pr_imp (pr_lt (s hi) n) (pr_d hD hi (s hi))).and
    ((pr_imp (pr_lt (s hi) hj) (pr_iff (pr_d hD hi hj) ((pr_d hD (s hi) hj).and (pr_q hD (s hi) hj hi (s hi)).not))).and
    ((pr_imp (pr_le hk hl) (pr_q hD hi hi hk hl)).and ((pr_imp (pr_lt hi hj) (pr_q hD hi hj hk hk).not).and ((pr_imp (pr_lt hi hj) (pr_imp (pr_le hk hl) (pr_imp ?_
    ((pr_iff q (pr_q hD (s hi) hj hk hl)).and (pr_iff (pr_q hD hk hl hi hj) (pr_q hD hk hl (s hi) hj)))))).and
    (pr_imp (pr_lt hi hj) (pr_imp (pr_lt hk hl) (pr_imp ?_ (pr_imp ?_ (pr_iff q ((st hi hk).and (pr_imp (st hk hi) (pr_q hD (s hi) hj (s hk) hl))))))))))))))
  · exact pr_ex_lt (P := fun a t => i a < t ∧ ¬ (t, t+1, i a, i a + 1) ∈ (D a).2.1) hj ((pr_lt (F hi) S).and (big hi).not)
  · exact pr_all_lt (P := fun a t => i a < t → (t, t+1, i a, i a + 1) ∈ (D a).2.1) hj (pr_imp (pr_lt (F hi) S) (big hi))
  · exact pr_all_lt (P := fun a t => k a < t → (t, t+1, k a, k a + 1) ∈ (D a).2.1) hl (pr_imp (pr_lt (F hk) S) (big hk))

end

/-- **Whether a finite structure has the laws is decided by a primitive recursive test.** -/
theorem good_primrec : PrimrecPred Good := by
  let L (D : Dat) (i j k l : ℕ) : Prop := Law D.1 (fun i j k l => (i, j, k, l) ∈ D.2.1) (fun i j => (i, j) ∈ D.2.2) i j k l
  have f1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have f2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := f1.comp Primrec.fst
  have f3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := f2.comp Primrec.fst
  have f4 : Primrec fun x : (((Dat × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1 := f3.comp Primrec.fst
  refine pr_all_lt (P := fun (D : Dat) i => ∀ j < D.1, ∀ k < D.1, ∀ l < D.1, L D i j k l) Primrec.fst ?_
  refine pr_all_lt (P := fun (x : Dat × ℕ) j => ∀ k < x.1.1, ∀ l < x.1.1, L x.1 x.2 j k l) (Primrec.fst.comp f1) ?_
  refine pr_all_lt (P := fun (x : (Dat × ℕ) × ℕ) k => ∀ l < x.1.1.1, L x.1.1 x.1.2 x.2 k l) (Primrec.fst.comp f2) ?_
  refine pr_all_lt (P := fun (x : ((Dat × ℕ) × ℕ) × ℕ) l => L x.1.1.1 x.1.1.2 x.1.2 x.2 l) (Primrec.fst.comp f3) ?_
  exact law_primrec f4 (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem rank_primrec : PrimrecRel Rank := by
  have m : Primrec fun x : Dat × List ℕ => x.1.1 - 1 := Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
  refine (pr_eq (Primrec.list_length.comp Primrec.snd) m).and (PrimrecPred.and ?_ ?_)
  · refine pr_all_lt (P := fun (x : Dat × List ℕ) s => ∀ t < x.1.1 - 1, (x.2.getD s 0 ≤ x.2.getD t 0 ↔ Stp x.1 s t)) m ?_
    refine pr_all_lt (P := fun (y : (Dat × List ℕ) × ℕ) t => y.1.2.getD y.2 0 ≤ y.1.2.getD t 0 ↔ Stp y.1.1 y.2 t) (m.comp Primrec.fst) ?_
    have e : Primrec fun z : ((Dat × List ℕ) × ℕ) × ℕ => z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have D : Primrec fun z : ((Dat × List ℕ) × ℕ) × ℕ => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have s : Primrec fun z : ((Dat × List ℕ) × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
    exact pr_iff (pr_le (pr_get e s) (pr_get e Primrec.snd)) (pr_q D s (Primrec.succ.comp s) Primrec.snd (Primrec.succ.comp Primrec.snd))
  · refine pr_all_lt (P := fun (x : Dat × List ℕ) t => x.2.getD t 0 = 0 ∨ ∃ s < x.1.1 - 1, x.2.getD t 0 = x.2.getD s 0 + 1) m ?_
    have e : Primrec fun y : (Dat × List ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
    refine (pr_eq (pr_get e Primrec.snd) (Primrec.const 0)).or ?_
    refine pr_ex_lt (P := fun (y : (Dat × List ℕ) × ℕ) s => y.1.2.getD y.2 0 = y.1.2.getD s 0 + 1) (m.comp Primrec.fst) ?_
    exact pr_eq (pr_get (e.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) (Primrec.succ.comp (pr_get (e.comp Primrec.fst) Primrec.snd))

theorem rbox_primrec : Primrec fun D : Dat => box D.1 (D.1 - 1) :=
  pr_box.comp Primrec.fst (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))

open Classical in
/-- The numbers of the steps. -/
noncomputable def rankOf (D : Dat) : List ℕ := ((box D.1 (D.1 - 1)).filter fun e => decide (Rank D e)).headI

open Classical in
theorem rankOf_spec {D : Dat} (g : Good D) : Rank D (rankOf D) := by
  obtain ⟨e, r⟩ := exists_rank g
  have he : e ∈ box D.1 (D.1 - 1) := mem_box.mpr ⟨r.1, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := r.lt i (by rw [← r.1]; exact hi)
    rwa [List.getD_eq_getElem _ _ hi] at this⟩
  have m : e ∈ (box D.1 (D.1 - 1)).filter fun e => decide (Rank D e) := List.mem_filter.mpr ⟨he, decide_eq_true r⟩
  unfold rankOf
  revert m
  cases h : (box D.1 (D.1 - 1)).filter fun e => decide (Rank D e) with
  | nil => exact fun m => absurd m List.not_mem_nil
  | cons e' l =>
    intro _
    have : e' ∈ (box D.1 (D.1 - 1)).filter fun e => decide (Rank D e) := by rw [h]; exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp this).2

open Classical in
theorem rankOf_primrec : Primrec rankOf := by
  have R : PrimrecRel fun (e : List ℕ) (D : Dat) => Rank D e := rank_primrec.comp Primrec.snd Primrec.fst
  exact Primrec.list_headI.comp ((R.listFilter.comp rbox_primrec Primrec.id).of_eq fun D => by congr)

/-! ### Finite sets as tuples, and the embeddings -/

section
variable {α β : Ordinal.{u}}

theorem exists_tuple {S : Set (Iio α)} (h : S.Finite) : ∃ (n : ℕ) (x : Fin n → Iio α), StrictMono x ∧ Set.range x = S :=
  ⟨h.toFinset.card, h.toFinset.orderEmbOfFin rfl, (h.toFinset.orderEmbOfFin rfl).strictMono, by rw [Finset.range_orderEmbOfFin]; simp⟩

/-- Every finite set of points lies in a copy of a pattern. -/
theorem exists_copy {F : Set (Iio α)} (h : F.Finite) : ∃ (D : Dat) (c : Fin D.1 → Iio α), Good D ∧ Copy D c ∧ F ⊆ Set.range c := by
  obtain ⟨S, hS, cS, FS, -⟩ := exists_hull F h
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
  exact ⟨diag x, x, (diag_copy hx cS).1, (diag_copy hx cS).2, FS⟩

/-- **The embeddings**: g is increasing, and takes each step by ω^ε to a step by ω^(h ε), with one increasing h for all points. -/
def Scales (g : Iio α → Iio β) : Prop := ∃ h : Ordinal.{u} → Ordinal.{u}, StrictMonoOn h {ε | ω ^ ε < α} ∧
  ∀ (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α), (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ h ε

theorem step_small {x ε : Ordinal.{u}} (H : x + ω ^ ε < α) : ω ^ ε < α := (le_add_self : ω ^ ε ≤ x + ω ^ ε).trans_lt H

theorem scales_copy {g : Iio α → Iio β} (hg : Scales g) {D : Dat} (G : Good D) {c : Fin D.1 → Iio α} (hc : Copy D c) : Copy D (g ∘ c) := by
  obtain ⟨h, h1, h2⟩ := hg
  obtain ⟨ε, H, K⟩ := (copy_iff G c).mp hc
  have sm (i : ℕ) (hi : i + 1 < D.1) : (c ⟨i, by omega⟩ : Ordinal.{u}) + ω ^ ε i < α := by rw [← H i hi]; exact (c _).2
  refine (copy_iff G _).mpr ⟨fun i => h (ε i), fun i hi => ?_, fun s hs t ht => ?_⟩
  · have := h2 (c ⟨i, by omega⟩) (ε i) (sm i hi)
    rw [Function.comp, Function.comp, ← this]
    exact congrArg (fun z => (g z : Ordinal.{u})) (Subtype.ext (H i hi))
  · rw [← K s hs t ht]
    exact h1.le_iff_le (step_small (sm s (by omega))) (step_small (sm t (by omega)))

/-- **The maps that keep the copies of all patterns are the embeddings.** -/
theorem scales_iff (g : Iio α → Iio β) : Scales g ↔ ∀ D, Good D → ∀ c : Fin D.1 → Iio α, Copy D c → Copy D (g ∘ c) := by
  refine ⟨fun hg D G c hc => scales_copy hg G hc, fun H => ?_⟩
  have dist {x x' y y' : Iio α} (h : x ≤ x') (k : y ≤ y') : g x ≤ g x' ∧ g y ≤ g y' ∧ ((x' : Ordinal.{u}) - x ≤ y' - y ↔ (g x' : Ordinal.{u}) - g x ≤ g y' - g y) := by
    obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({x, x', y, y'} : Set (Iio α)))
    obtain ⟨i, rfl⟩ := sub (by simp : x ∈ _); obtain ⟨i', rfl⟩ := sub (by simp : x' ∈ _)
    obtain ⟨j, rfl⟩ := sub (by simp : y ∈ _); obtain ⟨j', rfl⟩ := sub (by simp : y' ∈ _)
    have hd := H D G c hc
    have a := hc.1.le_iff_le.mp h; have b := hc.1.le_iff_le.mp k
    have a' := hd.1.monotone a; have b' := hd.1.monotone b
    refine ⟨a', b', ?_⟩
    rw [← easier_iff h k, ← hc.2.1 i i' j j' a b, hd.2.1 i i' j j' a b]
    exact easier_iff a' b'
  have tig {x y : Iio α} (h : Tight x y) : Tight (g x) (g y) := by
    obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({x, y} : Set (Iio α)))
    obtain ⟨i, rfl⟩ := sub (by simp : x ∈ _); obtain ⟨j, rfl⟩ := sub (by simp : y ∈ _)
    have hd := H D G c hc
    have l := hc.1.lt_iff_lt.mp h.1
    exact (hd.2.2 i j l).mp ((hc.2.2 i j l).mpr h)
  -- the exponents, read from the point 0
  have ex (ε : Ordinal.{u}) : ∃ δ : Ordinal.{u}, ∀ h : ω ^ ε < α, (g ⟨ω ^ ε, h⟩ : Ordinal.{u}) = g ⟨0, (pw_pos ε).trans h⟩ + ω ^ δ := by
    by_cases h : ω ^ ε < α
    · obtain ⟨δ, e⟩ := tight_iff.mp (tig (x := ⟨0, (pw_pos ε).trans h⟩) (y := ⟨ω ^ ε, h⟩) (tight_iff.mpr ⟨ε, (zero_add _).symm⟩))
      exact ⟨δ, fun _ => e⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose h hh using ex
  refine ⟨h, fun ε hε δ hδ l => ?_, fun x ε hx => ?_⟩
  · have le : (⟨0, (pw_pos ε).trans hε⟩ : Iio α) ≤ ⟨ω ^ ε, hε⟩ := Subtype.mk_le_mk.mpr zero_le
    have le' : (⟨0, (pw_pos δ).trans hδ⟩ : Iio α) ≤ ⟨ω ^ δ, hδ⟩ := Subtype.mk_le_mk.mpr zero_le
    have := (dist le' le).2.2
    simp only [Ordinal.sub_zero] at this
    rw [hh ε hε, hh δ hδ, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel, opow_le_opow_iff_right one_lt_omega0, opow_le_opow_iff_right one_lt_omega0] at this
    exact not_le.mp fun q => absurd (this.mpr q) (not_le.mpr l)
  · have hε := step_small hx
    have t : Tight x ⟨x + ω ^ ε, hx⟩ := tight_iff.mpr ⟨ε, rfl⟩
    obtain ⟨δ, e⟩ := tight_iff.mp (tig t)
    have le : (⟨0, (pw_pos ε).trans hε⟩ : Iio α) ≤ ⟨ω ^ ε, hε⟩ := Subtype.mk_le_mk.mpr zero_le
    have d1 := (dist t.1.le le).2.2
    have d2 := (dist le t.1.le).2.2
    simp only [Ordinal.sub_zero, Ordinal.add_sub_cancel, le_refl, true_iff] at d1 d2
    rw [e, hh ε hε, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel, opow_le_opow_iff_right one_lt_omega0] at d1 d2
    rw [e, le_antisymm d1 d2]

/-! ### Isomorphic sets -/

/-- Two sets of points are isomorphic for the order and the two relations. -/
def Iso (S : Set (Iio α)) (S' : Set (Iio β)) : Prop := ∃ f : S ≃o S',
  (∀ x x' y y' : S, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧ ∀ x y : S, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1)

/-- **Two finite closed sets are copies of one pattern iff they are isomorphic.** -/
theorem iso_iff {S : Set (Iio α)} {S' : Set (Iio β)} (hS : S.Finite) (cS : Cl S) :
    (∃ (D : Dat) (c : Fin D.1 → Iio α) (c' : Fin D.1 → Iio β), Good D ∧ Copy D c ∧ Copy D c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ Iso S S' := by
  constructor
  · rintro ⟨D, c, c', G, h, h', rfl, rfl⟩
    let a := (StrictMono.orderIso c h.1).symm.trans (StrictMono.orderIso c' h'.1)
    have ha (i : Fin D.1) : (a ⟨c i, i, rfl⟩).1 = c' i := by
      have : (StrictMono.orderIso c h.1).symm ⟨c i, i, rfl⟩ = i := (StrictMono.orderIso c h.1).symm_apply_apply i
      simp only [a, OrderIso.trans_apply, this]; rfl
    refine ⟨a, ?_, ?_⟩
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ h1 h2
      rw [ha, ha, ha, ha]
      have h1 := h.1.le_iff_le.mp h1; have h2 := h.1.le_iff_le.mp h2
      exact (h.2.1 i j k l h1 h2).symm.trans (h'.2.1 i j k l h1 h2)
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ l
      rw [ha, ha]
      have l := h.1.lt_iff_lt.mp l
      exact (h.2.2 i j l).symm.trans (h'.2.2 i j l)
  · rintro ⟨f, h1, h2⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
    obtain ⟨G, C⟩ := diag_copy hx cS
    let x' : Fin n → Iio β := fun i => (f ⟨x i, i, rfl⟩).1
    refine ⟨diag x, x, x', G, C, ⟨fun i j l => f.strictMono (show (⟨x i, i, rfl⟩ : Set.range x) < ⟨x j, j, rfl⟩ from hx l), fun i j k l h h' => ?_, fun i j l => ?_⟩, rfl, ?_⟩
    · exact (C.2.1 i j k l h h').trans (h1 ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩ ⟨x k, k, rfl⟩ ⟨x l, l, rfl⟩ (hx.monotone h) (hx.monotone h'))
    · exact (C.2.2 i j l).trans (h2 ⟨x i, i, rfl⟩ ⟨x j, j, rfl⟩ (hx l))
    · ext z
      constructor
      · rintro ⟨i, rfl⟩; exact (f _).2
      · intro hz
        obtain ⟨⟨_, i, rfl⟩, e⟩ := f.surjective ⟨z, hz⟩
        exact ⟨i, congrArg Subtype.val e⟩

end

/-! ### The level -/

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def goodCode : Primcodable {D : Dat // Good D} := Primcodable.subtype good_primrec

open Classical in
theorem gval_primrec : letI := goodCode; Primrec (Subtype.val : {D : Dat // Good D} → Dat) :=
  Primrec.subtype_val (hp := good_primrec)

/-- **The calculus of the finite closed sets.** -/
noncomputable def mrp : Level.{u+1, u+1} where
  Pat := {D : Dat // Good D}
  code := goodCode
  size D := D.1.1
  size_comp := letI := goodCode; (Primrec.fst.comp gval_primrec).to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy D _ x := MainBenchMrp.Copy D.1 x
  Emb _ _ g := Scales g

/-- **The representation theorem.** (1) The copies of the patterns are exactly the finite closed sets of points. (2) Two finite closed sets, in any two worlds, are copies of one pattern iff they
are isomorphic for the two relations. (3) A set is a copy of a pattern in one way. (4) Every pattern has a copy in every world α ≥ ω^ω. -/
theorem mrp_rep :
    (∀ (α : Ordinal.{u}) (S : Set (Iio α)), (∃ (D : mrp.{u}.Pat) (c : Fin (mrp.size D) → Iio α), mrp.Copy D α c ∧ Set.range c = S) ↔ S.Finite ∧ Cl S) ∧
    (∀ (α β : Ordinal.{u}) (S : Set (Iio α)) (S' : Set (Iio β)), S.Finite → Cl S → ((∃ (D : mrp.{u}.Pat) (c : Fin (mrp.size D) → Iio α) (c' : Fin (mrp.size D) → Iio β),
      mrp.Copy D α c ∧ mrp.Copy D β c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ Iso S S')) ∧
    (∀ (α : Ordinal.{u}) (D : mrp.{u}.Pat) (c c' : Fin (mrp.size D) → Iio α), mrp.Copy D α c → mrp.Copy D α c' → Set.range c = Set.range c' → c = c') ∧
    ∀ (α : Ordinal.{u}) (D : mrp.{u}.Pat), ω ^ (ω : Ordinal.{u}) ≤ α → mrp.Occurs D α := by
  refine ⟨fun α S => ⟨?_, ?_⟩, fun α β S S' hS cS => ?_, fun α D c c' h h' e => ?_, fun α D h => ?_⟩
  · rintro ⟨D, c, h, rfl⟩; exact ⟨Set.finite_range c, copy_cl D.2 h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple h1
    exact ⟨⟨diag x, (diag_copy hx h2).1⟩, x, (diag_copy hx h2).2, rfl⟩
  · rw [← iso_iff hS cS]
    exact ⟨fun ⟨D, c, c', h⟩ => ⟨D.1, c, c', D.2, h⟩, fun ⟨D, c, c', G, h⟩ => ⟨⟨D, G⟩, c, c', h⟩⟩
  · exact (h.1.range_inj h'.1).mp e
  · exact (occurs_iff D.2 (rankOf_spec D.2)).mpr fun i _ => (pl_dl _ i).trans_le h

theorem mrp_least (D : mrp.{u}.Pat) (α : Ordinal.{u}) (o : mrp.Occurs D α) : ∃ c, mrp.LeastCopy D α c ∧ ∀ i, (c i).1 = pl (rankOf D.1) i.val := by
  obtain ⟨x, h⟩ := o
  obtain ⟨b, h1, -⟩ := copy_least D.2 (rankOf_spec D.2) h
  refine ⟨fun i => ⟨pl (rankOf D.1) i.val, b i⟩, ⟨h1, fun d hd i => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, _, h3⟩ := copy_least D.2 (rankOf_spec D.2) hd
  exact h3 i

theorem mrp_uniform : mrp.{u}.Uniform := by
  letI := goodCode
  refine ⟨fun p => leB ((rankOf p.1.1.1).take p.1.2) ((rankOf p.2.1.1).take p.2.2), ?_, fun w D D' o o' => ?_⟩
  · have v {f : (mrp.{u}.Pat × ℕ) × (mrp.{u}.Pat × ℕ) → mrp.{u}.Pat × ℕ} (hf : Primrec f) : Primrec fun p => (rankOf (f p).1.1).take (f p).2 :=
      Primrec.list_take.comp (Primrec.snd.comp hf) (rankOf_primrec.comp (gval_primrec.comp (Primrec.fst.comp hf)))
    exact (leB_primrec.comp (v Primrec.fst) (v Primrec.snd)).to_comp
  · obtain ⟨c, hc, ec⟩ := mrp_least D w o
    obtain ⟨d, hd, ed⟩ := mrp_least D' w o'
    refine ⟨c, d, hc, hd, fun i j => ?_⟩
    change _ ↔ (c i).1 ≤ (d j).1
    rw [ec, ed]
    exact leB_iff cast_strict _ _

/-- In every world it is decidable which patterns occur. -/
theorem mrp_occ (α : Ordinal.{u}) : mrp.{u}.Occ α := by
  classical
  letI := goodCode
  by_cases h : ω ^ (ω : Ordinal.{u}) ≤ α
  · exact computablePred_of (Computable.const true) fun D => iff_of_true rfl (mrp_rep.2.2.2 α D h)
  · obtain ⟨A, hA⟩ := MainMeasCalc.exists_val α (not_le.mp h)
    rw [← sm_val] at hA
    have R : PrimrecPred fun D : Dat => ∀ i < D.1, leB ((rankOf D).take i ++ [0]) A = true :=
      pr_all_lt (P := fun (D : Dat) i => leB ((rankOf D).take i ++ [0]) A = true) Primrec.fst (Primrec.eq.comp (leB_primrec.comp (Primrec.list_append.comp
        (Primrec.list_take.comp Primrec.snd (rankOf_primrec.comp Primrec.fst)) (Primrec.const [0])) (Primrec.const A)) (Primrec.const true))
    obtain ⟨_, k⟩ := R
    refine computablePred_of (k.comp gval_primrec).to_comp fun D => decide_eq_true_iff.trans (Iff.trans ?_ (occurs_iff D.2 (rankOf_spec D.2)).symm)
    refine forall₂_congr fun i _ => ?_
    rw [leB_iff cast_strict.{u}, sm_app, hA]
    simp [sm, plc, ← Order.succ_eq_add_one]

/-- **The level passes the five parts of the test, for all ordinals.** -/
theorem mrp_passes : mrp.{u}.Passes :=
  Level.passes_of mrp_occ mrp_uniform fun _ _ g =>
    ⟨fun H => (scales_iff g).mpr fun D G c hc => H ⟨D, G⟩ c hc, fun H D _ hc => scales_copy H D.2 hc⟩

/-! ### Kinds of patterns -/

/-- The level is one of a finite language: order, `Easier` and `Tight` (written with four places each). -/
theorem mrp_lang : mrp.{u}.OfLang ⟨Fin 3, fun _ => 4⟩ := by
  refine ⟨fun (w : Ordinal.{u}) s (y : Fin 4 → Iio w) => if s = 0 then y 0 < y 1 else if s = 1 then Easier (y 0) (y 1) (y 2) (y 3) else Tight (y 0) (y 1), fun _ => True,
    fun D s (y : Fin 4 → Fin D.1.1) => if s = 0 then y 0 < y 1 else if s = 1 then y 0 ≤ y 1 ∧ y 2 ≤ y 3 ∧ ((y 0).val, (y 1).val, (y 2).val, (y 3).val) ∈ D.1.2.1
      else y 0 < y 1 ∧ ((y 0).val, (y 1).val) ∈ D.1.2.2,
    fun D s (y : Fin 4 → Fin D.1.1) => if s = 0 then False else if s = 1 then y 0 ≤ y 1 ∧ y 2 ≤ y 3 ∧ ((y 0).val, (y 1).val, (y 2).val, (y 3).val) ∉ D.1.2.1
      else y 0 < y 1 ∧ ((y 0).val, (y 1).val) ∉ D.1.2.2, fun D w c => ?_⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨trivial, fun s y => ?_⟩
    fin_cases s
    · exact ⟨fun l => h0 l, fun f => f.elim⟩
    · exact ⟨fun ⟨a, b, m⟩ => (h1 _ _ _ _ a b).mp m, fun ⟨a, b, m⟩ k => m ((h1 _ _ _ _ a b).mpr k)⟩
    · exact ⟨fun ⟨a, m⟩ => (h2 _ _ a).mp m, fun ⟨a, m⟩ k => m ((h2 _ _ a).mpr k)⟩
  · rintro ⟨-, H⟩
    refine ⟨fun i j l => (H 0 ![i, j, j, j]).1 l, fun i j k l a b => ⟨fun m => (H 1 ![i, j, k, l]).1 ⟨a, b, m⟩, fun k' => ?_⟩,
      fun i j a => ⟨fun m => (H 2 ![i, j, j, j]).1 ⟨a, m⟩, fun k' => ?_⟩⟩
    · by_contra m; exact (H 1 ![i, j, k, l]).2 ⟨a, b, m⟩ k'
    · by_contra m; exact (H 2 ![i, j, j, j]).2 ⟨a, m⟩ k'

/-- **Finitely many kinds for each size.** -/
theorem mrp_few : mrp.{u}.Few := mrp_lang.few

end LogicUnity.CrossRepo.MainBenchMrp
