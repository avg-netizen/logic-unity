import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitClub

/-!
# The number of elements of a level

`few_lev`: if Ω is infinite and a has at most |Ω| elements, then L_a[V] is contained in the range of a function on Ω.
`sets_small`, `funs_small`: so at most |Ω| many subsets of κ and functions κ → κ are elements of L_a[V], for Ω of type κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal FirstOrder
open Rel

set_option autoImplicit false

universe u

/-- S has at most as many elements as Ω. -/
def Few (Ω : Type u) (S : Set ZFSet.{u}) : Prop := ∃ g : Ω → ZFSet.{u}, S ⊆ range g

theorem few_of_rel {Ω T : Type u} [Nonempty Ω] (h : #T ≤ #Ω) (R : T → ZFSet.{u} → Prop) (un : ∀ t y z, R t y → R t z → y = z) {S : Set ZFSet.{u}}
    (hS : ∀ y ∈ S, ∃ t, R t y) : Few Ω S := by
  classical
  obtain ⟨i⟩ : Nonempty (T ↪ Ω) := h
  refine ⟨fun w => if k : ∃ y t, i t = w ∧ R t y then k.choose else ∅, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := hS y hy
  have k : ∃ y t', i t' = i t ∧ R t' y := ⟨y, t, rfl, ht⟩
  refine ⟨i t, ?_⟩
  change (if k : ∃ y t', i t' = i t ∧ R t' y then k.choose else ∅) = y
  rw [dif_pos k]
  obtain ⟨t', e, r⟩ := k.choose_spec
  rw [i.injective e] at r
  exact un _ _ _ r ht

/-- The definable subsets. -/
theorem few_def {Ω : Type u} [Infinite Ω] {V X : Set ZFSet.{u}} (h : Few Ω X) : Few Ω (Def V X) := by
  obtain ⟨g, hg⟩ := h
  let T := Σ n : ℕ, F (n+1) × (Fin n → Ω)
  have card : #T ≤ #Ω := by
    let j : T → (Σ n, F n) × List Ω := fun t => (⟨t.1+1, t.2.1⟩, List.ofFn t.2.2)
    have hj : Function.Injective j := by
      rintro ⟨n, φ, q⟩ ⟨m, ψ, q'⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
      have e0 : n = m := by simpa [j] using congrArg Sigma.fst e1
      subst e0
      have e3 : φ = ψ := eq_of_heq (Sigma.mk.inj e1).2
      have e4 : q = q' := List.ofFn_injective e2
      rw [e3, e4]
    refine (mk_le_of_injective hj).trans ?_
    have : Countable (Σ n, F n) := by
      have : Countable (Σ l, Lin.Relations l) := by
        have : Function.Injective fun p : Σ l, Sy l => p.1 := by
          rintro ⟨_, a⟩ ⟨_, b⟩ e
          cases a <;> cases b <;> simp_all
        exact this.countable
      have : Countable (Σ l, Lin.Functions l) := by
        have : IsEmpty (Σ l, Lin.Functions l) := ⟨fun p => Empty.elim p.2⟩
        infer_instance
      have : Countable Lin.Symbols := by unfold Language.Symbols; infer_instance
      infer_instance
    rw [mk_prod, mk_list_eq_mk]
    refine (mul_le_max _ _).trans (max_le (max_le ?_ ?_) (aleph0_le_mk Ω))
    · exact (lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr this)).trans (aleph0_le_mk Ω)
    · simp
  refine few_of_rel card (fun t y => ∃ p : Fin t.1 → X, (∀ i, g (t.2.2 i) = (p i).1) ∧
    ∀ z, z ∈ y ↔ ∃ h : z ∈ X, In' V X t.2.1 (Fin.snoc p ⟨z, h⟩)) ?_ ?_
  · rintro t y z ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩
    have : p = p' := funext fun i => Subtype.ext ((h1 i).symm.trans (h1' i))
    subst this
    exact ZFSet.ext fun w => (h2 w).trans (h2' w).symm
  · rintro y ⟨n, φ, p, e⟩
    choose q hq using fun i => hg (p i).2
    exact ⟨⟨n, φ, q⟩, p, hq, e⟩

/-- **The levels are small.** -/
theorem few_lev {Ω : Type u} [Infinite Ω] (V : Set ZFSet.{u}) (a : Ordinal.{u}) (ha : a.card ≤ #Ω) : Few Ω (Lev V a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    choose g hg using fun b : a.ToType =>
      few_def (V := V) (ih (ToType.mk.symm b).1 (ToType.mk.symm b).2 ((Ordinal.card_le_card (ToType.mk.symm b).2.le).trans ha))
    refine few_of_rel (T := a.ToType × Ω) ?_ (fun t y => g t.1 t.2 = y) (fun t y z h k => h.symm.trans k) fun y hy => ?_
    · rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_toType]
      exact mul_le_of_le (aleph0_le_mk Ω) ha le_rfl
    · obtain ⟨b, hb, m⟩ := mem_lev.mp hy
      obtain ⟨w, e⟩ := hg (ToType.mk ⟨b, hb⟩) (by simpa using m)
      exact ⟨(_, w), e⟩

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}

/-- The subsets of κ in L_a[V], as subsets of Ω. -/
def setsIn (c : A) (V : Set ZFSet.{u}) (a : Ordinal.{u}) : Set (Set (Iio c)) := {X | os (place c) (im c X) ∈ Lev V a}

/-- The functions κ → κ in L_a[V], as functions on Ω. -/
def funsIn (c : A) (V : Set ZFSet.{u}) (a : Ordinal.{u}) : Set (Iio c → Iio c) := {f | ∃ y ∈ Lev V a, Gr y fun s => f (s 0)}

theorem oim_inj {X Y : Set (Iio c)} (e : os (place c) (im c X) = os (place c) (im c Y)) : X = Y := by
  have key (X : Set (Iio c)) (x : Iio c) : (place x.1).toZFSet ∈ os (place c) (im c X) ↔ x ∈ X := by
    rw [mem_oim]; exact ⟨fun ⟨y, hy, e⟩ => zpl_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  ext x; rw [← key X, ← key Y, e]

theorem sets_small [Infinite (Iio c)] (V : Set ZFSet.{u}) (a : Ordinal.{u}) (ha : a.card ≤ #(Iio c)) : #(setsIn c V a) ≤ #(Iio c) := by
  obtain ⟨g, hg⟩ := few_lev (Ω := Iio c) V a ha
  choose w hw using fun X : setsIn c V a => hg X.2
  exact mk_le_of_injective (f := w) fun X Y e => Subtype.ext (oim_inj ((hw X).symm.trans ((congrArg g e).trans (hw Y))))

theorem funs_small [Infinite (Iio c)] (V : Set ZFSet.{u}) (a : Ordinal.{u}) (ha : a.card ≤ #(Iio c)) : #(funsIn c V a) ≤ #(Iio c) := by
  obtain ⟨g, hg⟩ := few_lev (Ω := Iio c) V a ha
  choose y h1 h2 using fun f : funsIn c V a => f.2
  choose w hw using fun f : funsIn c V a => hg (h1 f)
  refine mk_le_of_injective (f := w) fun f f' e => Subtype.ext (funext fun x => ?_)
  have e : y f = y f' := (hw f).symm.trans ((congrArg g e).trans (hw f'))
  have := ((h2 f).at x (f.1 x)).mpr rfl
  rw [e] at this
  exact (((h2 f').at x (f.1 x)).mp this).symm

end

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.sets_small
#print axioms LogicUnity.CrossRepo.MainCoitPart.funs_small
