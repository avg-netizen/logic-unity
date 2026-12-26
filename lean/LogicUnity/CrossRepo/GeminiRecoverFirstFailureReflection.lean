import LogicUnity.CrossRepo.CodexRecoverDivision

/-!
# Definable order-type reflection and epsilon-numberhood at a first RECOVER failure

Extending `CodexRecoverDivision` on rows 12 and 24 (`Full z z'` and `Two z z'`):
1. Any strictly increasing map `f : O → O` equivariant under all generated words preserves
   `Copies z z' ord`.
2. For any parameter-free `Form`-definable ordinal property `φ` in `V_o` and any ordinal `x : O`
   satisfying `φ`, the order type `β = predType (OrdPred φ) x` of `{γ < x | φ(γ)}` has the exact
   same ordered profile as `x` under all words. Hence at a least failing ordinal `x` of either
   `Two z z'` or `Full z z'`, every parameter-free `Form`-definable property holding at `x`
   reflects to full order type (`predType (OrdPred φ) x = x.val`), and no parameter-free
   `Form`-definable ordinal can be a least failure.
3. Positive additive principality (`0 < γ ∧ IsPrincipal (· + ·) γ`) is parameter-free
   `Form`-definable via coded increasing maps into `[α, δ)`. Applying reflection to
   `CodexRecoverDivision.first_two` proves that every least failing ordinal `x` of `Two z z'`
   is an epsilon number (`ω ^ x = x`), hence multiplicatively and exponentially principal, and
   satisfies `t ^ x = x` for its self-projection `t = proj z z x`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitRoots
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'
variable {ord : Bool}

/-! ## 1. General equivariant strict-monotone descent -/

/-- Any strictly increasing map on `O` that commutes with all word actions preserves `Copies`. -/
theorem copies_of_equivariant (z : Self ho) (z' : Self ho') (f : O → O)
    (hf : StrictMono f) (heq : ∀ (w : Code) (α : O), atPoint z w (f α) = f (atPoint z w α))
    {α : O} (hα : Copies z z' ord α) : Copies z z' ord (f α) := by
  intro W hW
  obtain ⟨y, hy⟩ := hα W hW
  refine ⟨y, fun a ha b hb => ?_⟩
  rw [heq a α, heq b α, hf.injective.eq_iff, hf.lt_iff_lt]
  exact hy a ha b hb

/-! ## 2. Parameter-free `Form`-definable ordinal predicates and order-type enumeration -/

/-- The ordinal predicate on `Set.Iio o` defined by a unary `Form` over `(V_o, hierarchy o)`. -/
def OrdPred (φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop) (α : O) : Prop :=
  φ ![levels o α] (fun _ => hierarchy o)

theorem ordPred_act (z : Self ho) {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (w : Code) (α : O) :
    OrdPred φ (atPoint z w α) ↔ OrdPred φ α := by
  unfold OrdPred
  have tr := Strong.form (word z w).prop hφ ![levels o α]
  have hvec : (word z w).val.val ∘ ![levels o α] = ![levels o (atPoint z w α)] := by
    funext i
    fin_cases i
    exact (Horizon.point_index (word z w).val α).symm
  rw [hvec] at tr
  exact tr.symm

/-- `c` codes a strictly increasing bijection from `β` onto `{v < x | φ(v)}` inside `L`. -/
def IsEnum (φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop)
    (L : Universe o) (x β c : Space o) : Prop :=
  (∀ u, belongs L u → objMem u β →
    ∃ v, belongs L v ∧ objMem v x ∧ φ ![v] (fun _ => L) ∧ Hierarchy.read c u = v) ∧
  (∀ u₁ u₂ v₁ v₂, belongs L u₁ → belongs L u₂ → objMem u₁ β → objMem u₂ β →
    objMem u₁ u₂ → Hierarchy.read c u₁ = v₁ → Hierarchy.read c u₂ = v₂ → objMem v₁ v₂) ∧
  (∀ v, belongs L v → objMem v x → φ ![v] (fun _ => L) →
    ∃ u, belongs L u ∧ objMem u β ∧ Hierarchy.read c u = v)

private theorem form_single {I J : Type}
    {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (i : I) (l : J) :
    Form (o := o) (I := I) (J := J) (fun x y => φ ![x i] (fun _ => y l)) := by
  refine Form.congr (Form.rename hφ (fun _ => i) (fun _ => l)) ?_
  intro x y
  have hx : x ∘ (fun _ : Fin 1 => i) = ![x i] := by
    funext k; fin_cases k; rfl
  rw [hx]
  rfl

theorem isEnum_form {I J : Type}
    {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (l : J) (ix iβ ic : I) :
    Form (o := o) (I := I) (J := J) (fun x y => IsEnum φ (y l) (x ix) (x iβ) (x ic)) := by
  unfold IsEnum
  refine Form.conj ?_ (Form.conj ?_ ?_)
  · apply Form.allObj
    apply Form.imp (Form.hold l (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl iβ))
    apply Form.exObj
    refine Form.conj (Form.hold l (Sum.inr ()))
      (Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl ix)))
        (Form.conj (form_single hφ (Sum.inr ()) l)
          (Form.value (Sum.inl (Sum.inl ic)) (Sum.inl (Sum.inr ())) (Sum.inr ()))))
  · apply Form.allObj
    apply Form.allObj
    apply Form.allObj
    apply Form.allObj
    apply Form.imp (Form.hold l (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
    apply Form.imp (Form.hold l (Sum.inl (Sum.inl (Sum.inr ()))))
    apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl iβ)))))
    apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl iβ)))))
    apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))))
    apply Form.imp (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl ic)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ())))
    apply Form.imp (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl ic)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
    exact Form.member (Sum.inl (Sum.inr ())) (Sum.inr ())
  · apply Form.allObj
    apply Form.imp (Form.hold l (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl ix))
    apply Form.imp (form_single hφ (Sum.inr ()) l)
    apply Form.exObj
    refine Form.conj (Form.hold l (Sum.inr ()))
      (Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl iβ)))
        (Form.value (Sum.inl (Sum.inl ic)) (Sum.inr ()) (Sum.inl (Sum.inr ()))))

/-- The `Type u` model of `{γ < x | P γ}` realized as a subtype of `x.val.ToType`. -/
abbrev BelowPred (P : O → Prop) (x : O) : Type u :=
  {a : x.val.ToType // P ⟨Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a,
    ((Ordinal.typein_lt_type _ a).trans_eq (Ordinal.type_toType x.val)).trans x.prop⟩}

private noncomputable def belowVal {P : O → Prop} {x : O} (a : BelowPred P x) : O :=
  ⟨Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a.val,
    ((Ordinal.typein_lt_type _ a.val).trans_eq (Ordinal.type_toType x.val)).trans x.prop⟩

private theorem belowVal_lt {P : O → Prop} {x : O} (a : BelowPred P x) : belowVal a < x :=
  (Ordinal.typein_lt_type _ a.val).trans_eq (Ordinal.type_toType x.val)

private theorem belowVal_lt_iff {P : O → Prop} {x : O} {a b : BelowPred P x} :
    belowVal a < belowVal b ↔ a < b :=
  Ordinal.typein_lt_typein ((· < ·) : x.val.ToType → x.val.ToType → Prop)

private theorem belowVal_inj {P : O → Prop} {x : O} {a b : BelowPred P x}
    (h : belowVal a = belowVal b) : a = b :=
  Subtype.ext ((Ordinal.typein_inj ((· < ·) : x.val.ToType → x.val.ToType → Prop)).mp (congrArg Subtype.val h))

/-- The order type of `{γ < x | P γ}` as an `Ordinal.{u}`. -/
noncomputable def predType (P : O → Prop) (x : O) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : BelowPred P x → BelowPred P x → Prop)

theorem predType_le (P : O → Prop) (x : O) : predType P x ≤ x.val := by
  let f : ((· < ·) : BelowPred P x → BelowPred P x → Prop) ↪r
      ((· < ·) : x.val.ToType → x.val.ToType → Prop) :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  have hle : Ordinal.type ((· < ·) : BelowPred P x → BelowPred P x → Prop) ≤
      Ordinal.type ((· < ·) : x.val.ToType → x.val.ToType → Prop) :=
    RelEmbedding.ordinal_type_le f
  simpa [predType, Ordinal.type_toType] using hle

/-- The order type of `{γ < x | P γ}` as an element of `Set.Iio o`. -/
noncomputable def predTypeO (P : O → Prop) (x : O) : O :=
  ⟨predType P x, (predType_le P x).trans_lt x.prop⟩

theorem exists_isEnum (ho : IsSuccPrelimit o)
    (φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop) (x : O) :
    ∃ c : Space o, IsEnum φ (hierarchy o) (levels o x) (levels o (predTypeO (OrdPred φ) x)) c := by
  let P := OrdPred φ
  let β := predTypeO P x
  let enumB := Ordinal.enum ((· < ·) : BelowPred P x → BelowPred P x → Prop)
  let F : Space o → Space o := fun u =>
    if h : ∃ α : O, α < β ∧ u = levels o α then
      levels o (belowVal (enumB ⟨(Classical.choose h).val, (Classical.choose_spec h).1⟩))
    else u
  have hF_eval (α : O) (hα : α < β) :
      F (levels o α) = levels o (belowVal (enumB ⟨α.val, hα⟩)) := by
    have hex : ∃ α' : O, α' < β ∧ levels o α = levels o α' := ⟨α, hα, rfl⟩
    simp only [F, dif_pos hex]
    have hEq : Classical.choose hex = α := (levels o).injective (Classical.choose_spec hex).2.symm
    congr 2
    exact congrArg enumB (Subtype.ext (congrArg (fun t : O => t.val) hEq))
  obtain ⟨c, hc⟩ := graph_code ho β x F (by
    intro u hu
    by_cases h : ∃ α : O, α < β ∧ u = levels o α
    · obtain ⟨α, hα, rfl⟩ := h
      rw [hF_eval α hα]
      exact level_lt.mpr (belowVal_lt _)
    · simp only [F, dif_neg h]
      exact rank_lt.mpr ((rank_lt.mp hu).trans_le (predType_le P x)))
  have hread (α : O) (hα : α < β) :
      Hierarchy.read c (levels o α) = levels o (belowVal (enumB ⟨α.val, hα⟩)) :=
    (hc (levels o α) (level_lt.mpr hα)).trans (hF_eval α hα)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u hu hlt
    obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
    have hα : α < β := level_lt.mp hlt
    refine ⟨levels o (belowVal (enumB ⟨α.val, hα⟩)), in_hierarchy.mpr ⟨_, rfl⟩,
      level_lt.mpr (belowVal_lt _), (enumB ⟨α.val, hα⟩).prop, hread α hα⟩
  · intro u₁ u₂ v₁ v₂ hu₁ hu₂ hlt₁ hlt₂ hlt12 hr₁ hr₂
    obtain ⟨α₁, rfl⟩ := in_hierarchy.mp hu₁
    obtain ⟨α₂, rfl⟩ := in_hierarchy.mp hu₂
    have hα₁ : α₁ < β := level_lt.mp hlt₁
    have hα₂ : α₂ < β := level_lt.mp hlt₂
    have h12 : (⟨α₁.val, hα₁⟩ : Set.Iio β.val) < ⟨α₂.val, hα₂⟩ := level_lt.mp hlt12
    rw [← hr₁, ← hr₂, hread α₁ hα₁, hread α₂ hα₂]
    exact level_lt.mpr (belowVal_lt_iff.mpr (Ordinal.enum_lt_enum.mpr h12))
  · intro v hv hlt hP
    obtain ⟨γ, rfl⟩ := in_hierarchy.mp hv
    have hγ : γ.val < Ordinal.type ((· < ·) : x.val.ToType → x.val.ToType → Prop) :=
      (show γ.val < x.val from level_lt.mp hlt).trans_eq (Ordinal.type_toType x.val).symm
    let a0 : x.val.ToType := Ordinal.enum ((· < ·) : x.val.ToType → x.val.ToType → Prop) ⟨γ.val, hγ⟩
    have ha0_val : Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0 = γ.val :=
      Ordinal.typein_enum _ hγ
    let a : BelowPred P x := ⟨a0, by
      have heq : (⟨Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0,
        ((Ordinal.typein_lt_type _ a0).trans_eq (Ordinal.type_toType x.val)).trans x.prop⟩ : O) = γ :=
        Subtype.ext ha0_val
      rwa [heq]⟩
    have hti : Ordinal.typein ((· < ·) : BelowPred P x → BelowPred P x → Prop) a < β.val :=
      Ordinal.typein_lt_type _ a
    let α : O := ⟨Ordinal.typein ((· < ·) : BelowPred P x → BelowPred P x → Prop) a, hti.trans β.prop⟩
    refine ⟨levels o α, in_hierarchy.mpr ⟨α, rfl⟩, level_lt.mpr hti, ?_⟩
    rw [hread α hti]
    have henum : enumB ⟨α.val, hti⟩ = a := Ordinal.enum_typein _ a
    rw [henum]
    congr 1
    exact Subtype.ext ha0_val

theorem isEnum_unique_type {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    {x β : O} {c : Space o}
    (h : IsEnum φ (hierarchy o) (levels o x) (levels o β) c) :
    β.val = predType (OrdPred φ) x := by
  have ex_val (u : β.val.ToType) :
      ∃ a : BelowPred (OrdPred φ) x,
        Hierarchy.read c (levels o ⟨Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u,
          ((Ordinal.typein_lt_type _ u).trans_eq (Ordinal.type_toType β.val)).trans β.prop⟩) =
          levels o (belowVal a) := by
    have hlt_u : Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u < β.val :=
      (Ordinal.typein_lt_type _ u).trans_eq (Ordinal.type_toType β.val)
    obtain ⟨v, hv, hlt, hφ, hr⟩ := h.1
      (levels o ⟨Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u, hlt_u.trans β.prop⟩)
      (in_hierarchy.mpr ⟨_, rfl⟩) (level_lt.mpr hlt_u)
    obtain ⟨γ, rfl⟩ := in_hierarchy.mp hv
    have hγ : γ.val < Ordinal.type ((· < ·) : x.val.ToType → x.val.ToType → Prop) :=
      (show γ.val < x.val from level_lt.mp hlt).trans_eq (Ordinal.type_toType x.val).symm
    let a0 : x.val.ToType := Ordinal.enum ((· < ·) : x.val.ToType → x.val.ToType → Prop) ⟨γ.val, hγ⟩
    have ha0 : Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0 = γ.val :=
      Ordinal.typein_enum _ hγ
    refine ⟨⟨a0, ?_⟩, ?_⟩
    · have heq : (⟨Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0,
        ((Ordinal.typein_lt_type _ a0).trans_eq (Ordinal.type_toType x.val)).trans x.prop⟩ : O) = γ :=
        Subtype.ext ha0
      rwa [heq]
    · convert hr using 2
      exact Subtype.ext ha0
  choose g hg using ex_val
  have hg_lt {u₁ u₂ : β.val.ToType} (hu : u₁ < u₂) : g u₁ < g u₂ := by
    have h1 := (Ordinal.typein_lt_type _ u₁).trans_eq (Ordinal.type_toType β.val)
    have h2 := (Ordinal.typein_lt_type _ u₂).trans_eq (Ordinal.type_toType β.val)
    have h12 : Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u₁ <
        Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u₂ :=
      (Ordinal.typein_lt_typein _).mpr hu
    have hlt := h.2.1 _ _ _ _
      (in_hierarchy.mpr ⟨_, rfl⟩) (in_hierarchy.mpr ⟨_, rfl⟩)
      (level_lt.mpr h1) (level_lt.mpr h2) (level_lt.mpr h12) (hg u₁) (hg u₂)
    exact belowVal_lt_iff.mp (level_lt.mp hlt)
  have hg_strict : StrictMono g := fun _ _ hu => hg_lt hu
  have hg_surj : Function.Surjective g := by
    intro a
    obtain ⟨u, hu, hlt, hr⟩ := h.2.2 (levels o (belowVal a))
      (in_hierarchy.mpr ⟨_, rfl⟩) (level_lt.mpr (belowVal_lt a)) a.prop
    obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
    have hα : α.val < Ordinal.type ((· < ·) : β.val.ToType → β.val.ToType → Prop) :=
      (show α.val < β.val from level_lt.mp hlt).trans_eq (Ordinal.type_toType β.val).symm
    let u0 : β.val.ToType := Ordinal.enum ((· < ·) : β.val.ToType → β.val.ToType → Prop) ⟨α.val, hα⟩
    have hu0 : Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u0 = α.val :=
      Ordinal.typein_enum _ hα
    refine ⟨u0, ?_⟩
    have hgu := hg u0
    have heq : (⟨Ordinal.typein ((· < ·) : β.val.ToType → β.val.ToType → Prop) u0,
        ((Ordinal.typein_lt_type _ u0).trans_eq (Ordinal.type_toType β.val)).trans β.prop⟩ : O) = α :=
      Subtype.ext hu0
    rw [heq] at hgu
    exact belowVal_inj ((levels o).injective (hgu.symm.trans hr))
  let iso : ((· < ·) : β.val.ToType → β.val.ToType → Prop) ≃r
      ((· < ·) : BelowPred (OrdPred φ) x → BelowPred (OrdPred φ) x → Prop) :=
    RelIso.ofSurjective ⟨⟨g, hg_strict.injective⟩, fun {a b} => hg_strict.lt_iff_lt⟩ hg_surj
  have hty := Ordinal.type_eq.mpr ⟨iso⟩
  simpa [predType, Ordinal.type_toType] using hty

theorem predType_act (z : Self ho) {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (w : Code) (x : O) :
    (atPoint z w (predTypeO (OrdPred φ) x)).val = predType (OrdPred φ) (atPoint z w x) := by
  obtain ⟨c, hc⟩ := exists_isEnum ho φ x
  have tr := (Strong.form (word z w).prop
    (isEnum_form hφ () (0 : Fin 3) 1 2)
    ![levels o x, levels o (predTypeO (OrdPred φ) x), c]).mp hc
  have h0 : ((word z w).val.val ∘ ![levels o x, levels o (predTypeO (OrdPred φ) x), c]) 0 =
      levels o (atPoint z w x) := (Horizon.point_index (word z w).val x).symm
  have h1 : ((word z w).val.val ∘ ![levels o x, levels o (predTypeO (OrdPred φ) x), c]) 1 =
      levels o (atPoint z w (predTypeO (OrdPred φ) x)) :=
    (Horizon.point_index (word z w).val (predTypeO (OrdPred φ) x)).symm
  rw [h0, h1] at tr
  exact isEnum_unique_type tr

theorem predType_strictMono_of_pred {P : O → Prop} {x₁ x₂ : O}
    (hP : P x₁) (hlt : x₁ < x₂) : predType P x₁ < predType P x₂ := by
  have hx1 : x₁.val < Ordinal.type ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) :=
    (show x₁.val < x₂.val from hlt).trans_eq (Ordinal.type_toType x₂.val).symm
  let p0 : x₂.val.ToType := Ordinal.enum ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) ⟨x₁.val, hx1⟩
  have hp0 : Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) p0 = x₁.val :=
    Ordinal.typein_enum _ hx1
  let p : BelowPred P x₂ := ⟨p0, by
    have heq : (⟨Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) p0,
        ((Ordinal.typein_lt_type _ p0).trans_eq (Ordinal.type_toType x₂.val)).trans x₂.prop⟩ : O) = x₁ :=
      Subtype.ext hp0
    rwa [heq]⟩
  let toSub : BelowPred P x₁ → {a : BelowPred P x₂ // a < p} := fun a =>
    let ha2 : (belowVal a).val < Ordinal.type ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) :=
      (show (belowVal a).val < x₂.val from (belowVal_lt a).trans hlt).trans_eq (Ordinal.type_toType x₂.val).symm
    let b0 : x₂.val.ToType := Ordinal.enum ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) ⟨(belowVal a).val, ha2⟩
    have hb0 : Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) b0 = (belowVal a).val :=
      Ordinal.typein_enum _ ha2
    let b : BelowPred P x₂ := ⟨b0, by
      have heq : (⟨Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) b0,
          ((Ordinal.typein_lt_type _ b0).trans_eq (Ordinal.type_toType x₂.val)).trans x₂.prop⟩ : O) = belowVal a :=
        Subtype.ext hb0
      rw [heq]
      exact a.prop⟩
    ⟨b, (Ordinal.typein_lt_typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop)).mp
      (hb0.symm ▸ hp0.symm ▸ belowVal_lt a)⟩
  have htoSub_lt {a₁ a₂ : BelowPred P x₁} : toSub a₁ < toSub a₂ ↔ a₁ < a₂ := by
    change (toSub a₁).val < (toSub a₂).val ↔ a₁ < a₂
    rw [← belowVal_lt_iff, ← belowVal_lt_iff]
    have h1 : (belowVal (toSub a₁).val).val = (belowVal a₁).val := Ordinal.typein_enum _ _
    have h2 : (belowVal (toSub a₂).val).val = (belowVal a₂).val := Ordinal.typein_enum _ _
    change (belowVal (toSub a₁).val).val < (belowVal (toSub a₂).val).val ↔ _
    rw [h1, h2]
    rfl
  have htoSub_surj : Function.Surjective toSub := by
    rintro ⟨b, hbp⟩
    have hblt : (belowVal b).val < x₁.val := by
      have h1 : Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) b.val <
          Ordinal.typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop) p0 :=
        (Ordinal.typein_lt_typein ((· < ·) : x₂.val.ToType → x₂.val.ToType → Prop)).mpr hbp
      rwa [hp0] at h1
    have hb1 : (belowVal b).val < Ordinal.type ((· < ·) : x₁.val.ToType → x₁.val.ToType → Prop) :=
      hblt.trans_eq (Ordinal.type_toType x₁.val).symm
    let a0 : x₁.val.ToType := Ordinal.enum ((· < ·) : x₁.val.ToType → x₁.val.ToType → Prop) ⟨(belowVal b).val, hb1⟩
    have ha0 : Ordinal.typein ((· < ·) : x₁.val.ToType → x₁.val.ToType → Prop) a0 = (belowVal b).val :=
      Ordinal.typein_enum _ hb1
    let a : BelowPred P x₁ := ⟨a0, by
      have heq : (⟨Ordinal.typein ((· < ·) : x₁.val.ToType → x₁.val.ToType → Prop) a0,
          ((Ordinal.typein_lt_type _ a0).trans_eq (Ordinal.type_toType x₁.val)).trans x₁.prop⟩ : O) = belowVal b :=
        Subtype.ext ha0
      rw [heq]
      exact b.prop⟩
    refine ⟨a, Subtype.ext (belowVal_inj (Subtype.ext ?_))⟩
    exact (Ordinal.typein_enum _ _).trans ha0
  let seg : PrincipalSeg ((· < ·) : BelowPred P x₁ → BelowPred P x₁ → Prop)
      ((· < ·) : BelowPred P x₂ → BelowPred P x₂ → Prop) :=
    { toFun := fun a => (toSub a).val
      inj' := fun a₁ a₂ h => by
        rcases lt_trichotomy a₁ a₂ with l | rfl | l
        · exact (htoSub_lt.mpr l).ne (Subtype.ext h) |>.elim
        · rfl
        · exact (htoSub_lt.mpr l).ne' (Subtype.ext h) |>.elim
      map_rel_iff' := fun {a b} => htoSub_lt
      top := p
      mem_range_iff_rel' := fun b =>
        ⟨by rintro ⟨a, rfl⟩; exact (toSub a).prop,
         fun hbp => let ⟨a, ha⟩ := htoSub_surj ⟨b, hbp⟩; ⟨a, congrArg Subtype.val ha⟩⟩ }
  exact Ordinal.type_lt_iff.mpr ⟨seg⟩

/-- If `x` satisfies a parameter-free `Form`-definable property `φ`, then `predTypeO (OrdPred φ) x`
has the exact same ordered profile as `x`, so `Copies` transfers from it to `x`. -/
theorem copies_of_predType (z : Self ho) (z' : Self ho')
    {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) {x : O} (hx : OrdPred φ x)
    (hβ : Copies z z' ord (predTypeO (OrdPred φ) x)) :
    Copies z z' ord x := by
  let β := predTypeO (OrdPred φ) x
  have hlt_iff (a b : Code) :
      atPoint z a x < atPoint z b x ↔ atPoint z a β < atPoint z b β := by
    have ha : OrdPred φ (atPoint z a x) := (ordPred_act z hφ a x).mpr hx
    have hb : OrdPred φ (atPoint z b x) := (ordPred_act z hφ b x).mpr hx
    constructor
    · intro h
      change (atPoint z a β).val < (atPoint z b β).val
      rw [predType_act z hφ a x, predType_act z hφ b x]
      exact predType_strictMono_of_pred ha h
    · intro h
      rcases lt_trichotomy (atPoint z a x) (atPoint z b x) with p | p | p
      · exact p
      · exfalso
        have eq : (atPoint z a β).val = (atPoint z b β).val := by
          rw [predType_act z hφ a x, predType_act z hφ b x, p]
        exact h.ne (Subtype.ext eq)
      · exfalso
        have gt : (atPoint z b β).val < (atPoint z a β).val := by
          rw [predType_act z hφ a x, predType_act z hφ b x]
          exact predType_strictMono_of_pred hb p
        exact h.not_gt gt
  have heq_iff (a b : Code) :
      atPoint z a x = atPoint z b x ↔ atPoint z a β = atPoint z b β := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
      hlt_iff a b, hlt_iff b a]
  intro W hW
  obtain ⟨y, hy⟩ := hβ W hW
  refine ⟨y, fun a ha b hb => ⟨(heq_iff a b).trans (hy a ha b hb).1, fun ho' =>
    (hlt_iff a b).trans ((hy a ha b hb).2 ho')⟩⟩

/-- **First-Failure Reflection Theorem**: at any least failing ordinal `x` of `Two z z'` or
`Full z z'`, every parameter-free `Form`-definable ordinal property holding at `x` reflects
to full order type below `x`. -/
theorem first_failure_reflects_orderType (z : Self ho) (z' : Self ho')
    {x : O} (fail : ¬ Copies z z' ord x) (less : ∀ y < x, Copies z z' ord y)
    {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (hx : OrdPred φ x) :
    predType (OrdPred φ) x = x.val := by
  refine le_antisymm (predType_le (OrdPred φ) x) (le_of_not_gt fun hlt => ?_)
  exact fail (copies_of_predType z z' hφ hx (less (predTypeO (OrdPred φ) x) hlt))

/-- No parameter-free `Form`-definable ordinal can be a least failing ordinal of `Two z z'`
or `Full z z'`. -/
theorem first_failure_not_definable (z : Self ho) (z' : Self ho')
    {x : O} (fail : ¬ Copies z z' ord x) (less : ∀ y < x, Copies z z' ord y)
    (pos : 0 < x.val) {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) :
    ¬ (OrdPred φ x ∧ ∀ γ : O, OrdPred φ γ → γ = x) := by
  rintro ⟨hx, huniq⟩
  have hfull := first_failure_reflects_orderType z z' fail less hφ hx
  have hempty : IsEmpty (BelowPred (OrdPred φ) x) :=
    ⟨fun a => (belowVal_lt a).ne (huniq (belowVal a) a.prop)⟩
  have hzero : predType (OrdPred φ) x = 0 :=
    Ordinal.type_eq_zero_of_empty ((· < ·) : BelowPred (OrdPred φ) x → BelowPred (OrdPred φ) x → Prop)
  exact pos.ne' (hfull.symm.trans hzero)

/-! ## 3. Positive additive principality is parameter-free `Form`-definable -/

/-- `0 < γ` and for all `α, β < γ` there is `δ < γ` and a strictly increasing map `c : β → [α, δ)`. -/
def PosPrincipalAdd (L : Universe o) (γ : Space o) : Prop :=
  (∃ z, belongs L z ∧ objMem z γ) ∧
  ∀ α β, belongs L α → belongs L β → objMem α γ → objMem β γ →
    ∃ δ c, belongs L δ ∧ objMem δ γ ∧
      (∀ u, belongs L u → objMem u β →
        ∃ v, belongs L v ∧ ¬ objMem v α ∧ objMem v δ ∧ Hierarchy.read c u = v) ∧
      (∀ u₁ u₂ v₁ v₂, belongs L u₁ → belongs L u₂ → objMem u₁ β → objMem u₂ β →
        objMem u₁ u₂ → Hierarchy.read c u₁ = v₁ → Hierarchy.read c u₂ = v₂ → objMem v₁ v₂)

theorem posPrincipalAdd_form :
    Form (o := o) (I := Fin 1) (J := Unit) (fun x y => PosPrincipalAdd (y ()) (x 0)) := by
  unfold PosPrincipalAdd
  apply Form.conj
  · apply Form.exObj
    exact Form.conj (Form.hold () (Sum.inr ())) (Form.member (Sum.inr ()) (Sum.inl 0))
  · apply Form.allObj
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inl (Sum.inr ())))
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl 0)))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 0)))
    apply Form.exObj
    apply Form.exObj
    refine Form.conj (Form.hold () (Sum.inl (Sum.inr ())))
      (Form.conj (Form.member (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))))
        (Form.conj ?_ ?_))
    · apply Form.allObj
      apply Form.imp (Form.hold () (Sum.inr ()))
      apply Form.imp (Form.member (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
      apply Form.exObj
      exact Form.conj (Form.hold () (Sum.inr ()))
        (Form.conj (Form.neg (Form.member (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))
          (Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
            (Form.value (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))
    · apply Form.allObj
      apply Form.allObj
      apply Form.allObj
      apply Form.allObj
      apply Form.imp (Form.hold () (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))
      apply Form.imp (Form.hold () (Sum.inl (Sum.inl (Sum.inr ()))))
      apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))
      apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))
      apply Form.imp (Form.member (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))))
      apply Form.imp (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ())))
      apply Form.imp (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
      exact Form.member (Sum.inl (Sum.inr ())) (Sum.inr ())

private theorem add_le_of_strictMono_map {α β δ : Ordinal.{u}}
    (f : Set.Iio β → Ordinal.{u})
    (hlo : ∀ u, α ≤ f u) (hhi : ∀ u, f u < δ)
    (hmono : ∀ u₁ u₂, u₁ < u₂ → f u₁ < f u₂) :
    α + β ≤ max α δ := by
  have hstep : ∀ u : Set.Iio β, α + u.val ≤ f u := by
    intro u
    induction u using WellFoundedLT.induction with
    | ind u ih =>
      refine le_of_forall_lt fun t ht => ?_
      rcases lt_or_ge t α with hta | hat
      · exact hta.trans_le (hlo u)
      · have hwu : t - α < u.val := by
          have hsub := Ordinal.add_sub_cancel_of_le hat
          rw [← hsub] at ht
          exact (Ordinal.isNormal_add_right α).strictMono.lt_iff_lt.mp ht
        have hle := ih ⟨t - α, hwu.trans u.prop⟩ hwu
        rw [Ordinal.add_sub_cancel_of_le hat] at hle
        exact hle.trans_lt (hmono ⟨t - α, hwu.trans u.prop⟩ u hwu)
  refine le_of_forall_lt fun t ht => ?_
  rcases lt_or_ge t α with hta | hat
  · exact hta.trans_le (le_max_left _ _)
  · have hsub : t - α < β := by
      have := Ordinal.add_sub_cancel_of_le hat
      rw [← this] at ht
      exact (Ordinal.isNormal_add_right α).strictMono.lt_iff_lt.mp ht
    have hle := hstep ⟨t - α, hsub⟩
    rw [Ordinal.add_sub_cancel_of_le hat] at hle
    exact (hle.trans_lt (hhi ⟨t - α, hsub⟩)).trans_le (le_max_right _ _)

theorem posPrincipalAdd_iff (ho : IsSuccPrelimit o) (γ : O) :
    PosPrincipalAdd (hierarchy o) (levels o γ) ↔ 0 < γ.val ∧ Ordinal.IsPrincipal (· + ·) γ.val := by
  constructor
  · rintro ⟨⟨z₀, hz₀, hlt₀⟩, hclose⟩
    obtain ⟨γ₀, rfl⟩ := in_hierarchy.mp hz₀
    have hpos : 0 < γ.val := bot_le.trans_lt (level_lt.mp hlt₀)
    refine ⟨hpos, fun a b ha hb => ?_⟩
    let α : O := ⟨a, ha.trans γ.prop⟩
    let β : O := ⟨b, hb.trans γ.prop⟩
    obtain ⟨d, c, hd, hdlt, hmap, hmono⟩ := hclose (levels o α) (levels o β)
      (in_hierarchy.mpr ⟨α, rfl⟩) (in_hierarchy.mpr ⟨β, rfl⟩)
      (level_lt.mpr ha) (level_lt.mpr hb)
    obtain ⟨δ, rfl⟩ := in_hierarchy.mp hd
    have hδ : δ.val < γ.val := level_lt.mp hdlt
    have ex_f (u : Set.Iio b) :
        ∃ v : O, a ≤ v.val ∧ v.val < δ.val ∧
          Hierarchy.read c (levels o ⟨u.val, show u.val < o from u.prop.trans β.prop⟩) = levels o v := by
      obtain ⟨v, hv, hge, hlt, hr⟩ := hmap (levels o ⟨u.val, show u.val < o from u.prop.trans β.prop⟩)
        (in_hierarchy.mpr ⟨_, rfl⟩) (level_lt.mpr u.prop)
      obtain ⟨v', rfl⟩ := in_hierarchy.mp hv
      exact ⟨v', not_lt.mp (fun h => hge (level_lt.mpr h)), level_lt.mp hlt, hr⟩
    choose f hf_lo hf_hi hf_r using ex_f
    have hle := add_le_of_strictMono_map (fun u => (f u).val) hf_lo hf_hi (fun u₁ u₂ hu => by
      have := hmono
        (levels o ⟨u₁.val, show u₁.val < o from u₁.prop.trans β.prop⟩)
        (levels o ⟨u₂.val, show u₂.val < o from u₂.prop.trans β.prop⟩)
        (levels o (f u₁)) (levels o (f u₂))
        (in_hierarchy.mpr ⟨_, rfl⟩) (in_hierarchy.mpr ⟨_, rfl⟩)
        (level_lt.mpr u₁.prop) (level_lt.mpr u₂.prop)
        (level_lt.mpr hu) (hf_r u₁) (hf_r u₂)
      exact level_lt.mp this)
    exact hle.trans_lt (max_lt ha hδ)
  · rintro ⟨hpos, hprin⟩
    refine ⟨⟨levels o ⟨0, hpos.trans γ.prop⟩, in_hierarchy.mpr ⟨_, rfl⟩, level_lt.mpr hpos⟩, ?_⟩
    intro uα uβ huα huβ hltα hltβ
    obtain ⟨α, rfl⟩ := in_hierarchy.mp huα
    obtain ⟨β, rfl⟩ := in_hierarchy.mp huβ
    have hα : α.val < γ.val := level_lt.mp hltα
    have hβ : β.val < γ.val := level_lt.mp hltβ
    have hsum : α.val + β.val < γ.val := hprin hα hβ
    let δ : O := ⟨α.val + β.val, hsum.trans γ.prop⟩
    let F : Space o → Space o := fun u =>
      if h : ∃ ξ : O, ξ < β ∧ u = levels o ξ then
        levels o ⟨α.val + (Classical.choose h).val,
          ((Ordinal.isNormal_add_right α.val).strictMono (Classical.choose_spec h).1).trans δ.prop⟩
      else u
    have hF_eval (ξ : O) (hξ : ξ < β) :
        F (levels o ξ) = levels o ⟨α.val + ξ.val,
          ((Ordinal.isNormal_add_right α.val).strictMono hξ).trans δ.prop⟩ := by
      have hex : ∃ ξ' : O, ξ' < β ∧ levels o ξ = levels o ξ' := ⟨ξ, hξ, rfl⟩
      simp only [F, dif_pos hex]
      have hEq : Classical.choose hex = ξ := (levels o).injective (Classical.choose_spec hex).2.symm
      congr 2
      exact congrArg (fun t : O => α.val + t.val) hEq
    obtain ⟨c, hc⟩ := graph_code ho β δ F (by
      intro u hu
      by_cases h : ∃ ξ : O, ξ < β ∧ u = levels o ξ
      · obtain ⟨ξ, hξ, rfl⟩ := h
        rw [hF_eval ξ hξ]
        exact level_lt.mpr ((Ordinal.isNormal_add_right α.val).strictMono hξ)
      · simp only [F, dif_neg h]
        exact rank_lt.mpr ((rank_lt.mp hu).trans_le le_add_self))
    have hread (ξ : O) (hξ : ξ < β) :
        Hierarchy.read c (levels o ξ) = levels o ⟨α.val + ξ.val,
          ((Ordinal.isNormal_add_right α.val).strictMono hξ).trans δ.prop⟩ :=
      (hc (levels o ξ) (level_lt.mpr hξ)).trans (hF_eval ξ hξ)
    refine ⟨levels o δ, c, in_hierarchy.mpr ⟨δ, rfl⟩, level_lt.mpr hsum, ?_, ?_⟩
    · intro u hu hlt
      obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
      have hξ : ξ < β := level_lt.mp hlt
      refine ⟨levels o ⟨α.val + ξ.val,
          ((Ordinal.isNormal_add_right α.val).strictMono hξ).trans δ.prop⟩,
        in_hierarchy.mpr ⟨_, rfl⟩,
        fun h => (le_self_add (a := α.val) (b := ξ.val)).not_gt (level_lt.mp h),
        level_lt.mpr ((Ordinal.isNormal_add_right α.val).strictMono hξ),
        hread ξ hξ⟩
    · intro u₁ u₂ v₁ v₂ hu₁ hu₂ hlt₁ hlt₂ hlt12 hr₁ hr₂
      obtain ⟨ξ₁, rfl⟩ := in_hierarchy.mp hu₁
      obtain ⟨ξ₂, rfl⟩ := in_hierarchy.mp hu₂
      have hξ₁ : ξ₁ < β := level_lt.mp hlt₁
      have hξ₂ : ξ₂ < β := level_lt.mp hlt₂
      rw [← hr₁, ← hr₂, hread ξ₁ hξ₁, hread ξ₂ hξ₂]
      exact level_lt.mpr ((Ordinal.isNormal_add_right α.val).strictMono (level_lt.mp hlt12))

/-! ## 4. Every least failing ordinal of `Two z z'` is an epsilon number -/

theorem predType_posPrincipalAdd_eq_log {x : O}
    (hpos : 0 < x.val) (hprin : Ordinal.IsPrincipal (· + ·) x.val) :
    predType (fun γ : O => 0 < γ.val ∧ Ordinal.IsPrincipal (· + ·) γ.val) x =
      Ordinal.log ω x.val := by
  obtain ⟨β, hβ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hprin).resolve_left hpos.ne'
  dsimp only at hβ
  have hlog : Ordinal.log ω x.val = β := by
    rw [← hβ, Ordinal.log_opow Ordinal.one_lt_omega0]
  rw [hlog]
  let P := fun γ : O => 0 < γ.val ∧ Ordinal.IsPrincipal (· + ·) γ.val
  let toB : β.ToType → BelowPred P x := fun u =>
    let α := Ordinal.typein ((· < ·) : β.ToType → β.ToType → Prop) u
    have hα : α < β := (Ordinal.typein_lt_type _ u).trans_eq (Ordinal.type_toType β)
    have hlt : (ω : Ordinal.{u}) ^ α < x.val := by
      rw [← hβ]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hα
    have hlt' : (ω : Ordinal.{u}) ^ α < Ordinal.type ((· < ·) : x.val.ToType → x.val.ToType → Prop) :=
      hlt.trans_eq (Ordinal.type_toType x.val).symm
    let a0 : x.val.ToType := Ordinal.enum ((· < ·) : x.val.ToType → x.val.ToType → Prop) ⟨(ω : Ordinal.{u}) ^ α, hlt'⟩
    have ha0 : Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0 = (ω : Ordinal.{u}) ^ α :=
      Ordinal.typein_enum _ hlt'
    ⟨a0, by
      show 0 < Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0 ∧
        Ordinal.IsPrincipal (· + ·) (Ordinal.typein ((· < ·) : x.val.ToType → x.val.ToType → Prop) a0)
      rw [ha0]
      exact ⟨Ordinal.opow_pos α Ordinal.omega0_pos, Ordinal.isPrincipal_add_omega0_opow α⟩⟩
  have htoB_lt {u₁ u₂ : β.ToType} : toB u₁ < toB u₂ ↔ u₁ < u₂ := by
    rw [← belowVal_lt_iff]
    change (belowVal (toB u₁)).val < (belowVal (toB u₂)).val ↔ u₁ < u₂
    have h1 : (belowVal (toB u₁)).val = (ω : Ordinal.{u}) ^ Ordinal.typein ((· < ·) : β.ToType → β.ToType → Prop) u₁ :=
      Ordinal.typein_enum _ _
    have h2 : (belowVal (toB u₂)).val = (ω : Ordinal.{u}) ^ Ordinal.typein ((· < ·) : β.ToType → β.ToType → Prop) u₂ :=
      Ordinal.typein_enum _ _
    rw [h1, h2, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt, Ordinal.typein_lt_typein]
  have htoB_surj : Function.Surjective toB := by
    intro a
    obtain ⟨δ, hδ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp a.prop.2).resolve_left a.prop.1.ne'
    dsimp only at hδ
    have hδlt : δ < β := by
      have hlt : (ω : Ordinal.{u}) ^ δ < (ω : Ordinal.{u}) ^ β := by
        rw [hδ, hβ]
        exact belowVal_lt a
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp hlt
    have hδ' : δ < Ordinal.type ((· < ·) : β.ToType → β.ToType → Prop) :=
      hδlt.trans_eq (Ordinal.type_toType β).symm
    let u : β.ToType := Ordinal.enum ((· < ·) : β.ToType → β.ToType → Prop) ⟨δ, hδ'⟩
    have hu : Ordinal.typein ((· < ·) : β.ToType → β.ToType → Prop) u = δ := Ordinal.typein_enum _ hδ'
    refine ⟨u, belowVal_inj (Subtype.ext ?_)⟩
    have h1 : (belowVal (toB u)).val = (ω : Ordinal.{u}) ^ Ordinal.typein ((· < ·) : β.ToType → β.ToType → Prop) u :=
      Ordinal.typein_enum _ _
    rw [h1, hu, hδ]
    rfl
  let iso : ((· < ·) : β.ToType → β.ToType → Prop) ≃r
      ((· < ·) : BelowPred P x → BelowPred P x → Prop) :=
    RelIso.ofSurjective
      ⟨⟨toB, fun u₁ u₂ h => by
        rcases lt_trichotomy u₁ u₂ with l | rfl | l
        · exact (htoB_lt.mpr l).ne h |>.elim
        · rfl
        · exact (htoB_lt.mpr l).ne' h |>.elim⟩, fun {u₁ u₂} => htoB_lt⟩ htoB_surj
  have hty := Ordinal.type_eq.mpr ⟨iso⟩
  simpa [predType, Ordinal.type_toType] using hty.symm

/-- At a least failing ordinal `x` of `Two z z'` (or any additively principal least failure),
`x` must be an epsilon number: `ω ^ x.val = x.val`. -/
theorem epsilon_of_principal_first_failure (z : Self ho) (z' : Self ho')
    {x : O} (fail : ¬ Copies z z' ord x) (less : ∀ y < x, Copies z z' ord y)
    (pos : 0 < x.val) (hprin : Ordinal.IsPrincipal (· + ·) x.val) :
    (ω : Ordinal.{u}) ^ x.val = x.val := by
  let φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop :=
    fun p y => PosPrincipalAdd (y ()) (p 0)
  have hpred_eq : OrdPred φ = fun γ : O => 0 < γ.val ∧ Ordinal.IsPrincipal (· + ·) γ.val := by
    funext γ
    exact propext (posPrincipalAdd_iff ho γ)
  have hx : OrdPred φ x := by
    rw [hpred_eq]
    exact ⟨pos, hprin⟩
  have hfull := first_failure_reflects_orderType z z' fail less posPrincipalAdd_form hx
  rw [hpred_eq, predType_posPrincipalAdd_eq_log pos hprin] at hfull
  obtain ⟨β, hβ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hprin).resolve_left pos.ne'
  dsimp only at hβ
  have hlog : Ordinal.log ω x.val = β := by
    rw [← hβ, Ordinal.log_opow Ordinal.one_lt_omega0]
  rw [hlog] at hfull
  rwa [hfull] at hβ

/-- **Main Theorem (`first_two_epsilon`)**: if two-point signed recovery fails (`¬ Two z z'`),
the least failing ordinal `x` from `CodexRecoverDivision.first_two` is an epsilon number
(`ω ^ x = x`), multiplicatively and exponentially principal, satisfies `t ^ x = x` for its
self-projection `t = proj z z x`, and reflects every parameter-free `Form`-definable ordinal
property to full order type. -/
theorem first_two_epsilon (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverRules.Two z z') :
    ∃ x : O,
      ¬ Copies z z' false x ∧
      (∀ y < x, Copies z z' false y) ∧
      Root (actual z) x ∧
      proj z z x < x ∧
      0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val ∧
      (proj z z x).val ^ x.val = x.val ∧
      (ω : Ordinal.{u}) ^ x.val = x.val ∧
      Ordinal.IsPrincipal (· + ·) x.val ∧
      Ordinal.IsPrincipal (· * ·) x.val ∧
      Ordinal.IsPrincipal (· ^ ·) x.val ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → OrdPred φ x → predType (OrdPred φ) x = x.val) := by
  obtain ⟨x, fail, less, root, hproj, hpos, hmul, hadd⟩ := first_two z z' bad
  have hxpos : 0 < x.val := hpos.trans hproj
  have heps : (ω : Ordinal.{u}) ^ x.val = x.val :=
    epsilon_of_principal_first_failure z z' fail less hxpos hadd
  have hmul_prin : Ordinal.IsPrincipal (· * ·) x.val := by
    simpa [heps] using Ordinal.isPrincipal_mul_omega0_opow_opow x.val
  have hopow_prin : Ordinal.IsPrincipal (· ^ ·) x.val := by
    intro a b ha hb
    have ha_lt : a < (ω : Ordinal.{u}) ^ x.val := heps.symm ▸ ha
    have hb_lt : b < x.val := hb
    have hlog : a ≤ (ω : Ordinal.{u}) ^ (Ordinal.log ω a + 1) := by
      rcases eq_or_ne a 0 with rfl | hne
      · exact bot_le
      · exact (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a).le
    have h1 : a ^ b ≤ ((ω : Ordinal.{u}) ^ (Ordinal.log ω a + 1)) ^ b :=
      Ordinal.opow_le_opow_left b hlog
    rw [← Ordinal.opow_mul] at h1
    have hlog_lt : Ordinal.log ω a + 1 < x.val := by
      have hlt : Ordinal.log ω a < x.val := by
        rcases eq_or_ne a 0 with rfl | hne
        · simpa using hxpos
        · exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp
            ((Ordinal.opow_log_le_self ω hne).trans_lt ha_lt)
      exact hadd hlt (Ordinal.one_lt_omega0.trans_le
        ((Ordinal.left_le_opow ω hxpos).trans_eq heps))
    have hprod : (Ordinal.log ω a + 1) * b < x.val := hmul_prin hlog_lt hb_lt
    exact (h1.trans_lt ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hprod)).trans_eq heps
  have htopow : (proj z z x).val ^ x.val = x.val := by
    refine le_antisymm ?_ ?_
    · have hle : (proj z z x).val ≤ (ω : Ordinal.{u}) ^ (proj z z x).val :=
        Ordinal.right_le_opow (proj z z x).val Ordinal.one_lt_omega0
      calc
        (proj z z x).val ^ x.val
            ≤ ((ω : Ordinal.{u}) ^ (proj z z x).val) ^ x.val :=
          Ordinal.opow_le_opow_left x.val hle
        _ = (ω : Ordinal.{u}) ^ ((proj z z x).val * x.val) := (Ordinal.opow_mul _ _ _).symm
        _ = (ω : Ordinal.{u}) ^ x.val := by rw [hmul]
        _ = x.val := heps
    · have h1lt : (1 : Ordinal.{u}) < (proj z z x).val := by
        by_contra! hle1
        have hone_lt_o : (1 : Ordinal.{u}) < o := by
          have h0lt : (0 : Ordinal.{u}) < o := hxpos.trans x.prop
          simpa using ho.succ_lt h0lt
        let one : O := ⟨1, hone_lt_o⟩
        have hfix_one (a : Code) : atPoint z a one = one := by
          have hmul1 : (atPoint z a one).val = (atPoint z a one).val * (atPoint z a one).val :=
            mul_val z (show one.val = one.val * one.val by simp [one]) a
          have hpos1 : 0 < (atPoint z a one).val :=
            mul_pos_image z (show (0 : Ordinal.{u}) < one.val by simp [one]) a
          have hmul2 : (atPoint z a one).val * 1 = (atPoint z a one).val * (atPoint z a one).val := by
            rw [mul_one, ← hmul1]
          exact Subtype.ext ((Ordinal.isNormal_mul_right hpos1).strictMono.injective hmul2.symm)
        have hfix (a : Code) : atPoint z a x = x := by
          apply (RoadRecover.fixed_iff _ _).mpr
          apply lt_of_not_ge
          intro hbad
          have p : cp z a ≤ proj z z x := (proj_crit z z a x).mpr hbad
          have h1cp : one < cp z a := (RoadRecover.fixed_iff _ _).mp (hfix_one a)
          exact hle1.not_gt ((show (1 : Ordinal.{u}) < (cp z a).val from h1cp).trans_le p)
        let y : O' := ⟨0, (Strong.positive z'.prop).trans (cp z' .gen).prop⟩
        have hfix' (a : Code) : atPoint z' a y = y :=
          (RoadRecover.fixed_iff _ _).mpr (Strong.positive (word z' a).prop)
        exact fail (fun _ _ => ⟨y, fun a _ b _ => by simp [hfix, hfix']⟩)
      exact Ordinal.right_le_opow x.val h1lt
  exact ⟨x, fail, less, root, hproj, hpos, hmul, htopow, heps, hadd, hmul_prin, hopow_prin,
    fun hφ hx => first_failure_reflects_orderType z z' fail less hφ hx⟩

/-- **Full-Recovery Reflection Theorem (`first_full_reflects`)**: if full signed recovery fails
(`¬ Full z z'`), the least failing ordinal `x` from `CodexRecoverDivision.first_full` reflects
every parameter-free `Form`-definable ordinal property to full order type and is not
parameter-free `Form`-definable. -/
theorem first_full_reflects (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverProfile.Full z z') :
    ∃ x : O,
      ¬ Copies z z' true x ∧
      (∀ y < x, Copies z z' true y) ∧
      Root (actual z) x ∧
      proj z z x < x ∧
      0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → OrdPred φ x → predType (OrdPred φ) x = x.val) ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → ¬ (OrdPred φ x ∧ ∀ γ : O, OrdPred φ γ → γ = x)) := by
  obtain ⟨x, fail, less, root, hproj, hpos, hmul⟩ := first_full z z' bad
  have hxpos : 0 < x.val := hpos.trans hproj
  exact ⟨x, fail, less, root, hproj, hpos, hmul,
    fun hφ hx => first_failure_reflects_orderType z z' fail less hφ hx,
    fun hφ => first_failure_not_definable z z' fail less hxpos hφ⟩

#print axioms copies_of_equivariant
#print axioms first_failure_reflects_orderType
#print axioms first_failure_not_definable
#print axioms epsilon_of_principal_first_failure
#print axioms first_two_epsilon
#print axioms first_full_reflects

end LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection
