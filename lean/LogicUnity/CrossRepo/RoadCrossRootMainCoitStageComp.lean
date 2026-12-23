import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMaps

/-!
# Comparison of stages

θ is regular and uncountable.

`theta_absorb`: I + θ ≅ θ for a well-order I with fewer than θ elements. `stage_theta`: so **a stage M_I with |I| < θ and (L_δ[V], ∈, V) have the same iterated
ultrapowers of length θ**. `stage_ultrapower`: the well-founded ones are isomorphic to (L_E[C_θ], ∈, C_θ). `stage_compare`: the comparison for a stage of one structure and a stage of
another one.

`agree`: (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') have the same κ, δ ≤ δ', |δ'| < θ, and the iterates along θ are well-founded. **If the two maps into the iterates have the
same value at each ordinal below δ, then V ∩ L_δ[V] = V' ∩ L_δ[V'] and L_a[V] = L_a[V'] for all a ≤ δ.** The hypothesis on the maps is not proved here.

`stage_limC`: what is left of `stage` if δ is only a closed limit of closed ordinals.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### Stages and the length θ -/

/-- I + θ ≅ θ. -/
theorem theta_absorb {θ : Cardinal.{u}} (h : ℵ₀ < θ) (I : Type u) [LinearOrder I] [WellFoundedLT I] (hI : #I < θ) : Nonempty (I ⊕ₗ Stage θ ≃o Stage θ) := by
  have : WellFoundedLT (I ⊕ₗ Stage θ) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  have e : typeLT (I ⊕ₗ Stage θ) = typeLT (Stage θ) := by
    have h1 : typeLT (I ⊕ₗ Stage θ) = typeLT I + typeLT (Stage θ) := Ordinal.type_sum_lex _ _
    rw [h1, show typeLT (Stage θ) = θ.ord from Ordinal.type_toType _]
    exact (isPrincipal_add_ord h.le).add_eq_right (lt_ord.mpr (by rwa [card_type]))
  obtain ⟨r⟩ := Ordinal.type_eq.mp e
  exact ⟨OrderIso.ofRelIsoLT r⟩

section Theta
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (OI hE H I)]

include H in
/-- Isomorphic orders have the same iterates. -/
theorem iterOf_iso {I J : Type u} [LinearOrder I] [LinearOrder J] [WellFoundedLT I] [WellFoundedLT J] (r : I ≃o J) (N : Str.{u+1}) :
    IterOf (kapL c V hE) I N ↔ IterOf (kapL c V hE) J N := by
  obtain ⟨i, -⟩ := iso_of_surj hE H r.strictMono r.surjective
  rw [iterOf_iff hE H, iterOf_iff hE H]
  exact ⟨fun ⟨k⟩ => ⟨i.symm.trans k⟩, fun ⟨k⟩ => ⟨i.trans k⟩⟩

/-- **A stage has the same iterates of length θ.** -/
theorem stage_theta {θ : Cardinal.{u}} (h : ℵ₀ < θ) (hI : #I < θ) (N : Str.{u+1}) :
    IterOf (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) (Stage θ) N ↔ IterOf (kapL c V hE) (Stage θ) N := by
  have : WellFoundedLT (I ⊕ₗ Stage θ) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  obtain ⟨r⟩ := theta_absorb h I hI
  exact (iterOf_add hE H I (Stage θ) N).trans (iterOf_iso hE H r N)

/-- **The iterate of a stage along θ.** The bound is on δ and I, not on δ'. -/
theorem stage_ultrapower {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hI : #I < θ) {N : Str.{u+1}}
    (hN : IterOf (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ Nonempty (Iso N (levZ (clubZ θ) E)) :=
  iterated_ultrapower hE H r h hA ((stage_theta hE H I h hI N).mp hN) wf

end Theta

/-- **Comparison of stages.** The stage of the first structure at I and the stage of the second one at I', with |δ|, |δ'|, |I|, |I'| < θ; N and N' are well-founded
iterated ultrapowers of length θ of the two stages. Then one of them is isomorphic to an initial part of the other one. -/
theorem stage_compare {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A))
    (H : NormalAt V (place c) (typeLT A)) {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B))
    (H' : NormalAt V' (place c') (typeLT B)) (I I' : Type u) [LinearOrder I] [WellFoundedLT I] [LinearOrder I'] [WellFoundedLT I']
    [WellFoundedLT (OI hE H I)] [WellFoundedLT (OI hE' H' I')] {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ)
    (hI : #I < θ) (hI' : #I' < θ) {N N' : Str.{u+1}} (hN : IterOf (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) (Stage θ) N)
    (hN' : IterOf (kapL (cI hE' H' I') (VI hE' H' I') (ampI hE' H' I')) (Stage θ) N') (wf : WellFounded N.E) (wf' : WellFounded N'.E) :
    (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j :=
  iterated_compare hE H hE' H' r h hA hB ((stage_theta hE H I h hI N).mp hN) ((stage_theta hE' H' I' h hI' N').mp hN') wf wf'

/-! ### One κ -/

/-- The levels depend on the part of the predicate in them. -/
theorem lev_congr {V V' : Set ZFSet.{u}} {d : Ordinal.{u}} (h : ∀ x ∈ Lev V d, x ∈ V ↔ x ∈ V') : ∀ a ≤ d, Lev V a = Lev V' a := by
  have df (X : Set ZFSet.{u}) (k : ∀ x ∈ X, x ∈ V ↔ x ∈ V') : Def V X = Def V' X := by
    have : (fun x : X => x.1 ∈ V) = fun x : X => x.1 ∈ V' := funext fun x => propext (k x.1 x.2)
    unfold Def In'
    rw [this]
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro ha
  ext y
  rw [mem_lev, mem_lev]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  rw [df (Lev V b) fun x hx => h x (lev_mono (hb.le.trans ha) hx), ih b hb (hb.le.trans ha)]

section Const
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})} (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable (I : Type u) [LinearOrder I]

theorem jc_mem (a b : A) : (innerShort hδ m).C' (jc hδ m I a) (jc hδ m I b) ↔ place a ∈ T (lift c U) (place b) := by
  let L := innerShort hδ m
  constructor
  · intro h
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (inner hδ m).ae_ne (AE.inter (AE.inter h (jc_nm hδ m I a)) (jc_nm hδ m I b))
    have h1 : L.C (L.nm (jc hδ m I a) s) (L.nm (jc hδ m I b) s) := h1
    rw [show L.nm (jc hδ m I a) s = a from h2, show L.nm (jc hδ m I b) s = b from h3] at h1
    exact h1
  · intro h
    refine AE.mono (AE.inter (jc_nm hδ m I a) (jc_nm hδ m I b)) fun s hs => ?_
    change L.C (L.nm (jc hδ m I a) s) (L.nm (jc hδ m I b) s)
    rw [show L.nm (jc hδ m I a) s = a from hs.1, show L.nm (jc hδ m I b) s = b from hs.2]
    exact h

theorem jc_big (a : A) : (innerShort hδ m).P' (jc hδ m I a) ↔ T (lift c U) (place a) ∈ lift c U := by
  let L := innerShort hδ m
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := (inner hδ m).ae_ne (AE.inter h (jc_nm hδ m I a))
    have h1 : L.P (L.nm (jc hδ m I a) s) := h1
    rw [show L.nm (jc hδ m I a) s = a from h2] at h1
    exact (m.large hδ a).mp h1
  · intro h
    refine AE.mono (jc_nm hδ m I a) fun s hs => ?_
    change L.P (L.nm (jc hδ m I a) s)
    rw [show L.nm (jc hδ m I a) s = a from hs]
    exact (m.large hδ a).mpr h
end Const

/-- **Agreement.** κ is the same in both structures and δ ≤ δ'. If the images of each ordinal below δ in the two iterates along θ are the same ordinal, then the two
predicates agree on L_δ[V], and the levels up to δ are the same. -/
theorem agree {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A))
    (H : NormalAt V (place c) (typeLT A)) {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B))
    (H' : NormalAt V' (place c') (typeLT B)) (ec : place c = place c') (le : typeLT A ≤ typeLT B)
    {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) [WellFoundedLT (OI hE H (Stage θ))] [WellFoundedLT (OI hE' H' (Stage θ))]
    (fix : ∀ (a : A) (b : B), place a = place b → place (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 (Stage θ) a) =
      place (jc (hE'.limC (pos_type c')) ((normalAt_iff hE').mp H').2 (Stage θ) b)) :
    (∀ x ∈ Lev V (typeLT A), x ∈ V ↔ x ∈ V') ∧ ∀ a ≤ typeLT A, Lev V a = Lev V' a := by
  suffices k : ∀ x ∈ Lev V (typeLT A), x ∈ V ↔ x ∈ V' from ⟨k, lev_congr k⟩
  let hδ := hE.limC (pos_type c)
  let hδ' := hE'.limC (pos_type c')
  let m := ((normalAt_iff hE).mp H).2
  let m' := ((normalAt_iff hE').mp H').2
  have s := inner_size hδ m h hA
  have s' := inner_size hδ' m' h hB
  let N := lift c (low (place c) V)
  let N' := lift c' (low (place c') V')
  have mem (a b : A) (a' b' : B) (ea : place a = place a') (eb : place b = place b') : place a ∈ T N (place b) ↔ place a ∈ T N' (place b) := by
    refine (jc_mem hδ m (Stage θ) a b).symm.trans ((MainCoitPart.iter_mem hδ m r h s _ _).trans ?_)
    rw [fix a a' ea, fix b b' eb, ea, eb]
    exact (MainCoitPart.iter_mem hδ' m' r h s' _ _).symm.trans (jc_mem hδ' m' (Stage θ) a' b')
  have big (b : A) (b' : B) (eb : place b = place b') : T N (place b) ∈ N ↔ T N' (place b) ∈ N' := by
    refine (jc_big hδ m (Stage θ) b).symm.trans ((MainCoitPart.iter_big hδ m r h s _).trans ?_)
    rw [fix b b' eb, eb]
    exact (MainCoitPart.iter_big hδ' m' r h s' _).symm.trans (jc_big hδ' m' (Stage θ) b')
  have sets (b : A) : T N (place b) = T N' (place b) := by
    ext o
    have key (l : o < place b) : o ∈ T N (place b) ↔ o ∈ T N' (place b) := by
      obtain ⟨a, rfl⟩ := below l
      obtain ⟨a', ea⟩ := place_onto ((typein_lt_type (α := A) (· < ·) a.1).trans_le le)
      obtain ⟨b', eb⟩ := place_onto ((typein_lt_type (α := A) (· < ·) b).trans_le le)
      exact mem a.1 b a' b' ea.symm eb.symm
    exact ⟨fun k => (key (T_sub _ k)).mp k, fun k => (key (T_sub _ k)).mpr k⟩
  intro x hx
  by_cases hk : x ⊆ (place c).toZFSet
  · let X : Set Ordinal.{u} := {o | o.toZFSet ∈ x}
    have sub : X ⊆ Iio (place c) := fun o ho => Ordinal.toZFSet_mem_toZFSet_iff.mp (hk ho)
    have ex : os (place c) X = x := by
      ext z
      rw [Rel.mem_os]
      constructor
      · rintro ⟨o, -, ho, rfl⟩; exact ho
      · intro hz
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hk hz)
        exact ⟨o, ho, hz, rfl⟩
    obtain ⟨b, hb, eb⟩ := (same_sets (N := N) hE X).mpr ⟨place c, typein_lt_type _ c, sub, by
      rw [ex, lev_lift_low ((normalAt_iff hE).mp H).1]; exact hx⟩
    obtain ⟨b, rfl⟩ := place_onto hb
    obtain ⟨b', eb'⟩ := place_onto ((typein_lt_type (α := A) (· < ·) b).trans_le le)
    have k := big b b' eb'.symm
    rw [← sets b, eb] at k
    have e1 : X ∈ N ↔ x ∈ V := by
      change X ∈ lift c (low (place c) V) ↔ _
      rw [lift_low]; change os (place c) X ∈ V ↔ _; rw [ex]
    have e2 : X ∈ N' ↔ x ∈ V' := by
      change X ∈ lift c' (low (place c') V') ↔ _
      rw [lift_low]; change os (place c') X ∈ V' ↔ _; rw [← ec, ex]
    exact e1.symm.trans (k.trans e2)
  · exact ⟨fun k => absurd (H.sub x k) hk, fun k => absurd (ec ▸ H'.sub x k) hk⟩

/-- **Closed limits.** For the statement with numbers in place of sets ampleness is not needed: δ is a closed limit of closed ordinals, U a measure for the sets of its
own hierarchy up to δ, and the iterate along I is well-ordered. Then its length is a closed limit of closed ordinals, and for a family N of sets of ordinals its relation
is that of the hierarchy T over N and its predicate says that T q ∈ N. -/
theorem stage_limC {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})} (hδ : LimC (typeLT A)) (m : IsMeasure c U) (I : Type u)
    [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)] : LimC (typeLT ((innerShort hδ m).Iter I)) ∧ ∃ N : Set (Set Ordinal.{u}),
      (∀ p q : (innerShort hδ m).Iter I, (innerShort hδ m).C' p q ↔ place p ∈ T N (place q)) ∧ ∀ q : (innerShort hδ m).Iter I, (innerShort hδ m).P' q ↔ T N (place q) ∈ N :=
  ⟨iter_limC hδ m (I := I), stN hδ m I, fun p q => iter_mem hδ m p q, fun q => iter_big hδ m q⟩

end Stg
end LogicUnity.CrossRepo.MainCoitPart
