import LogicUnity.CrossRepo.ReflectionBaseConstruction
import LogicUnity.CrossRepo.ReflectionCondensation

/-! The canonical reservoir implementation of the marked-cut profile.
The existence of suitable marked cuts (for example by the ineffability
argument) is separate from this construction. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction

open LogicUnity.TrackA.Raw
open PortConstruction
open RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

private abbrev Low (a : Ω) := Set.Iio a
private noncomputable abbrev lowSystem (a : Ω) : CleanRows.Sys (Low a) := RecursiveTriples.system

def Cofinal (a : Ω) (U : Set (Low a)) : Prop :=
  ∀ F : Finset (Low a), ∃ u ∈ U, ∀ x ∈ F, x < u

def LongPairs (a : Ω) (U : Set (Low a)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u < v → ∀ z : Low a, v < z → T u.val v.val z.val

def MarkedCuts (a : Ω) (U : Set (Low a)) : Prop :=
  ∀ u ∈ U, ∃ t, a < t ∧ T u.val a t

/-- At a successor top the mark is automatic: temporarily replace
the limiting boundary by a later point of the cofinal chart. Every
tested boundary fact can be clipped to that point before reflection. -/
theorem markedCuts_of_longPairs {a t : Ω} {U : Set (Low a)}
    (C : Cofinal a U) (L : LongPairs a U) (at' : a < t)
    (adj : ∀ x < t, x ≤ a) : MarkedCuts a U := by
  classical
  intro u hu
  refine ⟨t,at',(unfold_T _ _ _).2 ⟨u.prop,at',?_⟩⟩
  intro F before
  let E : Low a ↪ Ω := ⟨Subtype.val,Subtype.val_injective⟩
  let G : Finset (Low a) := F.preimage E E.injective.injOn
  obtain ⟨v,hv,above⟩ := C (insert u G)
  have uv : u < v := above u (by simp)
  have old (x : Ω) (hx : x ∈ F) (xa : x < a) : x < v.val :=
    above ⟨x,xa⟩ (Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hx))
  obtain ⟨w,_,wv'⟩ := C {v}
  have vw : v < w := wv' v (by simp)
  obtain ⟨_,_,reflect⟩ := (unfold_T _ _ _).1 (L u hu v hv uv w vw)
  let shift (x : Ω) : Ω := if x = a then v.val else x
  have small (x : Ω) (hx : x ∈ F) (xa : x ≠ a) : x < a :=
    lt_of_le_of_ne (adj x (before x hx)) xa
  have shifted (x : Ω) (hx : x ∈ F) : shift x ≤ v.val := by
    by_cases xa : x = a
    · simp [shift,xa]
    · simpa [shift,xa] using (old x hx (small x hx xa)).le
  have inc (x : Ω) (hx : x ∈ F) (y : Ω) (hy : y ∈ F) (xy : x < y) :
      shift x < shift y := by
    have xa : x < a := xy.trans_le (adj y (before y hy))
    by_cases ya : y = a
    · simpa [shift,ne_of_lt xa,ya] using old x hx xa
    · simpa [shift,ne_of_lt xa,ya] using xy
  obtain ⟨h,hm,hf,hp,hb,hk⟩ := reflect (F.image shift) (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (shifted z hz).trans_lt vw)
  have mem (x : Ω) (hx : x ∈ F) : shift x ∈ F.image shift :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  refine ⟨h ∘ shift,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    exact hm _ (mem x hx) _ (mem y hy) (inc x hx y hy xy)
  · intro x hx xu
    have eq : shift x = x := if_neg (ne_of_lt (xu.trans u.prop))
    simpa only [Function.comp_apply,eq] using
      hf _ (mem x hx) (by rwa [eq])
  · intro ha
    have eq : shift a = v.val := if_pos rfl
    simpa only [Function.comp_apply,eq] using hp (eq ▸ mem a ha)
  · intro x hx
    exact (hb _ (mem x hx)).trans v.prop
  · intro x hx y hy z hz f
    have shape := (unfold_T _ _ _).1 f.2
    have za := adj z (before z hz)
    have ya := shape.2.1.trans_le za
    have xa := shape.1.trans ya
    have tf : T (shift x) (shift y) (shift z) := by
      by_cases e : z = a
      · subst z
        simpa [shift,ne_of_lt xa,ne_of_lt ya] using top_down f.2 (old y hy ya) v.prop
      · simpa [shift,ne_of_lt xa,ne_of_lt ya,e] using f.2
    have out := hk _ (mem x hx) _ (mem y hy) _ (mem z hz)
      ⟨(shifted z hz).trans_lt vw,tf⟩
    exact ⟨(out.1.trans (show w.val < a from w.prop)).trans at',out.2⟩

private theorem triple_iff {a : Ω} {x y z : Low a} :
    Triple (lowSystem a) x y z ↔ T x.val y.val z.val :=
  (act_triple x y z).trans (Condensation.initial_agrees a x y z).symm

private theorem supply {a : Ω} {U : Set (Low a)} (C : Cofinal a U) (L : LongPairs a U)
    (F : Finset (Low a)) :
    ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
      ∀ G : Finset (Low a), ∃ t, (∀ z ∈ G, z < t) ∧ Triple (lowSystem a) u v t := by
  classical
  obtain ⟨u,hu,above⟩ := C F
  obtain ⟨v,hv,vu⟩ := C {u}
  have uv := vu u (by simp)
  refine ⟨u,v,above,uv,?_⟩
  intro G
  obtain ⟨t,_,ht⟩ := C (insert v G)
  exact ⟨t,fun z hz => ht z (by simp [hz]),triple_iff.2 (L u hu v hv uv t (ht v (by simp)))⟩

noncomputable def canonicalReservoir {a : Ω} {U : Set (Low a)}
    (C : Cofinal a U) (L : LongPairs a U) : Reservoir (lowSystem a) :=
  Reservoir.of_cofinal (lowSystem a)
    (fun f =>
      have spec := (unfold_T _ _ _).1 (triple_iff.1 f)
      ⟨spec.1,spec.2.1⟩)
    (fun f yt tz => triple_iff.2 (top_down (triple_iff.1 f) yt tz))
    (supply C L)

private theorem port_top {a : Ω} {U : Set (Low a)} (C : Cofinal a U) (L : LongPairs a U)
    {x y : Low a} (P : (canonicalReservoir C L).Port x y) : T x.val y.val a := by
  classical
  have xy : x < y := (canonicalReservoir C L).port_order P
  apply top_cofinal (show x.val < y.val from xy) y.prop
  intro q qa
  let Q : Low a := ⟨q,qa⟩
  obtain ⟨t,ht,act⟩ := P {Q}
  exact ⟨t.val,ht Q (by simp),t.prop,triple_iff.1 act⟩

/-- Canonical long pairs and ordinary marked-cut facts instantiate
the explicit full-base constructor. -/
noncomputable def canonicalMiddle {a : Ω} {U : Set (Low a)} (C : Cofinal a U)
    (L : LongPairs a U) (K : MarkedCuts a U) :
    MiddleSupply (canonicalReservoir C L) where
  Mid u := u ∈ U
  sample := by
    classical
    intro F
    obtain ⟨u,hu,above⟩ := C F
    refine ⟨u,above,hu,?_,?_⟩
    · intro x hx y hy P
      obtain ⟨t,ht,act⟩ := P {u}
      exact triple_iff.2 (top_down (triple_iff.1 act) (above y hy) (ht u (by simp)))
    · intro x hx xu G
      obtain ⟨t,_,ht⟩ := C (insert u G)
      exact ⟨t,fun z hz => ht z (by simp [hz]),
        triple_iff.2 (L x xu u hu (above x hx) t (ht u (by simp)))⟩
  cut := by
    classical
    intro u hu F
    obtain ⟨t,at',act⟩ := K u hu
    let E : Low a ↪ Ω := ⟨Subtype.val,Subtype.val_injective⟩
    let G := insert a (F.map E)
    have mem (x : Low a) (hx : x ∈ F) : x.val ∈ G :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    have before (x : Ω) (hx : x ∈ G) : x < t := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact at'
      · obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hx
        exact q.prop.trans at'
    obtain ⟨_,_,R⟩ := (unfold_T _ _ _).mp act
    obtain ⟨h,hm,hf,hp,_,keep⟩ := R G before
    have ha : h a = u.val := hp (by simp [G])
    have inside (x : Low a) (hx : x ∈ F) : h x.val < u.val := by
      simpa only [ha] using hm _ (mem x hx) _ (by simp [G]) x.prop
    let g (x : Low a) : Low a := if hx : x ∈ F then ⟨h x.val,(inside x hx).trans u.prop⟩ else u
    have eq (x : Low a) (hx : x ∈ F) : (g x).val = h x.val := by simp [g,hx]
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro x hx
      change (g x).val < u.val
      rw [eq x hx]
      exact inside x hx
    · intro x hx y hy xy
      change (g x).val < (g y).val
      rw [eq x hx,eq y hy]
      exact hm _ (mem x hx) _ (mem y hy) xy
    · intro x hx xu
      apply Subtype.ext
      rw [eq x hx]
      exact hf _ (mem x hx) xu
    · intro x hx y hy z hz f
      apply triple_iff.2
      rw [eq x hx, eq y hy,eq z hz]
      exact (keep _ (mem x hx) _ (mem y hy) _ (mem z hz)
        ⟨z.prop.trans at',triple_iff.1 f⟩).2
    · intro x hx y hy P
      apply triple_iff.2
      rw [eq x hx,eq y hy,← ha]
      exact (keep _ (mem x hx) _ (mem y hy) _ (by simp [G]) ⟨at',port_top C L P⟩).2

theorem canonical_base {a : Ω} {U : Set (Low a)} (C : Cofinal a U)
    (L : LongPairs a U) (K : MarkedCuts a U) :
    ∃ S : Sys (World (Low a)), ∃ θ, Cert S base θ :=
  ⟨baseSystem (canonicalMiddle C L K),base_cert (canonicalMiddle C L K)⟩

theorem canonical_base_of_longPairs {a t : Ω} {U : Set (Low a)}
    (C : Cofinal a U) (L : LongPairs a U) (at' : a < t) (adj : ∀ x < t, x ≤ a) :
    ∃ S : Sys (World (Low a)), ∃ θ, Cert S base θ :=
  canonical_base C L (markedCuts_of_longPairs C L at' adj)

/-- Even tops restricted to the cofinal chart suffice: clip a later
chart top to any intermediate point before using the long-pair lemma. -/
theorem canonical_base_of_triangles {a t : Ω} {U : Set (Low a)}
    (C : Cofinal a U)
    (tri : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u < v → v < w → T u.val v.val w.val)
    (at' : a < t) (adj : ∀ x < t, x ≤ a) :
    ∃ S : Sys (World (Low a)), ∃ θ, Cert S base θ := by
  classical
  apply canonical_base_of_longPairs C _ at' adj
  intro u hu v hv uv z vz
  obtain ⟨w,hw,above⟩ := C {z}
  have zw : z < w := above z (by simp)
  exact top_down (tri u hu v hv w hw uv (vz.trans zw)) vz zw

end LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction.canonical_base
