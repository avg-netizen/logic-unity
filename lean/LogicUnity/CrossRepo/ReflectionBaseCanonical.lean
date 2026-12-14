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

end LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction.canonical_base
