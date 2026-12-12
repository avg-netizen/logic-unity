import LogicUnity.CrossRepo.WideRibbonSeedLink

/-! A read band remembers which earlier band its seed
row requests. The request survives extension, clipping
above the first row, and reheading. -/
namespace LogicUnity.CrossRepo.WideBandOrigin

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideBareExit WideWarmReread
open LogicUnity.CrossRepo.WideRibbonPrefix WideRibbonSeedLink
open LogicUnity.CrossRepo.WideWarmRibbon

theorem payload_of_shape {U Q W : Pat} {u v p : ℕ} (B : Band U u v p)
    (atQ : Q.length+1=v+2) (e : U=Q++W) :
    B.earlier=Q ∧ B.rows=W := by
  have h := B.beginAt
  have len : B.earlier.length=Q.length := by omega
  have eq : B.earlier++B.rows=Q++W := B.shape.symm.trans e
  have front := congrArg (List.take B.earlier.length) eq
  rw [List.take_left,len,List.take_left] at front
  exact ⟨front,List.append_cancel_left (by simpa only [front] using eq)⟩

theorem split_payload {U V W : Pat} {u v p q : ℕ}
    (B : Band U u v p) (C : Band V u v q) (e : V=U++W) :
    C.earlier=B.earlier ∧ C.rows=B.rows++W :=
  payload_of_shape C B.beginAt (e.trans ((congrArg (·++W) B.shape).trans (List.append_assoc ..)))

structure Origin {U : Pat} {u v p : ℕ} (B : Band U u v p) where
  source : Pat
  oldU : ℕ
  oldV : ℕ
  oldParent : ℕ
  positive : 3<oldU
  order : oldU<oldV
  oldAbove : oldV+2<oldParent
  gap : oldParent<u
  earlierBand : Band source oldU oldV oldParent
  present : source<+:B.earlier
  seed : B.rows.head?=some (evenHead [oldU,oldV,oldV+1] [oldV+2,oldParent] u v 2)

def Origin.extend {U V : Pat} {u v p q : ℕ} {B : Band U u v p}
    (O : Origin B) (C : Band V u v q) (pre : U<+:V) : Origin C := by
  have h : C.earlier=B.earlier ∧ C.rows.head?=B.rows.head? := by
    obtain ⟨W,e⟩ := pre
    have split := split_payload B C e.symm
    refine ⟨split.1,?_⟩
    rw [split.2,List.head?_append,O.seed]
    rfl
  exact ⟨O.source,O.oldU,O.oldV,O.oldParent,O.positive,O.order,O.oldAbove,O.gap,O.earlierBand,
    h.1.symm ▸ O.present,h.2.trans O.seed⟩

def Origin.clip {U V : Pat} {u v p q : ℕ} {B : Band U u v p}
    (O : Origin B) (C : Band V u v q) (pre : V<+:U) (nonempty : v+2<q) : Origin C := by
  have h : B.earlier=C.earlier ∧ B.rows.head?=C.rows.head? := by
    obtain ⟨W,e⟩ := pre
    have split := split_payload C B e.symm
    refine ⟨split.1,?_⟩
    have z := C.endAt
    have ne : C.rows≠[] := by intro e; simp [e] at z; omega
    rw [split.2]
    cases a : C.rows with
    | nil => exact (ne a).elim
    | cons r rs => rfl
  exact ⟨O.source,O.oldU,O.oldV,O.oldParent,O.positive,O.order,O.oldAbove,O.gap,O.earlierBand,
    h.1 ▸ O.present,h.2.symm.trans O.seed⟩

def init {U P : Pat} {u v p a c : ℕ} (B : Band U u v p)
    (source : U<+:P) (atP : P.length+1=c) (pos : 3<u) (uv : u<v) (vp : v+2<p)
    (pa : p<a) (ac : a<c) : Origin (band_seed P u v p a c atP uv vp pa ac) :=
  ⟨U,u,v,p,pos,uv,vp,pa,B,source.trans (List.prefix_append ..),rfl⟩

def Origin.copy {P U : Pat} (H : HeadExit P) {q : ℕ} {B : Band U H.u H.v q}
    (O : Origin B) (pre : U<+:H.swept) (lo : H.v+2<q) (hi : q<H.anchor) :
    Origin (copy_cert H B lo hi) := by
  let Q := HeadExit.fixedPrefix H
  let f := ribbonMap H.u H.v H.parent H.anchor H.site
  have shape : copyBand H B=Q++B.rows.map (mapRow f) := rfl
  have p := payload_of_shape (copy_cert H B lo hi) (fixed_at H) shape
  have sub : B.earlier<+:U := ⟨B.rows,B.shape.symm⟩
  have gap : O.oldParent<H.anchor :=
    O.gap.trans (by have := H.order; have := H.parentAbove; have := H.beforeAnchor; omega)
  refine ⟨O.source,O.oldU,O.oldV,O.oldParent,O.positive,O.order,O.oldAbove,gap,O.earlierBand,?_,?_⟩
  · rw [p.1]
    exact O.present.trans (sub.trans (pre.trans (List.prefix_append ..)))
  · rw [p.2,List.head?_map,O.seed,Option.map_some]
    exact congrArg some (mapped_seed H O.order O.oldAbove O.gap)

def Origin.copyPrefix {P U : Pat} {H : HeadExit P} {q : ℕ}
    (O : Origin H.band) (B : Band U H.u H.v q) (pre : U<+:H.earlier)
    (lo : H.v+2<q) (hi : q<H.anchor) : Origin (copy_cert H B lo hi) :=
  (O.clip B pre lo).copy H (pre.trans H.retained) lo hi

def Origin.toLink {P : Pat} {H : HeadExit P} (O : Origin H.band)
    (single : H.band.rows.length=1) : SeedLink H := by
  have pre : H.band.earlier<+:H.earlier := ⟨H.band.rows,H.band.shape.symm⟩
  refine ⟨O.source,O.oldU,O.oldV,O.oldParent,O.oldAbove,O.positive,O.order,O.gap,O.earlierBand,
    O.present.trans (pre.trans H.retained),?_⟩
  obtain ⟨r,e⟩ := List.length_eq_one_iff.mp single
  have head := O.seed
  rw [e,List.head?_singleton,Option.some.injEq] at head
  rw [e,head]

end LogicUnity.CrossRepo.WideBandOrigin

#print axioms LogicUnity.CrossRepo.WideBandOrigin.Origin.extend
#print axioms LogicUnity.CrossRepo.WideBandOrigin.Origin.copy
#print axioms LogicUnity.CrossRepo.WideBandOrigin.Origin.toLink
