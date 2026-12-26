-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightExpandGeometry; 70 of 86 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightExpandAux

/-! # DotWilkenHeightExpandGeometry

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`Expansion`, `expand_geometry`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering lemma_2_4_1_imp_2)

structure Expansion {rows : Rows} (α v L : O) (Z : Finset O) (g : O→O) : Prop where
  constants : ∀ z∈Z, α ∣ g (lowerChart rows α v (pin v (kappaVal rows α) z))
  clip : ∀ z∈Z, g (lowerChart rows α v z)=
    g (lowerChart rows α v (pin v (kappaVal rows α) z)) +
      kIndex (rem v (kappaVal rows α) z)
  monotone : StrictMonoOn (expandCover rows α v g) (↑Z : Set O)

theorem expand_geometry {rows : Rows} (hR : presents (·≤2) false rows)
    {α v L : O} (aa : α<A) (ep : (ω:O)^α=α)
    {Z : Finset O} (zl : ∀ z∈Z,v≤z)
    (Zpin : ∀ z∈Z,pin v (kappaVal rows α) z∈Z)
    {g : O→O}
    (G : IsRhoCovering α (rel1 α) (rel2 α)
      (↑(Z.image (lowerChart rows α v)) : Set O) g) :
    Expansion (rows:=rows) α v L Z g := by
  classical
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let low := lowerChart rows α v
  let p := pin v k
  let s := slot v k
  let r := rem v k
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have C (z : O) (hz : z∈Z) : g (low z)=g (low (p z))+kIndex (r z) ∧ α∣g (low (p z)) := by
    have a : α∣low (p z) := by
      change α∣lowerChart rows α v (pin v k z)
      rw [lower_pin hR kp]
      exact dvd_mul_right _ _
    have ra := (lt_kappaVal_iff_kIndex_lt hR aa).1 (rem_lt (v:=v) (x:=z) kp)
    have e := lower_split hR (v:=v) (x:=z) kp
    have mem : low (p z)+kIndex (r z)∈(↑(Z.image low) : Set O) := by
      rw [←e]
      exact Finset.mem_image_of_mem _ hz
    have w := lemma_2_4_1_imp_2 ap G.1 G.2.1 (low (p z)) (kIndex (r z)) a ra mem
    rw [←e] at w
    exact w
  refine ⟨fun z hz=>(C _ hz).2,fun z hz=>(C _ hz).1,?_⟩
  intro x hx y hy xy
  change x∈Z at hx
  change y∈Z at hy
  have ex := slot_split (k:=k) (zl _ hx)
  have ey := slot_split (k:=k) (zl _ hy)
  have se : s x≤s y := by
    by_contra! e
    exact xy.not_gt (ey ▸ ex ▸ cell_order (v:=v) (s:=r x) kp (rem_lt kp) e)
  rcases se.lt_or_eq with se|se
  · have lowlt : low (p x)<low (p y) := by
      change lowerChart rows α v (pin v k x)<lowerChart rows α v (pin v k y)
      rw [lower_pin hR kp,lower_pin hR kp]
      exact (mul_lt_mul_iff_right₀ ap).mpr se
    have mx : low (p x)∈(↑(Z.image low) : Set O) := Finset.mem_image_of_mem _ (Zpin _ hx)
    have my : low (p y)∈(↑(Z.image low) : Set O) := Finset.mem_image_of_mem _ (Zpin _ hy)
    have q := G.2.1.1 mx my lowlt
    obtain ⟨a,e₁⟩ := (C _ hx).2
    obtain ⟨b,e₂⟩ := (C _ hy).2
    rw [e₁,e₂] at q
    have ab := (mul_lt_mul_iff_right₀ ap).mp q
    change lift (g (low (p x)))+r x < lift (g (low (p y)))+r y
    rw [e₁,e₂,←add_zero (α*a),←add_zero (α*b)]
    change liftChart rows α v (α*a+0)+r x < liftChart rows α v (α*b+0)+r y
    rw [lift_mul_add ap,lift_mul_add ap,kappaVal_zero hR,add_zero,add_zero]
    exact cell_order (v:=v) (s:=r y) kp (rem_lt kp) ab
  · have pe : p x=p y := congrArg (fun t=>v+k*t) se
    have rr : r x<r y := (add_lt_add_iff_left (p y)).mp
      (calc p y+r x = x := (congrArg (·+r x) pe.symm).trans ex
          _ < y := xy
          _ = p y+r y := ey.symm)
    change lift (g (low (p x)))+r x < lift (g (low (p y)))+r y
    rw [pe]
    exact (add_lt_add_iff_left _).mpr rr

end LogicUnity.CrossRepo.DotWilkenHeight
