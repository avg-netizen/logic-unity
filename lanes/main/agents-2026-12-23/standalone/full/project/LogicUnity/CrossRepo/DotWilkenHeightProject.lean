-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightProject; 35 of 193 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightChart

/-! # DotWilkenHeightProject

9 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`rhoPin`, `rhoPin_split`, `rhoPin_mem`, `rhoPin_coords`, `rhoPin_eq_of_dvd`, `lift_rhoPin`, `lift_mul_add`,
`BelowAgreement`, `pullRelative`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel2_le_rel1 admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnSerialCalibration (rows2_rows1)

open RnCarlsonIncompressible

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering IsRhoEmb lemma_2_2_3 lemma_2_4_2_imp_3 lemma_2_4_3_imp_1)

noncomputable def rhoPin (α x : O) : O := α*(x/α)

theorem rhoPin_split (α x : O) : rhoPin α x+x%α=x := Ordinal.div_add_mod x α

theorem rhoPin_mem {α x : O} (p : 0<α) {X : Finset O}
    (cl : IsRhoClosed α (↑X : Set O)) (xX : x∈X) : rhoPin α x∈X :=
  (lemma_2_2_3 p).mp cl _ _ (dvd_mul_right _ _) (Ordinal.mod_lt _ p.ne')
    ((rhoPin_split α x).symm ▸ xX)

theorem rhoPin_coords {α q r : O} (rα : r<α) :
    rhoPin α (α*q+r)=α*q ∧ (α*q+r)%α=r := by
  have c := chart_coords (v:=0) (q:=q) rα
  simpa [rhoPin,slot,rem] using And.intro (congrArg (α*·) c.1) c.2

theorem rhoPin_eq_of_dvd {α x : O} (p : 0<α) (d : α∣x) : rhoPin α x=x := by
  obtain ⟨q,rfl⟩ := d
  simpa only [add_zero] using (rhoPin_coords (q:=q) (r:=0) p).1

theorem lift_rhoPin {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) :
    liftChart rows α v (rhoPin α x)=pin v (kappaVal rows α) (liftChart rows α v x) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have c := (chart_coords (v:=0) (q:=x/α) (r:=0) a0)
  simp only [zero_add,add_zero,slot,rem,Ordinal.sub_zero] at c
  unfold liftChart at *
  rw [rhoPin,c.1,c.2,kappaVal_zero hR,add_zero,pin,slot]
  have e := chart_coordinates hR (v:=v) (x:=x) aa ep
  exact congrArg (fun t=>v+kappaVal rows α*t) e.1.symm

theorem lift_mul_add {rows : Rows} {α v m t : O} (ta : t<α) :
    liftChart rows α v (α*m+t)=v+kappaVal rows α*m+kappaVal rows t := by
  have e := chart_coords (v:=0) (q:=m) ta
  simp only [zero_add,slot,rem,Ordinal.sub_zero] at e
  simp only [liftChart,e.1,e.2]

structure BelowAgreement (rows : Rows) (α v L : O) : Prop where
  first : ∀ a b, 0<a → a<L → b<L →
    (rel1 α a b ↔ rows 1 (liftChart rows α v a) (liftChart rows α v b))
  second : ∀ a b, 0<a → a<L → b<L →
    (rel2 α a b ↔ rows 2 (liftChart rows α v a) (liftChart rows α v b))

noncomputable def pullRelative (rows : Rows) (α v : O) (f : O→O) (x : O) : O :=
  α*slot v (kappaVal rows α) (f (liftChart rows α v (rhoPin α x)))+x%α

end LogicUnity.CrossRepo.DotWilkenHeight
