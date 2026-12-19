import LogicUnity.CrossRepo.RealizeMixedClosed
import LogicUnity.CrossRepo.MeasuredChain

/-!
# The cofinality test at every seed of every mixed iteration

Unary functions of one seed are cofinal in the whole part supported
at or below its index. Thus closure of a proper initial segment under
the ground unary functions detects seeds from below.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

omit [LinearOrder I] in
include S in
theorem name_bound (M : NormalMeasure Ω) (g : Fn I Ω) (b : Ω) :
    ∃ c : Ω, ∀ s, (∀ i ∈ g.F, s i < b) → g.f s < c := by
  let e := Fintype.equivFin g.F
  let read := fun (t : Fin (Fintype.card g.F) → Set.Iio b) =>
    Function.extend (Subtype.val : g.F → I) (fun i => (t (e i)).val) (dflt S)
  let H := fun t => Set.Ioi (g.f (read t))
  have h := MeasuredChain.idx_fin_pow (MeasuredChain.idx_iio (W:=M) b) (Fintype.card g.F)
  obtain ⟨c,u⟩ := M.U.nonempty_of_mem (h H (fun _ => M.tail _))
  refine ⟨c,fun s a => ?_⟩
  let t := fun k => (⟨s (e.symm k),a _ (e.symm k).prop⟩ : Set.Iio b)
  have r : g.f (read t) < c := Set.mem_iInter.mp u t
  refine (g.sup s (read t) ?_).trans_lt r
  intro i m
  have d : read t i = (t (e ⟨i,m⟩)).val :=
    (show Function.Injective (Subtype.val : g.F → I) from Subtype.val_injective).extend_apply
      (fun j => (t (e j)).val) (dflt S) ⟨i,m⟩
  simp only [d,t,Equiv.symm_apply_apply]

theorem unary_above (i : I) (x : Ult S) (a : ∀ j ∈ support S x, j ≤ i) :
    ∃ f, x < unary S f (seed S i) := by
  let g := name S x
  choose b p using fun z => (S i).U.nonempty_of_mem ((S i).tail z)
  choose f q using fun z => name_bound S (S i) g (b z)
  have u (j : g.F) : AE S {s | s j < b (s i)} := by
    rcases (a j j.prop).eq_or_lt with e|l
    · exact ae_of_forall S fun s => by change s j < _; rw [e];exact p _
    have w : AE S {s | s j < s i} := seed_increasing S l
    exact w.mono fun s h => lt_trans h (p _)
  refine ⟨f,?_⟩
  rw [←mk_name S x]
  exact (ae_finite S _ u).mono fun s m => q _ s (fun j h => m ⟨j,h⟩)

theorem unary_below {i : I} {x : Ult S} (l : x < seed S i) (f : Ω → Ω) :
    unary S f x < seed S i :=
  (lt_seed_iff S _ _).mpr fun j h => (lt_seed_iff S _ _).mp l j (unary_support S f x h)

theorem lower_iff (x : Ult S) :
    x ∈ Set.range (seed S) ↔ (∀ c, konst S c < x) ∧
      ∀ y < x, ∀ f, unary S f y < x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun c => konst_lt_seed S c i,fun _ l => unary_below S l⟩
  rintro ⟨high,low⟩
  have ne : (support S x).Nonempty := by
    by_contra n
    obtain ⟨c,e⟩ := (support_empty S x).mp (Finset.not_nonempty_iff_eq_empty.mp n)
    exact (high c).ne e.symm
  let i := (support S x).max' ne
  have h : i ∈ support S x := Finset.max'_mem _ ne
  have le : seed S i ≤ x := le_of_not_gt fun l => lt_irrefl i ((lt_seed_iff S _ _).mp l i h)
  rcases le.eq_or_lt with e|l
  · exact ⟨i,e⟩
  obtain ⟨f,t⟩ := unary_above S i x (fun _ m => Finset.le_max' _ _ m)
  exact (t.not_ge (low _ l f).le).elim

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.name_bound
#print axioms LogicUnity.CrossRepo.MixedIter.unary_above
#print axioms LogicUnity.CrossRepo.MixedIter.unary_below
#print axioms LogicUnity.CrossRepo.MixedIter.lower_iff
