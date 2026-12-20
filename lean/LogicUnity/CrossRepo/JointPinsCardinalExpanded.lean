import LogicUnity.CrossRepo.JointPinsCardinalLanguage

/-!
# Direct simultaneous realization with all signs

The tests for the two native diagrams, all symbols of the expansion
and the prescribed equation can all be met below the gap number.
The equation is enforced globally, including off the tested set.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Direct
variable {F : Set (IterUlt M)} {ι : Type u} {n : ℕ}

abbrev Jobs (F : Set I) (ι : Type u) :=
  Tests F ⊕ F ⊕ (List F × ι)

theorem jobs (b : #F < gapSize M n) (d : #ι < gapSize M n) : #(Jobs F ι) < gapSize M n := by
  haveI := infinite_base M
  let c := max (#Ω) (max (#F) (#ι))
  have o : #Ω < gapSize M n := (selector_bounds M).1.trans_le (gap_bounds M n).1
  have v : c < gapSize M n := max_lt o (max_lt b d)
  have m : ℵ₀ ≤ c := (aleph0_le_mk Ω).trans (le_max_left _ _)
  have u : #F ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have k : #ι ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have l : #(List F) ≤ c := (mk_list_le_max F).trans (max_le m u)
  have f : Cardinal.lift.{u} (#Fm) ≤ c :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=Fm))).trans (by simpa using m)
  simp only [Jobs,Tests,mk_sum,mk_prod,mk_nat,lift_id,lift_uzero,lift_aleph0]
  exact (add_le_of_le m (add_le_of_le m (mul_le_of_le m l f)
    (mul_le_of_le m l (mul_le_of_le m l m))) (add_le_of_le m u (mul_le_of_le m l k))).trans_lt v

theorem evaluator (n : ℕ) (y : I)
    (w : ∀ z, kShift M z ∈ F →
      AE M {t | val (kShift M z) (place n y t) = val z (place n y t ∘ skipSecond)}) :
    ∃ f : I → I, (∀ z, f (kShift M z) = advance M n z) ∧
      ∀ p ∈ F, AE M {t | val (f p) t = val p (place n y t)} := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let f (x : I) := if h : x ∈ Set.range (kShift M) then advance M n h.choose else
    ofFn M (Full.Thin.arity (axis n y) (rep x).arity) d (fun t => val x (place n y t))
  have eq (z : I) : f (kShift M z) = advance M n z := by
    have h := Set.mem_range_self (f:=kShift M) z
    exact (dif_pos h).trans
      (congrArg (advance M n) ((skip_mover M).mono.injective h.choose_spec))
  refine ⟨f,eq,fun p t => ?_⟩
  by_cases h : p ∈ Set.range (kShift M)
  · obtain ⟨z,rfl⟩ := h
    rw [eq]
    exact along n y z (w z t)
  simp only [f,dif_neg h]
  exact val_ofFn d (fun _ _ r => val_congr p (Full.Thin.supported (axis n y) id r))

theorem expanded (R : ι → Extra Ω) (b : #F < gapSize M n) (d : #ι < gapSize M n) :
    Expanded n R F := by
  classical
  haveI : Nonempty I := ⟨seed (M:=M) 0⟩
  let inv := Function.invFun (kShift M)
  let T : Jobs F ι → Set (ℕ → Ω)
    | .inl (.inl (L,φ)) => fmTest φ (listed L)
    | .inl (.inr (L,K,m)) => rowTest m (listed L) (listed K)
    | .inr (.inl p) => {t | val (kShift M (inv p.val)) t = val (inv p.val) (t ∘ skipSecond)}
    | .inr (.inr (L,i)) => check (R i) (listed L)
  have u : ∀ i, AE M (T i) := by
    rintro ((⟨L,φ⟩|⟨L,K,m⟩)|p|⟨L,i⟩)
    · exact ae_fm _ _
    · exact ae_row _ _ _
    · exact val_shift skipSecond_strict _
    exact extra_ae _ _
  obtain ⟨y,_,_,t⟩ := pull (jobs b d) T u
  obtain ⟨f,e,q⟩ := evaluator (F:=F) n y (fun z h => by
    have r : inv (kShift M z) = z := Function.leftInverse_invFun (skip_mover M).mono.injective z
    simpa only [T,r,Set.mem_setOf_eq] using t (.inr (.inl ⟨kShift M z,h⟩)))
  refine ⟨f,⟨?_,?_⟩,e,?_⟩
  · intro φ x r
    obtain ⟨L,w⟩ := segment r
    have a := eval_fm (g:=place n y) (f:=f) (φ:=φ) (x:=listed L)
      (t (.inl (.inl (L,φ)))) (fun i k => q _ ((w i k).symm ▸ r i k))
    exact (sat_congr _ w).symm.trans (a.trans (sat_congr _ fun i k => congrArg f (w i k)))
  · intro m x z r
    obtain ⟨L,w⟩ := segment (x:=x) (n:=m+1) (fun i k => (r i (Nat.le_of_lt_succ k)).1)
    obtain ⟨K,v⟩ := segment (x:=z) (n:=m+1) (fun i k => (r i (Nat.le_of_lt_succ k)).2)
    have X (i) (k : i ≤ m) := w i (Nat.lt_succ_of_le k)
    have Y (i) (k : i ≤ m) := v i (Nat.lt_succ_of_le k)
    have a := eval_row (g:=place n y) (f:=f) (n:=m) (x:=listed L) (y:=listed K)
      (t (.inl (.inr (L,K,m)))) (fun i k => q _ ((X i k).symm ▸ (r i k).1))
      (fun i k => q _ ((Y i k).symm ▸ (r i k).2))
    exact (row_congr X Y).symm.trans (a.trans (row_congr
      (fun i k => congrArg f (X i k)) (fun i k => congrArg f (Y i k))))
  intro i x r
  obtain ⟨L,w⟩ := segment r
  have a := eval_extra (g:=place n y) (r:=f) (x:=listed L) (R i)
    (t (.inr (.inr (L,i)))) (fun j k => q _ ((w j k).symm ▸ r j k))
  exact (extra_congr _ w).symm.trans (a.trans (extra_congr _ fun j k => congrArg f (w j k)))

theorem plain (b : #F < gapSize M n) :
    ∃ f, DiagramOn F f ∧ ∀ z, f (kShift M z) = advance M n z := by
  have l := (selector_bounds M).1.trans_le (gap_bounds M n).1
  obtain ⟨f,d,e,_⟩ := expanded (fun _ : Ω => binary (fun _ _ => True)) b l
  exact ⟨f,d,e⟩

theorem signed (b : #F < gapSize M 2) : Signed F := by
  obtain ⟨f,d,e⟩ := plain b
  exact ⟨f,d,fun z => (e z).trans (two M _)⟩

theorem gap_le_threshold (M : NormalMeasure Ω) : gapSize M 2 ≤ threshold M := by
  obtain ⟨F,e,h⟩ := (signed_exact M).1
  exact le_of_not_gt fun l => h (signed (e.trans_lt l))

theorem levels (M : NormalMeasure Ω) :
    #Ω < pseudoNumber Ω ∧ pseudoNumber Ω ≤ selectorSize M ∧
      selectorSize M ≤ gapSize M 1 ∧ gapSize M 1 ≤ gapSize M 2 ∧
      gapSize M 2 ≤ threshold M ∧ threshold M ≤ Order.cof (Set.Iio (seed (M:=M) 1)) ∧
      Order.cof (Set.Iio (seed (M:=M) 1)) ≤ 2 ^ #Ω :=
  ⟨(cardinal_chain M).1,(cardinal_chain M).2.1,(gap_bounds M 1).1,gap_mono M (by decide),
    gap_le_threshold M,(threshold_bounds M).2,seed_cof_upper M⟩

end Direct

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.jobs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.evaluator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.expanded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.gap_le_threshold
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.levels
