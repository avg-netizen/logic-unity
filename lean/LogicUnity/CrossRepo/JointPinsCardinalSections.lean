import LogicUnity.CrossRepo.JointPinsCardinalThinning
import LogicUnity.CrossRepo.CoiterateSmallMeasures

/-!
# Thinning an arbitrary sequence of points above the first seed

An element in the interval from seed n to seed n+1 has a representative
of arity n+1. Once the first n coordinates are fixed, the last one is
unary. There are only as many such sections as points of the base.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)

theorem level_rep {x : I} (l : s 0 ≤ x) :
    ∃ n, ∃ f : (Fin (n+1) → Ω) → Ω, s n ≤ x ∧ cls M (n+1) f = x := by
  classical
  obtain ⟨n,v,w⟩ : ∃ n, s n ≤ x ∧ x < s (n+1) := by
    have t : ∃ i, x < s i := Quotient.inductionOn x fun b => ⟨_,arity_le_lt_seed M b.fn⟩
    have nz : Nat.find t ≠ 0 := fun e =>
      l.not_gt (by simpa only [e] using Nat.find_spec t)
    refine ⟨Nat.find t - 1,le_of_not_gt (Nat.find_min t (by omega)),?_⟩
    rw [show Nat.find t - 1 + 1 = Nat.find t by omega]
    exact Nat.find_spec t
  obtain ⟨f,h⟩ := exists_arity_le_of_lt_seed M w
  exact ⟨n,f,v,h.symm⟩

theorem last_ae {n : ℕ} {P : (Fin (n+1) → Ω) → Prop}
    (u : ∀ w : Fin n → Ω, {z | P (Fin.snoc w z)} ∈ M.U) :
    AE M {t | P fun i => t i} := by
  have v := (CoiterateSmallMeasures.prodMem_snoc M
    (fun w : Fin n → Ω => {z | P (Fin.snoc w z)})).mpr
      (prodMem_mono M (fun w _ => u w) (prodMem_univ M n))
  refine ⟨n+1,prodMem_mono M ?_ v⟩
  intro x m t h
  have a : Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last n)) = x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  change P (Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last n))) at m
  rw [a] at m
  exact (congrArg P (funext h)).mpr m

theorem section_high {n : ℕ} {f : (Fin (n+1) → Ω) → Ω}
    (l : s n ≤ cls M (n+1) f) : AE M {t | t n ≤ f fun i => t i} := by
  have u : AE M {t | val (s n) t ≤ val (cls M (n+1) f) t} := by
    rcases l.eq_or_lt with e|e
    · rw [e]
      exact ae_of_forall (fun _ => le_rfl)
    exact ((lt_iff_ae _ _).mp e).mono fun _ h => le_of_lt h
  refine (u.inter ((val_seed n).inter (val_cls f))).mono fun t h => ?_
  exact le_trans (Eq.symm h.2.1).le (le_trans h.1 (le_of_eq h.2.2))

theorem thin_sequence {ι : Type u} (X : ℕ → I) (o : ∀ j, s 0 ≤ X j)
    (l : #ι < selectorSize M) (T : ι → Set Ω) (h : ∀ i, T i ∈ M.U) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ j i, AE M {t | g (val (X j) t) ∈ T i} := by
  haveI := infinite_base M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  choose N F v e using fun j => level_rep (o j)
  let A (p : ℕ × List Ω) (z : Ω) :=
    F p.1 (Fin.snoc (fun j => p.2.getD j d) z)
  have b : #(ℕ × List Ω) ≤ #Ω := by
    rw [mk_prod,mk_nat,lift_aleph0,lift_uzero,mk_list_eq_mk]
    exact mul_le_of_le (aleph0_le_mk Ω) (aleph0_le_mk Ω) le_rfl
  obtain ⟨g,m,w⟩ := strict_thinning b A l T h
  refine ⟨g,m,fun j i => ?_⟩
  have u (x : Fin (N j) → Ω) :
      {z | z ≤ F j (Fin.snoc x z) → g (F j (Fin.snoc x z)) ∈ T i} ∈ M.U := by
    have a : (fun k : Fin (N j) => (List.ofFn x).getD k d) = x := by
      funext k
      simp [List.getD_eq_getElem?_getD,k.isLt]
    have t := w (j,List.ofFn x) i
    simp only [A,a] at t
    exact t
  have q := last_ae (M:=M)
    (P:=fun x => x (Fin.last (N j)) ≤ F j x → g (F j x) ∈ T i)
    (fun x => by simpa only [Fin.snoc_last] using u x)
  have r := section_high (f:=F j) ((v j).trans_eq (e j).symm)
  rw [←e j]
  refine ((q.inter r).inter (val_cls (F j))).mono fun t m => ?_
  exact (congrArg (fun y => g y ∈ T i) m.2).mpr (m.1.1 m.1.2)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.level_rep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.last_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.thin_sequence
