import LogicUnity.CrossRepo.JointPinsCardinalCellPartition

/-!
# Changing the penultimate pin with an arbitrary common top

A measure-one set supplies three ordered points. The last merely
bounds the common top from below. The first two can serve as the
penultimate entries, with an arbitrary common initial segment.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

namespace Traces
namespace Width
variable {H : Set Ω} {n : ℕ}

def Mobile (H : Set Ω) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, a < b → Reach a b) ∧
    ∀ a ∈ H, ∀ b ∈ H, a < b → ∀ c ∈ H, b < c → ∀ z, c ≤ z →
      E 1 (cons a (fun _ => z)) (cons b (fun _ => z))

theorem mobile (M : NormalMeasure Ω) : ∃ H ∈ M.U, Mobile H := by
  obtain ⟨H,h,q⟩ := chart_set M
  have p (a : Ω) (ha : a ∈ H) (b : Ω) (hb : b ∈ H) (ab : a < b)
      (c : Ω) (hc : c ∈ H) (bc : b < c) (z : Ω) (cz : c ≤ z) :
      E 1 (cons a (fun _ => z)) (cons b (fun _ => z)) := by
    obtain ⟨d,hd,zd⟩ := M.above h z
    let X : ℕ → Ω := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
    have cd := cz.trans_lt zd
    have inc : ∀ i j, i < j → j ≤ 3 → X i < X j := by
      intro i j ij v
      have l : i ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> first | omega | simp [X]
      all_goals first | exact ab | exact bc | exact cd | exact ab.trans bc |
        exact bc.trans cd | exact (ab.trans bc).trans cd
    have m := q 3 X inc (by intro i t; interval_cases i <;> simp [X,ha,hb,hc,hd])
    have r := JointPins.chart m (n:=1) (I:=fun i => 2*i) (J:=fun i => 2*i+1)
      (by intros;omega) (by intros;omega) (by intros;omega) le_rfl
    have e := r.weaken (e:=z) (c:=z) cz le_rfl zd.le
      (by intro i t; obtain rfl : i = 0 := (by omega);exact bc.trans_le cz) (.inl (by omega))
    apply e.congr
    · intro i t
      interval_cases i <;> simp [Function.update,cons,X]
    intro i t
    interval_cases i <;> simp [Function.update,cons,X]
  refine ⟨H,h,⟨?_,p⟩⟩
  intro a ha b hb ab
  obtain ⟨c,hc,bc⟩ := M.above h b
  exact (p a ha b hb ab c hc bc c le_rfl).restrict (m:=0) (φ:=fun _ => 0)
    (by intros;omega) rfl (by omega)

theorem penultimate (h : Mobile H) (x y : ℕ → Ω)
    (inc : ∀ i j, i < j → j ≤ n+1 → x i < x j)
    (low : ∀ i < n, x i = y i) (top : x (n+1) = y (n+1))
    (u : x n ∈ H) (v : y n ∈ H) (l : x n < y n)
    {c : Ω} (t : c ∈ H) (p : y n < c) (w : c ≤ x (n+1)) :
    E (n+1) x y := by
  induction n generalizing x y with
  | zero =>
    have e := h.2 _ u _ v l c t p _ w
    apply e.congr
    · intro i a
      interval_cases i <;> rfl
    intro i a
    interval_cases i
    · rfl
    exact top
  | succ n ih =>
    let X (i : ℕ) := x (i+1)
    let Y (i : ℕ) := y (i+1)
    have r := ih X Y (fun i j a b => inc _ _ (Nat.succ_lt_succ a) (Nat.succ_le_succ b))
      (fun i a => low _ (Nat.succ_lt_succ a)) top u v l p w
    have d := r.param (p:=x 0) (inc 0 1 (by omega) (by omega))
    apply d.congr
    · rintro (_|i) _ <;> rfl
    rintro (_|i) _
    · exact low 0 (by omega)
    rfl

theorem common_first {x y u v : ℕ → Ω} (r : E (n+1) x y)
    (e : u 0 = v 0) (l : u 0 < x 0) (w : x 0 = y 0)
    (a : ∀ i ≤ n, x (i+1) = u (i+1)) (b : ∀ i ≤ n, y (i+1) = v (i+1)) :
    E (n+1) u v := by
  have d : u (n+1) = x (n+1) := (a n le_rfl).symm
  have t : v (n+1) = y (n+1) := (b n le_rfl).symm
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun F m => ?_⟩
  · rintro (_|i) (_|j) ij h
    · omega
    · rw [←a j (by omega)]
      exact l.trans (r.shape.left _ _ ij h)
    · omega
    rw [←a i (by omega),←a j (by omega)]
    exact r.shape.left _ _ ij h
  · rintro (_|i) (_|j) ij h
    · omega
    · rw [←e,←b j (by omega)]
      exact (l.trans_eq w).trans (r.shape.right _ _ ij h)
    · omega
    rw [←b i (by omega),←b j (by omega)]
    exact r.shape.right _ _ ij h
  · rintro (_|i) h
    · exact e.le
    rw [←a i (by omega),←b i (by omega)]
    exact r.shape.le _ h
  obtain ⟨f,q⟩ := r.respond F (fun p pF => (m p pF).trans_eq t)
  refine ⟨f,q.mono,fun p pF k => q.fix _ pF (k.trans l),?_,
    fun p pF => (q.bound p pF).trans_eq d.symm,q.keep⟩
  rintro (_|i) h
  · rw [←e]
    exact fun pF => q.fix _ pF l
  rw [←a i (by omega),←b i (by omega)]
  exact q.pin _ h

end Width
end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.mobile
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.penultimate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.common_first
