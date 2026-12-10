import LogicUnity.Lanes.AstraC3.NoRegularMiddle
import LogicUnity.Lanes.AstraC3.OneBinary

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- A strict exact-leading interpretation must lose at least one further rank
in these mixed two-letter words. -/
def mixedDrop (I : MatrixInterp 4) : Prop :=
  let G := leading I
  (G .f * G .d2).rank ≤ 2 ∨ (G .t * G .d0).rank ≤ 2 ∨
    ((G .f * G .d1).rank ≤ 2 ∧ (G .t * G .d1).rank ≤ 2)

theorem strict_exact_residual (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    digitRanks I = [3,3,3,3,3] ∧ mixedDrop I := by
  let G := leading I
  have tr (s : Sym) : (G s).trace ≠ 0 := by
    have e : (componentDigit I s).trace = (G s).trace := by
      simp [G,componentDigit,componentPart,Matrix.trace,Matrix.diag,returns_refl]
    exact e ▸ (compressed_digit_trace_pos I s h00).ne'
  have sk {s} (h : (G s).det = 0) (hd : IsDigit s) : (G s).rank = 3 :=
    rank_three_of_singular h (strict_rank_ge_three I hw h00 hs hd)
  have f : (G .f).rank = 3 := sk (by
    by_contra reg; exact no_strict_of_exact_one_binary I h00 hw rel (Or.inl reg) r hs) trivial
  have t : (G .t).rank = 3 := sk (by
    by_contra reg; exact no_strict_of_exact_one_binary I h00 hw rel (Or.inr reg) r hs) trivial
  have b : (G .d1).rank = 3 := sk (by
    by_contra reg; exact no_strict_of_regular_middle I h00 hw reg r hs) trivial
  have kill (q : let D := fun k : ℕ => (G .f)^k * (G .t-G .f)
                 ∀ i j k l, D i * D j * D k * D l = 0) : False := by
    apply Moments4.no_strict_of_bitDegree4 I hw h00 _ r hs
    intro m hm
    simp [MatrixInterp.coef,five_differences_of_four I q m hm]
  have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
    ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
  have a : (G .d0).rank = 3 := sk (by
    by_contra reg; exact kill (endpoint_four_of_equal_ranks rel reg (f.trans t.symm) (tr .f))) trivial
  have c : (G .d2).rank = 3 := sk (by
    by_contra reg
    exact kill (swap_four _ _ (endpoint_four_of_equal_ranks rev reg (t.trans f.symm) (tr .t)))) trivial
  constructor
  · change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _
    rw [f,t,a,b,c]
  · by_contra h
    have rank3 {M N : Block} (m : M.rank = 3) (p : ¬ (M*N).rank ≤ 2) : (M*N).rank = 3 := by
      have u := Matrix.rank_mul_le_left M N
      omega
    have fc := rank3 f (fun n => h (Or.inl n) : ¬ (G .f * G .d2).rank ≤ 2)
    have ta := rank3 t (fun n => h (Or.inr (Or.inl n)) : ¬ (G .t * G .d0).rank ≤ 2)
    by_cases l : (G .f * G .d1).rank ≤ 2
    · have tb := rank3 t (fun n => h (Or.inr (Or.inr ⟨l,n⟩)) : ¬ (G .t * G .d1).rank ≤ 2)
      exact kill (swap_four _ _ (mixed_rank_four rev t f b ta fc tb (tr .t)))
    · exact kill (mixed_rank_four rel f t b fc ta (rank3 f l) (tr .f))

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_exact_residual
