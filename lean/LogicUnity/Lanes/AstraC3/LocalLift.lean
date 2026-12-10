import LogicUnity.Lanes.AstraC3.LocalBlocks

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private def lives (I : MatrixInterp 4) (o : Fin 4) (v : V4) :=
  ∀ i, ¬ InClass I o i → v i = 0

private theorem coord (I : MatrixInterp 4) (o : Fin 4) {s} (hd : IsDigit s) (v : V4) (hv : lives I o v) :
    lives I o (componentDigit I s *ᵥ v) ∧ localDigit I o s *ᵥ v = componentDigit I s *ᵥ v := by
  classical
  have off (i j) (hi : ¬ InClass I o i) (hj : InClass I o j) : componentDigit I s i j = 0 := by
    by_cases ret : returnsTo I j i
    · by_cases z : leading I s i j = 0
      · simp [componentDigit,componentPart,z]
      · exact (hi ⟨returns_trans I (leading_supported I hd i j z) hj.1,returns_trans I hj.2 ret⟩).elim
    · simp [componentDigit,componentPart,ret]
  constructor
  · intro i hi
    change ∑ j, componentDigit I s i j * v j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : InClass I o j
    · simp [off _ _ hi hj]
    · simp [hv _ hj]
  · funext i
    change ∑ j, localDigit I o s i j * v j = ∑ j, componentDigit I s i j * v j
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : InClass I o j
    · by_cases hi : InClass I o i
      · simp [localDigit,localBlock,hi,hj,componentDigit,componentPart,returns_trans I hj.1 hi.2]
      · have ne : i ≠ j := fun e => hi (e ▸ hj)
        simp [localDigit,localBlock,hi,Matrix.one_apply_ne ne,off _ _ hi hj]
    · simp [hv _ hj]

/-- Four compressed differences vanish if they vanish in every individual
component padded by an identity on its complement. -/
theorem four_of_local (I : MatrixInterp 4)
    (quad : ∀ o : Fin 4, let F := localDigit I o .f
                         let D := fun k : ℕ => F^k * (localDigit I o .t-F)
                         ∀ a b c d, D a * D b * D c * D d = 0) :
    let F := componentDigit I .f
    let D := fun k : ℕ => F^k * (componentDigit I .t-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  let F := componentDigit I .f
  let T := componentDigit I .t
  let B := fun k : ℕ => F^k * (T-F)
  change ∀ a b c d : ℕ, B a * B b * B c * B d = 0
  intro a b c d
  ext i o
  let f := localDigit I o .f
  let t := localDigit I o .t
  let D := fun k : ℕ => f^k * (t-f)
  have power (k : ℕ) (v) (hv : lives I o v) : lives I o (F^k *ᵥ v) ∧ f^k *ᵥ v = F^k *ᵥ v := by
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      rw [pow_succ',pow_succ' f,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih.2]
      exact coord I o (s:=.f) trivial _ ih.1
  have agree (k : ℕ) (v) (hv : lives I o v) : lives I o (B k *ᵥ v) ∧ D k *ᵥ v = B k *ᵥ v := by
    obtain ⟨ft,fe⟩ := coord I o (s:=.f) trivial v hv
    obtain ⟨tt,te⟩ := coord I o (s:=.t) trivial v hv
    have diff : lives I o (T *ᵥ v - F *ᵥ v) := fun i hi => by simp [T,F,tt _ hi,ft _ hi]
    have h := power k _ diff
    simpa only [B,D,f,t,F,T,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,fe,te] using h
  let v : V4 := Pi.single o 1
  have hv : lives I o v := by
    intro j hj
    have ne : j ≠ o := by rintro rfl;exact hj ⟨returns_refl I _,returns_refl I _⟩
    simp [v,Pi.single_apply,ne]
  have e := congrArg (fun M : Block => M *ᵥ v) (quad o a b c d)
  change (D a * D b * D c * D d) *ᵥ v = 0 *ᵥ v at e
  simp only [← Matrix.mulVec_mulVec,Matrix.zero_mulVec] at e
  rw [(agree d _ hv).2,(agree c _ (agree d _ hv).1).2,(agree b _ (agree c _ (agree d _ hv).1).1).2,
      (agree a _ (agree b _ (agree c _ (agree d _ hv).1).1).1).2] at e
  simp only [Matrix.mulVec_mulVec] at e
  simpa [v,Matrix.mulVec,dotProduct,Pi.single_apply,B,F,T,Matrix.mul_assoc] using congrFun e i

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.four_of_local
