import LogicUnity.Lanes.AstraC3.RankRanges
import LogicUnity.Lanes.AstraC3.Endpoints

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- With invertible ternary zero, binary one has image contained in that of
binary zero. Equal binary ranks make ternary one injective on the stable image. -/
theorem endpoint_four_of_equal_ranks {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) (rankEq : F.rank = T.rank) (tr : F.trace ≠ 0) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  have ⟨tstep,_,_,_,_,_⟩ := image_invariant rel ha (U:=⊤) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  have tf : blockImage T = blockImage F := eq_img (by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,_,e⟩ := tstep w Submodule.mem_top;exact ⟨v,e⟩) rankEq.le
  have inv := inv_of_onto (into_intertwiner rel.t0.symm) (onto_intertwiner rel.t0.symm ha)
  rw [tf] at inv
  have dec (n : ℕ) : filtration F (n+1) ≤ filtration F n := by
    rintro _ ⟨v,hv,rfl⟩
    exact (filtration_data rel ha n).1 _ hv
  have desc : Antitone (filtration F) := antitone_nat_of_succ_le dec
  have one : filtration F 1 = blockImage F := by change Submodule.map F.mulVecLin ⊤ = _;simp
  apply endpoint_four_local rel ha tr
  intro n _ stable
  apply Or.inl
  intro v hv hz
  apply inv.2 v _ hz
  rw [← one]
  cases n with
  | zero => rw [stable];exact hv
  | succ n => exact desc (by omega) hv

/-- The equality can be tested after component compression. -/
theorem no_strict_of_endpoint_equal_ranks (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (endpoint : (leading I .d0).det ≠ 0 ∨ (leading I .d2).det ≠ 0)
    (rankEq : (componentDigit I .f).rank = (componentDigit I .t).rank) :
    ∀ r, ¬ I.StrictlyOrients r := by
  have rel := radix_components I hw
  have quad : let F := componentDigit I .f
              let D := fun k : ℕ => F^k * (componentDigit I .t - F)
              ∀ a b c d, D a * D b * D c * D d = 0 := by
    rcases endpoint with a | c
    · exact endpoint_four_of_equal_ranks rel ((component_det I (a:=.d0) trivial).trans_ne a)
        rankEq (compressed_f_trace_pos I h00).ne'
    · let G := componentDigit I
      have reverse : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
        ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
      exact swap_four _ _ (endpoint_four_of_equal_ranks reverse
        ((component_det I (a:=.d2) trivial).trans_ne c) rankEq.symm (compressed_digit_trace_pos I .t h00).ne')
  apply Moments4.no_strict_of_bitDegree4 I hw h00
  intro m hm
  simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I quad) m hm]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.endpoint_four_of_equal_ranks
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_endpoint_equal_ranks
