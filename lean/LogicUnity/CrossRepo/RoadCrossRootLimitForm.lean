import LogicUnity.CrossRepo.RoadCrossRootLimitTwin

/-!
# CROSS-ROOT: the form of a limit tape

* `limit_last`: a limit tape ends with a row `([0,1,2,p,q,w],3)`.
* `close_form`: a tape `stem ++ R ++ [nodeRow p (slot R)]` with `4 ≤ p ≤ slot R` is the closing
  row `stem ++ closeAt U S` over the base `U = R.take (p-4)` with segment `S = R.drop (p-4)`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product

theorem limit_last {P : Pat} (h : Raw.case P = .limit) :
    ∃ (D : Pat) (p q w : ℕ), P = D ++ [([0,1,2,p,q,w],3)] := by
  unfold Raw.case at h
  split_ifs at h
  unfold Raw.kind at h
  split_ifs at h
  rcases List.eq_nil_or_concat P with rfl|⟨D,r,rfl⟩
  · simp at h
  · obtain ⟨s,l⟩ := r
    rw [List.concat_eq_append,List.getLast?_concat] at h
    simp only at h
    split_ifs at h with c
    obtain ⟨t3,l6,rfl⟩ := c
    match s, t3, l6 with
    | [x0,x1,x2,p,q,w], t3, _ =>
      simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at t3
      obtain ⟨rfl,rfl,rfl⟩ := t3
      exact ⟨D,p,q,w,by rw [List.concat_eq_append]⟩

theorem close_form (R : Pat) {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ slot R) :
    stem ++ (R ++ [nodeRow p (slot R)]) =
      stem ++ closeAt (R.take (p-4)) (R.drop (p-4)) := by
  have l : p - 4 ≤ R.length := by
    rw [slot_eq] at hi
    omega
  unfold closeAt
  rw [List.take_append_drop,slot_eq (R.take (p-4)),List.length_take,Nat.min_eq_left l,
    show 4 + (p - 4) = p by omega]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limit_last
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.close_form
