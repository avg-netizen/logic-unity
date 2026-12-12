import LogicUnity.CrossRepo.WideArchiveWord

/-! In the exact packed word, the old E-index decision
is visible as the label just before the final zero. -/
namespace LogicUnity.CrossRepo.WideArchiveLastLabel

open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideArchiveTailKind WideArchiveWord

theorem last_two_labels (x : Choices 2) :
    ∃ w,siblingWord 2 x=w++[if x.2.1=0 then 1 else 0,0] := by
  let a := 2^(x.1+1)-1
  let b := 2^(x.2.1+1)-1
  have e : siblingWord 2 x=List.replicate a 1++List.replicate b 0 := by
    simp [siblingWord,a,b]
  have apos : 0<a := by
    dsimp [a]; rw [pow_succ]; have := Nat.two_pow_pos x.1; omega
  by_cases hz : x.2.1=0
  · have b1 : b=1 := by simp [b,hz]
    let q := a-1
    have qa : a=q+1 := by dsimp [q]; omega
    refine ⟨List.replicate q 1,?_⟩
    rw [e,b1,qa,List.replicate_add,hz]
    simp [List.append_assoc]
  · have b2 : 2≤b := by
      cases he : x.2.1 with
      | zero => exact (hz he).elim
      | succ n =>
        dsimp only [b]
        rw [he,show n+1+1=n+2 by omega,pow_add]
        have := Nat.two_pow_pos n
        norm_num
        omega
    let q := b-2
    have qb : b=q+2 := by dsimp [q]; omega
    refine ⟨List.replicate a 1++List.replicate q 0,?_⟩
    rw [e,qb,List.replicate_add]
    simp [hz,List.append_assoc]

theorem siblingWord_last_two :
    ∀ (n : ℕ) (x : Choices (n+2)), ∃ w,
      siblingWord (n+2) x=w++[if lastChoice (n+2) x=0 then 1 else 0,0]
  | 0,x => last_two_labels x
  | n+1,x => by
    obtain ⟨w,eq⟩ := siblingWord_last_two n x.2
    exact ⟨List.replicate (2^(x.1+1)-1) (n+2)++w,by
      rw [siblingWord,lastChoice,eq,List.append_assoc]⟩

end LogicUnity.CrossRepo.WideArchiveLastLabel

#print axioms LogicUnity.CrossRepo.WideArchiveLastLabel.siblingWord_last_two
