import LogicUnity.CrossRepo.WideWarmTall

/-! Rightward transfer through the even part of any fixed
head. This M keeps the old head and older spine fixed. -/
namespace LogicUnity.CrossRepo.WideWarmTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionRibbon WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideCleanupMiddle WideCleanupLocal

theorem even_entries (H w : List ℕ) (a c : ℕ) :
    ∀ r∈evens H w a c, ∀ x∈r.1,
      x∈H ∨ x∈w ∨ x=a ∨ (c≤x ∧ x≤c+w.length+1) := by
  intro r hr x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have up := List.mem_range.mp hi
  simp only [evenHead,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_range',Nat.one_mul] at hx
  rcases hx with (((h|h')|rfl))|⟨d,hd,e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_of_mem_take h'))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem even_transfer {H w : List ℕ} {a c b s : ℕ}
    (headOld : ∀ x∈H,x<a) (ac : a<c) (older : ∀ x∈w,x<a) :
    (evens H w a c).map (mapRow (shiftParent a c b s))=evens H w b s := by
  let f := shiftParent a c b s
  have keepH : H.map f=H :=
    (List.map_congr_left (fun x hx=>by simp [f,shiftParent,headOld x hx])).trans (List.map_id _)
  have keepW (i : ℕ) : (w.take i).map f=w.take i :=
    (List.map_congr_left (fun x hx=>by simp [f,shiftParent,older x (List.mem_of_mem_take hx)])).trans (List.map_id _)
  have e : f a=b := by simp [f,shiftParent]
  have ef (x : ℕ) : f (c+x)=s+x := by
    simp [f,shiftParent,show ¬c+x<a by omega,show c+x≠a by omega]
    omega
  unfold evens
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  change mapRow f (evenHead H w a c i)=evenHead H w b s i
  simp only [evenHead,mapRow,List.map_append,List.map_cons,List.map_nil,keepH,keepW,e]
  rw [ranges_map _ _ _ _ (fun x _=>ef x)]

theorem copy_middle (P D : Pat) (H w : List ℕ) (a c b s : ℕ)
    (begin : P.length+1=c) (pa : 0<a) (headOld : ∀ x∈H,x<a) (ac : a<c) (older : ∀ x∈w,x<a) :
    let Q := P++evens H w a c++D
    copied (Q++[transferRequest a c (w.length+1) b s]) =
      some (Q++evens H w b s) := by
  let Q := P++evens H w a c++D
  let t := transferRequest a c (w.length+1) b s
  let f := shiftParent a c b s
  have eq : optMap (fun r : Row×ℕ => (ap r.1 t.1 3).map (fun q=>(q,r.2)))
      (evens H w a c)=some (evens H w b s) := by
    rw [←even_transfer (w:=w) (a:=a) (c:=c) (b:=b) (s:=s) headOld ac older]
    apply optMap_eq_map
    intro r hr
    have rule : ap r.1 t.1 3=some (r.1.map f) := by
      apply ap_of_entries (by simp [t,transferRequest,fromEnd]; omega)
      intro x hx
      have u : x≤c+(w.length+1) ∧ (x≤a ∨ c≤x) := by
        rcases even_entries H w a c r hr x hx with hH|hw|rfl|⟨lo,hi⟩
        · have := headOld _ hH; omega
        · have := older _ hw; omega
        · omega
        · omega
      exact transfer_entry ac u.1 u.2
    rw [rule]
    rfl
  have out := copied_block (pre:=P) (blk:=evens H w a c) (mid:=D)
    (by simp [t,transferRequest] : 3+2≤t.1.length) begin
    (by change (evens H w a c).length=c+(w.length+1)-c
        rw [evens_length]
        omega)
    (by have := evens_length H w a c; omega) eq
  simpa only [Q,t,transferRequest] using out

theorem cleanup_middle_M (P D : Pat) (H w : List ℕ) (a c b s : ℕ)
    (begin : P.length+1=c) (pa : 0<a) (headOld : ∀ x∈H,x<a) (ac : a<c) (older : ∀ x∈w,x<a)
    (hlen : H.length=3) (stable : Stable (P++evens H w a c++D)) :
    let Q := P++evens H w a c++D
    M (Q++[transferRequest a c (w.length+1) b s]) =
      some (Q++evens H w b s) := by
  exact unchanged_completion stable (evens_unsuitable _ _ _ _ hlen)
    (copy_middle P D H w a c b s begin pa headOld ac older)

end LogicUnity.CrossRepo.WideWarmTransfer

#print axioms LogicUnity.CrossRepo.WideWarmTransfer.cleanup_middle_M
