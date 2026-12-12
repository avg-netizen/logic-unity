import LogicUnity.CrossRepo.WideArchive

/-! The second M of every long cleanup cycle copies a truncated
even ribbon with a rewritten parent and no new completion. -/

namespace LogicUnity.CrossRepo.WideCleanupMiddle

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionRibbon WideCleanupLocal

def transferRequest (a c i b s : ℕ) : Row × ℕ :=
  ([a,c,c+i,b,s,s+1],3)

def shiftParent (a c b s x : ℕ) : ℕ :=
  if x<a then x else if x=a then b else s+x-c

theorem transfer_entry {a c i b s x : ℕ} (ac : a<c) (ix : x≤c+i)
    (where' : x≤a ∨ c≤x) :
    apEntry (transferRequest a c i b s).1 3 x=some (shiftParent a c b s x) := by
  unfold apEntry shiftParent transferRequest
  change (if c+i<x then none else if x<a then some x else if x<c then
    (if x∈([a,c,c+i,b,s,s+1] : Row) then some
      ([a,c,c+i,b,s,s+1].getD (([a,c,c+i,b,s,s+1] : Row).idxOf x+3) 0)
      else none)
    else some (s+x-c))=_
  rw [if_neg (not_lt.mpr ix)]
  by_cases lo : x<a
  · simp [lo]
  rw [if_neg lo,if_neg lo]
  rcases where' with h|h
  · have eq : x=a := by omega
    subst x
    simp [ac]
  · simp [not_lt.mpr h,show x≠a by omega]

theorem even_entries (w : List ℕ) (a c : ℕ) :
    ∀ r∈evenRows w a c, ∀ x∈r.1,
      x=0 ∨ x=1 ∨ x=2 ∨ x∈w ∨ x=a ∨ (c≤x ∧ x≤c+w.length+1) := by
  intro r hr x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have up := List.mem_range.mp hi
  simp only [evenRow,head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_range',Nat.one_mul] at hx
  rcases hx with (((rfl|rfl|rfl)|h)|rfl)|⟨d,hd,e⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

theorem even_transfer {w : List ℕ} {a c b s : ℕ}
    (alo : 2<a) (ac : a<c) (older : ∀ x∈w,x<a) :
    (evenRows w a c).map (mapRow (shiftParent a c b s))=evenRows w b s := by
  let f := shiftParent a c b s
  have z : f 0=0 := by simp [f,shiftParent,show 0<a by omega]
  have o : f 1=1 := by simp [f,shiftParent,show 1<a by omega]
  have t : f 2=2 := by simp [f,shiftParent,alo]
  have e : f a=b := by simp [f,shiftParent]
  have ef (x : ℕ) : f (c+x)=s+x := by
    simp [f,shiftParent,show ¬c+x<a by omega,show c+x≠a by omega]
    omega
  unfold evenRows
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  change mapRow f (evenRow w a c i)=evenRow w b s i
  have keep := head_map f (w.take i) z o t (fun x hx=>by simp [f,shiftParent,older x (List.mem_of_mem_take hx)])
  simp only [evenRow,mapRow,List.map_append,List.map_cons,List.map_nil,keep,e]
  rw [ranges_map _ _ _ _ (fun x _=>ef x)]

theorem copy_middle (P D : Pat) (w : List ℕ) (a c b s : ℕ)
    (begin : P.length+1=c) (alo : 2<a) (ac : a<c) (older : ∀ x∈w,x<a) :
    let Q := P++evenRows w a c++D
    copied (Q++[transferRequest a c (w.length+1) b s]) =
      some (Q++evenRows w b s) := by
  let Q := P++evenRows w a c++D
  let t := transferRequest a c (w.length+1) b s
  let f := shiftParent a c b s
  have eq : optMap (fun r : Row×ℕ => (ap r.1 t.1 3).map (fun q=>(q,r.2)))
      (evenRows w a c)=some (evenRows w b s) := by
    rw [←even_transfer (w:=w) (a:=a) (c:=c) (b:=b) (s:=s) alo ac older]
    apply optMap_eq_map
    intro r hr
    have rule : ap r.1 t.1 3=some (r.1.map f) := by
      apply ap_of_entries (by simp [t,transferRequest,fromEnd]; omega)
      intro x hx
      have u : x≤c+(w.length+1) ∧ (x≤a ∨ c≤x) := by
        rcases even_entries w a c r hr x hx with rfl|rfl|rfl|hw|rfl|⟨lo,hi⟩
        · omega
        · omega
        · omega
        · have := older _ hw; omega
        · omega
        · omega
      exact transfer_entry ac u.1 u.2
    rw [rule]
    rfl
  have out := copied_block (pre:=P) (blk:=evenRows w a c) (mid:=D)
    (by simp [t,transferRequest] : 3+2≤t.1.length) begin
    (by change (evenRows w a c).length=c+(w.length+1)-c
        rw [evenRows_length]
        omega)
    (by have := evenRows_length w a c; omega) eq
  simpa only [Q,t,transferRequest] using out

theorem cleanup_middle_M (P D : Pat) (w : List ℕ) (a c b s : ℕ)
    (begin : P.length+1=c) (alo : 2<a) (ac : a<c) (older : ∀ x∈w,x<a)
    (stable : Stable (P++evenRows w a c++D)) :
    let Q := P++evenRows w a c++D
    M (Q++[transferRequest a c (w.length+1) b s]) =
      some (Q++evenRows w b s) := by
  exact unchanged_completion stable (evenRows_unsuitable _ _ _)
    (copy_middle P D w a c b s begin alo ac older)

end LogicUnity.CrossRepo.WideCleanupMiddle

#print axioms LogicUnity.CrossRepo.WideCleanupMiddle.cleanup_middle_M
