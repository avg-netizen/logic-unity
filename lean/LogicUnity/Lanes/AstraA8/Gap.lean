import LogicUnity.Lanes.AstraA8.Frontier

/-! The two six-entry cases have just one possible image above the cut.
A limit failure there must return through the intervening old context. -/
namespace LogicUnity.Lanes.AstraA8
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed

variable {a b c d e n x : ℕ} {r : R} {D : Pat→Prop} {Z : Pat}

def OnlyLate (r : R) (p : ℕ) :=
  ∀ x, Dom r x → x<cutLo r → cutLo r<act r x → act r x=p

theorem only_two (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n) :
    OnlyLate ([a,b,c,d,n,n+1],2) d := by
  intro x h low high
  change x<c at low
  change c<act _ x at high
  obtain ⟨y,hy⟩ := h low
  simp only [act,cutLo,apEntry,fromEnd] at high hy ⊢
  change (if d<x then none else if x<a then some x else if x<c then
      (if x∈([a,b,c,d,n,n+1] : Row) then
       some (([a,b,c,d,n,n+1] : Row).getD (([a,b,c,d,n,n+1] : Row).idxOf x+2) 0) else none)
      else some (n+x-c))=some y at hy
  have alt : x<a ∨ x=a ∨ x=b := by
    by_cases z : x<a
    · exact .inl z
    rw [if_neg (by omega),if_neg z,if_pos low] at hy
    split at hy
    · rename_i mem
      simp at mem; omega
    · contradiction
  rcases alt with l|rfl|rfl
  · simp [List.getD,show ¬d<x by omega,l,low] at high; omega
  · simp [List.getD,show ¬d<x by omega,low] at high
  · simp [List.getD,show ¬d<x by omega,show ¬x<a by omega,low,List.idxOf_cons_ne _ ab.ne]

theorem only_three (ac : a<c) (cd : c<d) (de : d<e) (en : e<n) :
    OnlyLate ([a,c,d,e,n,n+1],3) e := by
  intro x h low high
  change x<c at low
  change c<act _ x at high
  obtain ⟨y,hy⟩ := h low
  simp only [act,cutLo,apEntry,fromEnd] at high hy ⊢
  change (if d<x then none else if x<a then some x else if x<c then
      (if x∈([a,c,d,e,n,n+1] : Row) then
       some (([a,c,d,e,n,n+1] : Row).getD (([a,c,d,e,n,n+1] : Row).idxOf x+3) 0) else none)
      else some (n+x-c))=some y at hy
  have alt : x<a ∨ x=a := by
    by_cases z : x<a
    · exact .inl z
    rw [if_neg (by omega),if_neg z,if_pos low] at hy
    split at hy
    · rename_i mem
      simp at mem; omega
    · contradiction
  rcases alt with l|rfl
  · simp [List.getD,show ¬d<x by omega,l,low] at high; omega
  · simp [List.getD,show ¬d<x by omega,low]

theorem old_gap {p : ℕ} (one : OnlyLate r p) (back : Return D Z r p) :
    ∃ u∈Z.drop (p-1), cutLo r≤src u ∧ src u<p ∧ Bad D (src u) (hd u) := by
  rcases back with old|⟨x,dx,l,b,h⟩
  · exact old
  · exact (h.ne (one _ dx l b)).elim

#print axioms only_two
#print axioms only_three
#print axioms old_gap
end LogicUnity.Lanes.AstraA8
