import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! If two active rows share their head and the earlier roof is
visible to a genuine shift of the later row, the earlier row's
shape must already occur at a strictly smaller head. This tests
noncanonical models that try to hold the head fixed while adding
many variable-roof witnesses. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

variable {Ω : Type*} [LinearOrder Ω]

theorem earlier_same_head_moves_lower (S : Sys Ω)
    {a c d : Ω} {xs ys : List Ω} {m l : ℕ}
    (earlier : S.Act ((a::xs)++[c]) m) (later : S.Act ((a::ys)++[d]) l)
    (earlyOrder : ((a::xs)++[c]).Pairwise (· < ·))
    (lateOrder : ((a::ys)++[d]).Pairwise (· < ·))
    (cd : c < d) (pos : 0<l) (fit : l < (a::ys).length) :
    ∃ b < a, ∃ tail : List Ω,
      tail.length=xs.length+1 ∧ (b::tail).Pairwise (· < ·) ∧ S.Act (b::tail) m := by
  classical
  let p := (a::ys)[l]
  have pIn : p ∈ a::ys := List.getElem_mem fit
  have ap : a < p := by
    apply List.pairwise_iff_getElem.mp (List.pairwise_append.mp lateOrder).1 0 l
      (by simp) fit pos
  have pd : p < d :=
    (List.pairwise_append.mp lateOrder).2.2 _ pIn _ (by simp)
  let row := (a::xs)++[c]
  let F := insert p row.toFinset
  have pF : p ∈ F := by simp [F]
  have inF (x : Ω) (hx : x ∈ row) : x ∈ F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
  have test : ∀ x∈F,x<d := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact pd
    · have inRow := List.mem_toFinset.mp h
      change x ∈ (a::xs)++[c] at inRow
      rcases List.mem_append.mp inRow with left | right
      · exact ((List.pairwise_append.mp earlyOrder).2.2 _ left _ (by simp)).trans cd
      · simpa using (List.mem_singleton.mp right ▸ cd : x<d)
  obtain ⟨h,inc,_,pin,keep⟩ := S.reflect (a::ys) d l later F test
  have aF : a∈F := inF _ (by simp [row])
  have tap : h p=a := pin 0 a p rfl (by simp [p, List.getElem?_eq_getElem fit]) pF
  have lower : h a < a := tap ▸ inc _ aF _ pF ap
  have shape : (row.map h).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun x y xy => inc _ (inF _ x) _ (inF _ y) xy) earlyOrder
  exact ⟨h a,lower,(xs++[c]).map h,by simp,shape,keep row m earlier inF⟩

def HasHeadShape (S : Sys Ω) (n l : ℕ) (a : Ω) : Prop :=
  ∃ xs : List Ω, ∃ c : Ω, xs.length=n ∧ ((a::xs)++[c]).Pairwise (· < ·) ∧
    S.Act ((a::xs)++[c]) l

/-- At the least head of any nonempty inhabited proper shift shape
there is a *unique active roof* of that shape, even if the body pins
vary. In particular one cannot extend it just by adding a higher
roof with the same pins. -/
theorem least_head_roof_unique [WellFoundedLT Ω] (S : Sys Ω) {n l : ℕ}
    (pos : 0<l) (fit : l<n+1) (someShape : ∃ a, HasHeadShape S n l a) :
    ∃ a c, (∃ xs : List Ω, xs.length=n ∧ ((a::xs)++[c]).Pairwise (· < ·) ∧
      S.Act ((a::xs)++[c]) l) ∧
      ∀ ys : List Ω, ∀ d : Ω, ys.length=n → ((a::ys)++[d]).Pairwise (· < ·) →
      S.Act ((a::ys)++[d]) l → d=c := by
  classical
  let A : Set Ω := {a | HasHeadShape S n l a}
  have someA : A.Nonempty := someShape
  let a := wellFounded_lt.min A someA
  have head : HasHeadShape S n l a :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → _ → Prop)).prop_min someA
  obtain ⟨xs,c,hx,xOrder,xFact⟩ := head
  refine ⟨a,c,⟨xs,hx,xOrder,xFact⟩,?_⟩
  intro ys d hy yOrder yFact
  rcases lt_trichotomy d c with dc | equal | cd
  · exfalso
    obtain ⟨b,ba,tail,len,shape,fact⟩ := earlier_same_head_moves_lower S yFact xFact
      yOrder xOrder dc pos (by simpa [hx] using fit)
    obtain ⟨xs',c',e⟩ : ∃ zs t, tail=zs++[t] := by
      rcases List.eq_nil_or_concat tail with none | ⟨zs,t,e⟩
      · rw [none] at len; simp at len
      · exact ⟨zs,t,by simpa only [List.concat_eq_append] using e⟩
    subst tail
    exact (wellFounded_lt : WellFounded ((· < ·) : Ω → _ → Prop)).not_lt_min A
      (show HasHeadShape S n l b from ⟨xs',c',by simpa [hy] using len,shape,fact⟩) ba
  · exact equal
  · exfalso
    obtain ⟨b,ba,tail,len,shape,fact⟩ := earlier_same_head_moves_lower S xFact yFact
      xOrder yOrder cd pos (by simpa [hy] using fit)
    obtain ⟨ys',d',e⟩ : ∃ zs t, tail=zs++[t] := by
      rcases List.eq_nil_or_concat tail with none | ⟨zs,t,e⟩
      · rw [none] at len; simp at len
      · exact ⟨zs,t,by simpa only [List.concat_eq_append] using e⟩
    subst tail
    exact (wellFounded_lt : WellFounded ((· < ·) : Ω → _ → Prop)).not_lt_min A
      (show HasHeadShape S n l b from ⟨ys',d',by simpa [hx] using len,shape,fact⟩) ba

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.earlier_same_head_moves_lower
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.least_head_roof_unique
