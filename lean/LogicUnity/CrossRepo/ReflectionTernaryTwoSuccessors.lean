import LogicUnity.CrossRepo.ReflectionTernaryProfileCuts

/-! A two-point genuine tail at the target. When the last tail point
is the roof of an old triple with the first tail point as middle, it
needs the target-independent MarkProfile, not just a ternary atom. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem two_successor_mark {a a' b b' c : Ω}
    (a0 : ProfileInitial (MarkProfile (Ω := Ω)) a)
    (b0 : ProfileInitial (MarkProfile (Ω := Ω)) b)
    (aa : a<a') (a'b : a'<b) (bb : b<b') (bc : b'<c)
    (aNext : ∀ x<a',x≤a) (bNext : ∀ x<b',x≤b)
    (bNext' : ∀ x<c,x≤b') : T a b c := by
  classical
  have ab := aa.trans a'b
  have ac := ab.trans (bb.trans bc)
  apply (unfold_T _ _ _).2
  refine ⟨ab,bb.trans bc,?_⟩
  intro F cut
  let G := F.filter (· < b)
  let K := G.filter (· < a)
  obtain ⟨f,low,fixed,ord,keep,ports,marks⟩ := a0 G K (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  let h (x : Ω) : Ω := if x<b then f x else if x=b then a else a'
  have hf (x : Ω) (xb : x<b) : h x=f x := if_pos xb
  have hb : h b=a := by simp [h]
  have hb' : h b'=a' := by simp [h,not_lt_of_ge bb.le,bb.ne']
  have gi (x : Ω) (hx : x∈F) (xb : x<b) : x∈G := Finset.mem_filter.mpr ⟨hx,xb⟩
  have cls (x : Ω) (hx : x∈F) : x<b ∨ x=b ∨ x=b' := by
    rcases (bNext' _ (cut _ hx)).lt_or_eq with early | same
    · rcases (bNext _ early).lt_or_eq with earlier | hit
      · exact Or.inl earlier
      · exact Or.inr (Or.inl hit)
    · exact Or.inr (Or.inr same)
  refine ⟨h,?_,?_,fun _ => hb,?_,?_⟩
  · intro x hx y hy xy
    rcases cls _ hy with yb | rfl | rfl
    · have xb := xy.trans yb
      rw [hf _ xb,hf _ yb]
      exact ord _ (gi _ hx xb) _ (gi _ hy yb) xy
    · rw [hf _ xy,hb]
      exact low _ (gi _ hx xy)
    · rw [hb']
      rcases (bNext _ xy).lt_or_eq with xb | rfl
      · rw [hf _ xb]
        exact (low _ (gi _ hx xb)).trans aa
      · simpa only [hb] using aa
  · intro x hx xa
    have xb := xa.trans ab
    rw [hf _ xb]
    exact fixed _ (Finset.mem_filter.mpr ⟨gi _ hx xb,xa⟩)
  · intro x hx
    rcases cls _ hx with xb | rfl | rfl
    · rw [hf _ xb]
      exact (low _ (gi _ hx xb)).trans ab
    · simpa only [hb] using ab
    · simpa only [hb'] using a'b
  · intro x hx y hy z hz edge
    obtain ⟨xy,yz,_⟩ := (unfold_T ..).1 edge.2
    rcases cls _ hz with zb | rfl | rfl
    · have yb := yz.trans zb
      have xb := xy.trans yb
      rw [hf _ xb,hf _ yb,hf _ zb]
      have zG := gi _ hz zb
      exact ⟨(low _ zG).trans ac,(keep _ (gi _ hx xb) _ (gi _ hy yb) _ zG).1 edge.2⟩
    · have xb := xy.trans yz
      have xG := gi _ hx xb
      have yG := gi _ hy yz
      have lp := ports _ xG _ yG ⟨xy,b0.stable xy yz edge.2⟩
      rw [hf _ xb,hf _ yz,hb]
      exact ⟨ac,lp.2 _ (low _ yG)⟩
    · rw [hb']
      rcases (bNext _ yz).lt_or_eq with yb | rfl
      · have xb := xy.trans yb
        have xG := gi _ hx xb
        have yG := gi _ hy yb
        have lp := ports _ xG _ yG ⟨xy,b0.stable xy yb (top_down edge.2 yb bb)⟩
        rw [hf _ xb,hf _ yb]
        exact ⟨a'b.trans (bb.trans bc),lp.2 _ ((low _ yG).trans aa)⟩
      · have xG := gi _ hx xy
        have marked := marks _ xG (markProfile_of_boundary b0.port edge.2)
        rw [hf _ xy,hb]
        exact ⟨a'b.trans (bb.trans bc),
          boundary_mark_of_profile marked a0.stable (low _ xG) aa aNext⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.two_successor_mark
