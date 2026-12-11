import LogicUnity.Lanes.AstraA6.OwnerEscapeWidthReach

/-! Entry ceilings are preserved through the literal retained BO
escape charts, not through an ordinal surrogate. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6

private theorem escape_extended_ceiling {pre : Pat} {d h v : ℕ} (dh : d+2<h) (hv : h<v)
    (t : EscapeTemplate) (k : ℕ) (last : Option ℕ) (fit : TemplateFits 1 (t++[last]))
    (carry : ∀ z∈pre, ∀ x∈z.1, x≤v+(t.length+2)*(k+1)) :
    ∀ z∈pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[last]) k++
        templateBlock h v (v+1+(t.length+2)*k) t,
      ∀ x∈z.1, x≤v+(t.length+2)*(k+1) := by
  intro z hz x hx
  simp only [List.mem_append] at hz
  have pos : v+1≤v+(t.length+2)*(k+1) := by rw [Nat.mul_succ]; omega
  rcases hz with ((pre|link)|blocks)|lastrow
  · exact carry z pre x hx
  · obtain rfl := List.mem_singleton.mp link
    simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · have H := templateBlocks_bound hv (by omega : v≤v+1) fit k z blocks x hx
    simp only [List.length_append,List.length_singleton,Nat.add_assoc,show (1:ℕ)+1=2 from rfl] at H
    rw [Nat.mul_succ]
    omega
  · have fitT := (templateFits_append 1 t [last]).mp fit |>.1
    have H := templateBlock_bound hv (by omega : v≤v+1+(t.length+2)*k) fitT z lastrow x hx
    simp only [templateBlock_length] at H
    rw [Nat.mul_succ]
    omega

theorem EscapeSite.advance_endBound_of_ceiling {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (k : ℕ) (fit : TemplateFits 1 t)
    (carry : ∀ z∈s.pre, ∀ x∈z.1, x≤(s.advance t k).v) : EndBound (s.advance t k).pre := by
  intro z hz x hx
  rw [(s.advance t k).size]
  exact escape_extended_ceiling s.dh s.hv t k none
    ((templateFits_append 1 t [none]).mpr ⟨fit,trivial⟩) carry z hz x hx

theorem EscapeSite.advance_endBound {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (k : ℕ) (fit : TemplateFits 1 t)
    (B : EndBound s.pre) : EndBound (s.advance t k).pre :=
  s.advance_endBound_of_ceiling t k fit (fun z hz x hx=>
    (B z hz x hx).trans (by rw [s.size]; exact Nat.le_add_right ..))

theorem EscapeSite.after_endBound {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (k : ℕ) (fit : TemplateFits 1 t)
    (B : EndBound s.pre) : EndBound (s.after t k).pre := by
  induction k generalizing s with
  | zero=>exact B
  | succ k ih=>exact ih _ ((s.advance_endBound t (k+1) fit B))

theorem EscapeSite.advanceSix_endBound {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (k p : ℕ) (fit : TemplateFits 1 (t++[some p]))
    (B : EndBound s.pre) : EndBound (s.advanceSix t k p (six_fit_p fit).2).pre := by
  intro z hz x hx
  rw [(s.advanceSix t k p (six_fit_p fit).2).size]
  exact escape_extended_ceiling s.dh s.hv t k (some p) fit
    (fun z hz x hx=>(B z hz x hx).trans (by rw [s.size]; exact Nat.le_add_right ..)) z hz x hx

theorem EscapeSite.afterSix_endBound {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (p : ℕ) (fit : TemplateFits 1 (t++[some p])) (k : ℕ)
    (B : EndBound s.pre) : EndBound (s.afterSix t p (six_fit_p fit).2 k).pre := by
  induction k generalizing s with
  | zero=>exact B
  | succ k ih=>exact ih _ (s.advanceSix_endBound t (k+1) p fit B)

theorem EscapeSite.advanceAnchor_endBound {d n : ℕ} (s : EscapeSite d n) (k : ℕ)
    (B : EndBound s.pre) : EndBound (s.advanceAnchor k).pre := by
  intro z hz x hx
  rw [(s.advanceAnchor k).size]
  change z∈s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) [] k at hz
  simp only [List.mem_append] at hz
  have dh := s.dh
  have hv := s.hv
  rcases hz with (pre|link)|blocks
  · exact (B z pre x hx).trans (by rw [s.size]; change s.v≤s.v+k+1; omega)
  · obtain rfl := List.mem_singleton.mp link
    simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    change x≤s.v+k+1
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · have h := templateBlocks_bound s.hv (by omega : s.v≤s.v+1)
      (by trivial : TemplateFits 1 ([] : EscapeTemplate)) k z blocks x hx
    change x≤s.v+k+1
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul] at h
    omega

theorem EscapeSite.afterAnchor_endBound {d n : ℕ} (s : EscapeSite d n) (k : ℕ)
    (B : EndBound s.pre) : EndBound (s.afterAnchor k).pre := by
  induction k generalizing s with
  | zero=>exact B
  | succ k ih=>exact ih _ (s.advanceAnchor_endBound (k+1) B)

theorem WidthStep.endBound {d n : ℕ} {X Y : WidthState d n}
    (s : WidthStep X Y) (B : EndBound X.1.pre) : EndBound Y.1.pre := by
  cases s with
  | zero s u m=>exact s.after_endBound (widthWord 1 u) _ (widthWord_fit (by decide) _) B
  | six s u w m c=>
    unfold EscapeSite.widthSixSite
    apply EscapeSite.afterSix_endBound _ _ _ _ _
    · exact B
    · change TemplateFits 1
        (widthWord 1 u++windowTemplate (1+(widthWord 1 u).length) w++[some (1+(widthWord 1 u).length)])
      have H := widthWord_fit (i:=1) (by decide) (u++[w+1])
      rw [widthWord_append] at H
      simpa only [widthWord,List.append_nil,windowTemplate,List.replicate_succ',←List.cons_append,
        List.append_assoc] using H

theorem WidthPath.endBound {d n : ℕ} {X Y : WidthState d n}
    (s : WidthPath X Y) (B : EndBound X.1.pre) : EndBound Y.1.pre := by
  induction s with
  | refl=>exact B
  | tail prior step ih=>exact WidthStep.endBound step ih

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthPath.endBound
