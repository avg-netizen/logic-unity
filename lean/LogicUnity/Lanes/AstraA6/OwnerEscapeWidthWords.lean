import LogicUnity.Lanes.AstraA6.OwnerEscapeActiveDescent

/-! Express the literal relative windows as words of natural
widths. A six-terminal exit activates exactly the final window in
that word, not a new unidentified subpattern. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

def widthWord : ℕ → List ℕ → EscapeTemplate
  | _,[]=>[]
  | i,w::ws=>windowTemplate i w++widthWord (i+w+1) ws

@[simp] theorem windowTemplate_length (i w : ℕ) :
    (windowTemplate i w).length=w+1 := by simp [windowTemplate]

theorem widthWord_append (i : ℕ) (u v : List ℕ) :
    widthWord i (u++v)=widthWord i u++widthWord (i+(widthWord i u).length) v := by
  induction u generalizing i with
  | nil=>simp [widthWord]
  | cons w ws ih=>
    simp only [List.cons_append,widthWord,ih,List.length_append,windowTemplate_length,List.append_assoc]
    rw [show i+w+1+(widthWord (i+w+1) ws).length=i+(w+1+(widthWord (i+w+1) ws).length) by omega]

theorem widthWord_fit {i : ℕ} (ip : 0 < i) (u : List ℕ) :
    TemplateFits i (widthWord i u) := by
  induction u generalizing i with
  | nil=>trivial
  | cons w ws ih=>
    simp only [widthWord,templateFits_append,windowTemplate_length]
    refine ⟨windowTemplate_fits ip w,?_⟩
    simpa only [Nat.add_assoc] using ih (i:=i+w+1) (by omega)

theorem relativeWindow_template (h v g i w : ℕ) :
    templateRows h v g i (windowTemplate i w)=relativeWindow h v g (g+i) w := by
  have P (w : ℕ) :
      templateRows h v g (i+1) (List.replicate w (some i)) =
        (List.range w).map (fun j=>relativeSix h v g (g+i) (g+i+1+j)) := by
    induction w with
    | zero=>rfl
    | succ w ih=>
      rw [List.replicate_succ',templateRows_append,ih,List.range_succ,List.map_append,List.length_replicate]
      simp only [templateRows,templateRow,relativeSix,List.map_cons,List.map_nil]
      rw [show g+(i+1+w)=g+i+1+w by omega]
  simp only [windowTemplate,templateRows,templateRow,relativeWindow,P]

theorem relativeWindows_widthWord (h v g i w k : ℕ) :
    templateRows h v g i (widthWord i (List.replicate k w))=relativeWindows h v g (g+i) w k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.replicate_succ',widthWord_append,templateRows_append,ih,relativeWindows]
    have len := congrArg List.length ih
    simp only [templateRows_length,relativeWindows_length] at len
    rw [len]
    simp only [widthWord,List.append_nil,relativeWindow_template]
    rw [show g+(i+(w+1)*k)=g+i+(w+1)*k by omega]

def RelativeActive.ofSite {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) : RelativeActive s where
  P := s.pre++[escapeLink d s.h s.v]++templateBlock s.h s.v (s.v+1) t
  p := s.v+t.length+2
  len := by have := s.size; simp; omega
  older := by omega
  stable := by
    have sz := s.size
    have len : (s.pre++[escapeLink d s.h s.v]).length+1=s.v+1 := by simp; omega
    exact templateBlock_stable len (by omega) (stable_append_escapeLink s.stable d s.h s.v) t
  carried := ⟨_,rfl⟩
  anchor := by
    have sz := s.size
    have len : (s.pre++[escapeLink d s.h s.v]).length=s.v := by simp; omega
    rw [List.getD_append_right _ _ _ _ len.le,len,Nat.sub_self]
    rfl

theorem RelativeActive.ext_prefix {d n : ℕ} {s : EscapeSite d n} {A B : RelativeActive s}
    (H : A.P=B.P) : A=B := by
  cases A with
  | mk AP ap lenA oldA stA pastA anchorA=>
    cases B with
    | mk BP bp lenB oldB stB pastB anchorB=>
      dsimp only at H
      subst BP
      cases lenA
      cases lenB
      rfl

theorem RelativeActive.advance_ofSite {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate)
    (w m : ℕ) :
    (RelativeActive.ofSite s t).advance w m =
      RelativeActive.ofSite s (t++widthWord (1+t.length) (List.replicate (2^(m+1)-1) w)) := by
  apply RelativeActive.ext_prefix
  simp only [RelativeActive.advance,RelativeActive.ofSite,templateBlock,templateRows_append,List.cons_append,
    relativeWindows_widthWord,←List.append_assoc]
  rw [show s.v+1+(1+t.length)=s.v+t.length+2 by omega]
  simp only [List.cons_append,List.append_assoc]

theorem RelativeActive.exitPattern_ofSite {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) :
    (RelativeActive.ofSite s t).exitPattern=s.pattern t := rfl

theorem EscapeSite.sixTerminal_is_active {d n : ℕ} (s : EscapeSite d n) (u : EscapeTemplate) (w : ℕ) :
    s.sixTerminal (u++windowTemplate (1+u.length) w) (1+u.length)=
      (RelativeActive.ofSite s u).limitState w := by
  simp only [EscapeSite.sixTerminal,sixPrefix,templateBlocks,List.append_nil,Nat.mul_zero,Nat.add_zero,
    templateBlock,templateRows_append,List.cons_append,relativeWindow_template,RelativeActive.limitState,
    RelativeActive.ofSite,List.length_append,windowTemplate_length,List.append_assoc]
  rw [show s.v+1+(1+u.length)=s.v+u.length+2 by omega,
    show s.v+(u.length+(w+1))+2=s.v+u.length+2+w+1 by omega]

/-- All newly copied widths are lower than the original width
which triggered the six-row phase. -/
def activeExitWidths : (w : ℕ) → WindowChoices w → List ℕ
  | 0,m=>List.replicate (2^(m+1)-1) 0
  | w+1,c=>List.replicate (2^(c.1+1)-1) (w+1)++activeExitWidths w c.2

theorem activeExitWidths_le (w : ℕ) (c : WindowChoices w) :
    ∀ k∈activeExitWidths w c, k≤w := by
  induction w with
  | zero=>
    intro k h
    exact (List.eq_of_mem_replicate h).le
  | succ w ih=>
    intro k h
    rcases List.mem_append.mp h with h|h
    · exact (List.eq_of_mem_replicate h).le
    · exact (ih c.2 k h).trans (Nat.le_succ w)

theorem RelativeActive.boundary_ofSite {d n : ℕ} (s : EscapeSite d n) (w : ℕ) :
    ∀ (t : EscapeTemplate) (c : WindowChoices w),
      (RelativeActive.ofSite s t).boundary w c=s.pattern (t++widthWord (1+t.length) (activeExitWidths w c)) := by
  induction w with
  | zero=>
    intro t c
    rw [RelativeActive.boundary,RelativeActive.advance_ofSite,RelativeActive.exitPattern_ofSite]
    rfl
  | succ w ih=>
    intro t c
    rw [RelativeActive.boundary,RelativeActive.advance_ofSite,ih,activeExitWidths,widthWord_append]
    simp only [List.length_append,List.append_assoc]
    rw [show 1+(t.length+(widthWord (1+t.length) (List.replicate (2^(c.1+1)-1) (w+1))).length) =
      1+t.length+(widthWord (1+t.length) (List.replicate (2^(c.1+1)-1) (w+1))).length by omega]

/-- The actual owner suffix is a width word, not merely an
arbitrary list satisfying the row-reference bound. -/
theorem OwnerSuffix.width_word {a : ℕ} {P : Pat} (S : OwnerSuffix a P) :
    ∃ (pre : Pat) (widths : List ℕ), pre.length=a+1 ∧
      P=pre++templateBlock a (a+1) (a+2) (widthWord 1 widths) := by
  induction S with
  | @anchor pre len=>exact ⟨pre,[],len,rfl⟩
  | @window P _ w ih=>
    obtain ⟨pre,ws,len,eq⟩ := ih
    let t := widthWord 1 ws
    let i := 1+t.length
    have pos : P.length+1=a+2+i := by rw [eq]; simp only [List.length_append,templateBlock_length,len,i,t]; omega
    refine ⟨pre,ws++[w],len,?_⟩
    rw [pos,eq]
    change pre++templateBlock a (a+1) (a+2) t++relativeWindow a (a+1) (a+2) (a+2+i) w = _
    rw [←relativeWindow_template]
    change pre++templateBlock a (a+1) (a+2) t++templateRows a (a+1) (a+2) i (windowTemplate i w) = _
    rw [widthWord_append]
    have word : widthWord (1+t.length) [w]=windowTemplate i w:=by simp [widthWord,i,t]
    rw [word]
    simp only [templateBlock,templateRows_append,List.cons_append,List.append_assoc,i,t]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.RelativeActive.boundary_ofSite

#print axioms LogicUnity.Lanes.AstraA6.OwnerSuffix.width_word
