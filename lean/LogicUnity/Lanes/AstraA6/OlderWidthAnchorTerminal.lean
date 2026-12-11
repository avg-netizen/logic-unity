import LogicUnity.Lanes.AstraA6.OlderWidthAnchorRun

/-! After the finite rolling phase, a last older link (if present)
is normalized by the original owner chain. The link's original
boundary follows the same affine relocation as the rest of the tail. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace WidthAnchorRun
variable {d n : ℕ}

def TailEndsLink (C : WidthAnchorRun d n) : Prop :=
  ∃ T a, C.tail=T++[escapeLink d a (C.cut-1)] ∧ C.site.v≤a ∧ a<C.cut-1

theorem advance_tail_endsLink (C : WidthAnchorRun d n) (k : ℕ) (L : C.TailEndsLink) :
    (C.advance k).TailEndsLink := by
  obtain ⟨T,a,e,low,high⟩ := L
  let W := C.cut+k
  let f := escapeRollRow C.site.h C.site.v C.site.v W
  let b := W+a-C.site.v
  have v : (C.advance k).site.v=W := rfl
  have d0 := C.site.dh
  have hv := C.site.hv
  have U : (C.advance k).cut-1=W+(C.cut-1)-C.site.v := by
    have sz : (C.advance k).tail.length=C.tail.length := by
      change (C.tail.map f).length=_
      simp
    have S : (C.advance k).cut=(C.advance k).site.v+(C.advance k).tail.length+3 := rfl
    rw [S,v,sz]
    have X : C.cut=C.site.v+C.tail.length+3 := rfl
    omega
  have mapped : f (escapeLink d a (C.cut-1))=
      escapeLink d b ((C.advance k).cut-1) := by
    have E (x : ℕ) (hx : C.site.v≤x) :
        escapeRollAddress C.site.h C.site.v C.site.v W x=W+x-C.site.v := by
      simp [escapeRollAddress,show ¬x<C.site.h by omega,show x≠C.site.h by omega]
    rw [U]
    simp only [f,b,escapeRollRow,escapeLink,List.map_cons,List.map_nil,
      E a low,E (C.cut-1) (by omega),E (C.cut-1+1) (by omega)]
    rw [show W+(C.cut-1+1)-C.site.v=W+(C.cut-1)-C.site.v+1 by omega]
    simp [escapeRollAddress,show d<C.site.h by omega,show d+1<C.site.h by omega,
      show d+2<C.site.h by omega]
  refine ⟨T.map f,b,?_,by dsimp [b]; omega,by rw [U]; dsimp [b]; omega⟩
  change C.tail.map f=T.map f++[escapeLink d b ((C.advance k).cut-1)]
  rw [e,List.map_append,List.map_singleton,mapped]

theorem after_tail_endsLink (C : WidthAnchorRun d n) (k : ℕ) (L : C.TailEndsLink) :
    (C.after k).TailEndsLink := by
  induction k generalizing C with
  | zero=>exact L
  | succ k ih=>exact ih (C.advance k) (C.advance_tail_endsLink k L)

theorem terminal_link_normalizes (C : WidthAnchorRun d n) (L : C.TailEndsLink) :
    ∃ Q a, C.input 0=Q++[escapeLink d a (C.cut-1)] ∧
      moves n (C.input 0)=some (Q++[nodeRow a (C.cut-1)]) ∧
      Raw.case (Q++[nodeRow a (C.cut-1)])=.limit := by
  obtain ⟨T,a,e,lo,hi⟩ := L
  let Q := C.site.pre++C.site.widthAnchorBody T
  have eq : C.input 0=Q++[escapeLink d a (C.cut-1)] := by
    simp only [input,body,anchors,templateBlocks,List.append_nil,EscapeSite.widthAnchorBody,e,
      Q,List.append_assoc]
  have Qs : Stable Q := by
    let u := C.site
    have len : (u.pre++[escapeLink d u.h u.v]).length+1=u.v+1 := by
      have := u.size
      simp
      omega
    have S := templateBlock_stable (h:=u.h) len (by omega : u.v<u.v+1)
      (stable_append_escapeLink u.stable d u.h u.v) [none]
    intro tail z hz safe
    change z∈u.pre++u.widthAnchorBody T at hz
    rw [EscapeSite.widthAnchorBody,←List.append_assoc,←List.append_assoc] at hz
    rcases List.mem_append.mp hz with early|late
    · simpa only [Q,EscapeSite.widthAnchorBody,u,List.append_assoc] using S (T++tail) z early safe
    · exact Bool.noConfusion (safe.symm.trans (C.even z (e.symm ▸ List.mem_append_left _ late)).1)
  have Qc : TerminalOwnerChain Q d n := C.site.chain.append _
  have ha : a≠0 := by have := C.site.hv; have := C.site.dh; omega
  have N := Qc.normalize (a:=a) (j:=C.cut-1) Qs
  have C0 : ∃ rest,Q=([0,1,2],1)::rest := by
    obtain ⟨R,E⟩ := C.site.starts
    exact ⟨R++C.site.widthAnchorBody T,by simp only [Q,E,List.cons_append]⟩
  obtain ⟨rest,re⟩ := C0
  have pos : 0<rest.length := by
    have Len := congrArg List.length re
    have B := C.site.widthAnchorBody_length T
    simp only [Q,List.length_append,List.length_cons] at Len
    omega
  have H := shifted_successor_output_case (c:=a-2) (j:=C.cut-1) pos
  change Raw.case (([([0,1,2],1)] : Pat)++rest++
    [([0,1,2,a-2+2,C.cut-1,C.cut-1+1],3)])=.limit at H
  refine ⟨Q,a,eq,?_,?_⟩
  · simpa only [eq,escapeLink,nodeRow,if_neg ha] using N
  · simpa only [re,nodeRow,if_neg ha,show a-2+2=a by have := C.site.dh; have := C.site.hv; omega,
      List.singleton_append] using H

end WidthAnchorRun
theorem EscapeSite.finalWidthAnchor_linked_positive_limit {d n : ℕ}
    (s : EscapeSite d n) (A : s.FinalWidthAnchorLinked) :
    ∃ C : WidthAnchorRun d n, C.TailEndsLink ∧
      ∀ m, ∃ p Q a, E (s.olderStemCut 0) (m+1)=some p ∧
        (C.after (2^(m+1))).input 0=Q++[escapeLink d a ((C.after (2^(m+1))).cut-1)] ∧
        moves (2^(m+1)+n) p=some (Q++[nodeRow a ((C.after (2^(m+1))).cut-1)]) ∧
        Raw.case (Q++[nodeRow a ((C.after (2^(m+1))).cut-1)])=.limit := by
  obtain ⟨u,T,h,same,even,legal,V,a,link,low,high⟩ := A
  let C : WidthAnchorRun d n := ⟨u,T,even,h ▸ legal⟩
  have pre : s.pre=C.input 1 := by
    change s.pre=C.input (0+1)
    rw [C.input_succ,same,h]
    simp [C,WidthAnchorRun.cut,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks]
  have hc : s.h=C.cut := h
  have linked : C.TailEndsLink := by
    refine ⟨V,a,?_,low,?_⟩
    · change T=V++[escapeLink d a (C.cut-1)]
      rw [←hc]
      exact link
    · rw [←hc]
      exact high
  refine ⟨C,linked,fun m=>?_⟩
  obtain ⟨Q,b,eq,mv,lim⟩ := (C.after (2^(m+1))).terminal_link_normalizes
    (C.after_tail_endsLink (2^(m+1)) linked)
  exact ⟨C.input (2^(m+1)),Q,b,C.copy_factor s h pre (m+1),eq,
    moves_append_checked (C.moves_after (2^(m+1))) mv,lim⟩

theorem EscapeSite.finalWidthAnchor_linked_rank_iff_reached_limits {d n : ℕ}
    (s : EscapeSite d n) (A : s.FinalWidthAnchorLinked) :
    ∃ q : ℕ→Pat,
      (∀ m, Raw.case (q m)=.limit ∧
        (E (s.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some (q m)) ∧
      ((∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
        ∀ m, ∃ α, HasRankRaw (q m) α) := by
  classical
  obtain ⟨C,_,H⟩ := s.finalWidthAnchor_linked_positive_limit A
  have J (m : ℕ) : ∃ p q, E (s.olderStemCut 0) (m+1)=some p ∧
      moves (2^(m+1)+n) p=some q ∧ Raw.case q=.limit := by
    obtain ⟨p,Q,a,e,_,mv,lim⟩ := H m
    exact ⟨p,_,e,mv,lim⟩
  choose p q H using J
  refine ⟨q,fun m=>⟨(H m).2.2,by rw [(H m).1,Option.bind_some,(H m).2.1]⟩,?_⟩
  have L := s.olderStemCut_case 0
  constructor
  · rintro ⟨a,rank⟩ m
    obtain ⟨b,_,r⟩ := below_E m L (H m).1 rank
    exact ⟨b,(moves_rank_iff (H m).2.1).mp r⟩
  · intro all
    choose a ranks using all
    exact ⟨_,HasRankRaw.lim a p L (fun m=>(H m).1)
      (fun m=>(moves_rank_iff (H m).2.1).mpr (ranks m))⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.terminal_link_normalizes

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchor_linked_rank_iff_reached_limits
