import LogicUnity.Lanes.AstraA6.BOMinimalAnchorRolls

/-! The positive reconstruction adds a finite run of anchors. Each
raw roll removes one of these from the remaining active window,
although the archived prefix retains the previous whole window. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

structure WidthAnchorRun (d n : ℕ) where
  site : EscapeSite d n
  tail : Pat
  even : WidthAnchorEven site.h site.v tail
  legal : EscapeAdmissible site.h site.v (site.v+tail.length+3) (site.widthAnchorBody tail)

namespace WidthAnchorRun
variable {d n : ℕ}

def cut (C : WidthAnchorRun d n) : ℕ := C.site.v+C.tail.length+3

def anchors (C : WidthAnchorRun d n) (k : ℕ) : Pat :=
  templateBlocks C.site.h C.site.v C.cut [] k

def body (C : WidthAnchorRun d n) (k : ℕ) : Pat :=
  C.site.widthAnchorBody C.tail++C.anchors k

def input (C : WidthAnchorRun d n) (k : ℕ) : Pat := C.site.pre++C.body k

@[simp] theorem anchors_len (C : WidthAnchorRun d n) (k : ℕ) : (C.anchors k).length=k := by
  simp [anchors]

@[simp] theorem body_len (C : WidthAnchorRun d n) (k : ℕ) :
    (C.body k).length=C.tail.length+3+k := by
  simp [body,C.site.widthAnchorBody_length]

theorem input_length (C : WidthAnchorRun d n) (k : ℕ) : (C.input k).length+1=C.cut+k := by
  have := C.site.size
  simp only [input,List.length_append,body_len,cut]
  omega

theorem input_succ (C : WidthAnchorRun d n) (k : ℕ) :
    C.input (k+1)=C.input k++[escapeAnchor C.site.h C.site.v (C.cut+k)] := by
  simp [input,body,anchors,templateBlocks,templateBlock,templateRows,escapeAnchor,List.append_assoc]

private theorem body_legal (C : WidthAnchorRun d n) (k : ℕ) :
    EscapeAdmissible C.site.h C.site.v (C.cut+k) (C.body k) := by
  intro z hz x hx
  rcases List.mem_append.mp hz with old|anc
  · have p := C.legal z old x hx
    exact p.elim Or.inl (fun H=>Or.inr ⟨H.1,H.2.trans (by simp [cut])⟩)
  · have cv : C.site.v≤C.cut := by dsimp [cut]; omega
    have H := templateBlocks_bound C.site.hv cv (show TemplateFits 1 [] from trivial) k z anc x hx
    simpa only [List.length_nil,zero_add,Nat.one_mul] using H

theorem input_bound (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (k : ℕ) :
    EntriesBounded (C.input k) := by
  intro z hz x hx
  rw [C.input_length]
  have A : C.site.v≤C.cut+k := by dsimp [cut]; omega
  rcases List.mem_append.mp hz with early|late
  · have N := B z early x hx
    rw [C.site.size] at N
    exact N.trans A
  · rcases C.body_legal k z late x hx with old|new
    · exact old.trans (C.site.hv.le.trans A)
    · exact new.2

private theorem input_stable (C : WidthAnchorRun d n) (k : ℕ) : Stable (C.input k) := by
  let s := C.site
  have L : (s.pre++[escapeLink d s.h s.v]).length+1=s.v+1 := by
    have := s.size
    simp
    omega
  have S := templateBlock_stable (h:=s.h) L (by omega : s.v<s.v+1)
    (stable_append_escapeLink s.stable d s.h s.v) [none]
  have tail : Stable ((s.pre++[escapeLink d s.h s.v]++templateBlock s.h s.v (s.v+1) [none])++C.tail) := by
    intro b z zm fit
    rcases List.mem_append.mp zm with old|new
    · simpa only [List.append_assoc] using S (C.tail++b) z old fit
    · exact Bool.noConfusion (fit.symm.trans (C.even z new).1)
  have eq : C.input k=C.input 0++C.anchors k := by
    simp only [input,body,anchors,templateBlocks,List.append_nil,List.append_assoc]
  have root : Stable (C.input 0) := by
    simpa only [input,body,anchors,templateBlocks,List.append_nil,EscapeSite.widthAnchorBody,List.append_assoc]
      using tail
  have cv : s.v<C.cut := by dsimp [cut,s]; omega
  have L' : (C.input 0).length+1=C.cut := C.input_length 0
  rw [eq]
  exact templateBlocks_stable (h:=s.h) (v:=s.v) L' cv root [] k

private theorem carried_chain (C : WidthAnchorRun d n) (k : ℕ) :
    TerminalOwnerChain (C.input k) d n :=
  (C.site.chain.append _)

private theorem carried_start (C : WidthAnchorRun d n) (k : ℕ) :
    ∃ V, C.input k=([0,1,2],1)::V := by
  obtain ⟨R,e⟩ := C.site.starts
  exact ⟨R++C.body k,by simp only [input,e,List.cons_append]⟩

/-- Expose the original width anchor as an actual escape site. -/
def anchorSite (C : WidthAnchorRun d n) : EscapeSite d n where
  pre := C.input 1
  h := C.cut
  v := C.cut+1
  dh := by have H := C.site.dh; have V := C.site.hv; dsimp [cut]; omega
  hv := by omega
  size := C.input_length 1
  stable := C.input_stable 1
  chain := C.carried_chain 1
  starts := C.carried_start 1

theorem anchorSite_finalWidthAnchor (C : WidthAnchorRun d n) : C.anchorSite.FinalWidthAnchor := by
  refine ⟨C.site,C.tail,rfl,?_,C.even,C.legal⟩
  change C.input (0+1)=C.site.pre++(C.site.widthAnchorBody C.tail)++
    [escapeAnchor C.site.h C.site.v C.cut]
  rw [C.input_succ]
  simp only [input,body,anchors,templateBlocks,List.append_nil,Nat.add_zero]

def advancedSite (C : WidthAnchorRun d n) (k : ℕ) : EscapeSite d n where
  pre := C.input k
  h := C.site.v
  v := C.cut+k
  dh := by have := C.site.dh; have := C.site.hv; omega
  hv := by dsimp [cut]; omega
  size := C.input_length k
  stable := C.input_stable k
  chain := C.carried_chain k
  starts := C.carried_start k

theorem advanced_site_bound (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (k : ℕ) :
    EntriesBounded (C.advancedSite k).pre := C.input_bound B k

private def advancedTail (C : WidthAnchorRun d n) (k : ℕ) : Pat :=
  C.tail.map (escapeRollRow C.site.h C.site.v C.site.v (C.cut+k))

private theorem body_map (C : WidthAnchorRun d n) (k : ℕ) :
    (C.site.widthAnchorBody C.tail).map (escapeRollRow C.site.h C.site.v C.site.v (C.cut+k))=
      (C.advancedSite k).widthAnchorBody (C.advancedTail k) := by
  simp only [EscapeSite.widthAnchorBody,advancedSite,advancedTail,List.map_append,List.map_singleton,
    escapeLink_roll C.site.dh C.site.hv,templateBlock_escapeRoll C.site.hv (by omega : C.site.v≤C.site.v+1)]
  rw [show C.cut+k+(C.site.v+1)-C.site.v=C.cut+k+1 by omega]

private theorem advancedTail_even (C : WidthAnchorRun d n) (k : ℕ) :
    WidthAnchorEven (C.advancedSite k).h (C.advancedSite k).v (C.advancedTail k) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨odd,ln⟩ := C.even y hy
  refine ⟨by simpa only [escapeRollRow,suitable,List.length_map] using odd,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hv := C.site.hv
  change escapeRollAddress C.site.h C.site.v C.site.v (C.cut+k) p≤C.site.v ∨
    C.cut+k≤escapeRollAddress C.site.h C.site.v C.site.v (C.cut+k) p
  rcases ln p hp with lo|hi
  · left
    unfold escapeRollAddress
    split
    · omega
    · split <;> omega
  · right
    simp [escapeRollAddress,show ¬p<C.site.h by omega,show p≠C.site.h by omega]
    omega

private theorem advancedTail_legal (C : WidthAnchorRun d n) (k : ℕ) :
    EscapeAdmissible (C.advancedSite k).h (C.advancedSite k).v
      ((C.advancedSite k).v+(C.advancedTail k).length+3)
      ((C.advancedSite k).widthAnchorBody (C.advancedTail k)) := by
  rw [←C.body_map k]
  intro z hz x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hv := C.site.hv
  have len : (C.advancedTail k).length=C.tail.length := by simp [advancedTail]
  change escapeRollAddress C.site.h C.site.v C.site.v (C.cut+k) p≤C.site.v ∨
    (C.cut+k≤escapeRollAddress C.site.h C.site.v C.site.v (C.cut+k) p ∧
      escapeRollAddress C.site.h C.site.v C.site.v (C.cut+k) p≤C.cut+k+(C.advancedTail k).length+3)
  rw [len]
  rcases C.legal y hy p hp with lo|⟨hi,bs⟩
  · left
    unfold escapeRollAddress
    split
    · omega
    · split <;> omega
  · right
    simp only [escapeRollAddress,if_neg (by omega : ¬p<C.site.h),if_neg (by omega : p≠C.site.h)]
    have e : C.cut=C.site.v+C.tail.length+3 := rfl
    omega

def advance (C : WidthAnchorRun d n) (k : ℕ) : WidthAnchorRun d n :=
  ⟨C.advancedSite k,C.advancedTail k,C.advancedTail_even k,C.advancedTail_legal k⟩

theorem step (C : WidthAnchorRun d n) (k : ℕ) :
    Raw.case (C.input (k+1))=.M ∧ M (C.input (k+1))=some ((C.advance k).input k) := by
  let s := C.site
  let W := C.cut+k
  have h := s.hv
  have wv : s.v<W := by dsimp [W,s,cut]; omega
  have sz := s.size
  have L : (C.body k).length=W-s.v := by simp only [body_len,W,cut,s]; omega
  have ne : s.pre.length+(C.body k).length≠1 := by
    have := s.dh
    have := C.body_len k
    omega
  have map : (C.body k).map (escapeRollRow s.h s.v s.v W)=(C.advance k).body k := by
    simp only [body,List.map_append,s,W,C.body_map k,anchors,
      templateBlocks_escapeRoll h (by dsimp [cut,s]; omega : s.v≤C.cut)]
    have e : (C.advance k).cut=W+C.cut-s.v := by
      simp only [advance,cut,advancedSite,advancedTail,List.length_map,W,s]
      omega
    rw [e]
    rfl
  have H := M_escapeAnchor h wv sz L ne (C.body_legal k)
    (by rw [map]; exact (C.advance k).input_stable k)
  dsimp only at H
  rw [map] at H
  rw [C.input_succ k]
  exact H

def after (C : WidthAnchorRun d n) : ℕ→WidthAnchorRun d n
  | 0=>C
  | k+1=>(C.advance k).after k

theorem moves_after (C : WidthAnchorRun d n) (k : ℕ) :
    moves k (C.input k)=some ((C.after k).input 0) := by
  induction k generalizing C with
  | zero=>rfl
  | succ k ih=>
    have X := C.step k
    simp only [moves,X.1,if_true,X.2,Option.bind_some,after,ih]

theorem copy_factor (C : WidthAnchorRun d n) (s : EscapeSite d n)
    (h : s.h=C.cut) (pre : s.pre=C.input 1) (m : ℕ) :
    E (s.olderStemCut 0) m=some (C.input (2^m)) := by
  let A := escapeAnchor C.site.h C.site.v C.cut
  let U := C.input 0
  have len : U.length+1=C.cut := C.input_length 0
  have bh : ∀ z∈([A] : Pat), ∀ x∈z.1,x≤C.cut+([A] : Pat).length := by
    intro z hz x hx
    obtain rfl := List.mem_singleton.mp hz
    have hv := C.site.hv
    simp only [A,escapeAnchor,List.mem_cons,List.not_mem_nil,or_false,List.length_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl|rfl <;> simp [cut] <;> omega
  let L := suffixLayout C.cut [A] (by simp) bh
  have hv' : C.site.v<C.cut := by simp [cut]; omega
  have hh' : C.site.h<C.cut := C.site.hv.trans hv'
  have shifted (k : ℕ) : (mapRow (sh C.cut k) A)=escapeAnchor C.site.h C.site.v (C.cut+k) := by
    simp only [A,escapeAnchor,mapRow,List.map_cons,List.map_nil,sh,
      if_pos hh',if_pos hv',lt_irrefl,if_false,if_neg (by omega : ¬C.cut+1<C.cut),
      show C.cut+1+k=C.cut+k+1 by omega]
  have same (k : ℕ) : L.blocks C.cut k=C.anchors k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Layout.blocks,ih]
      change C.anchors k++[mapRow (sh C.cut (C.cut+1*k-C.cut)) A]=_
      rw [Nat.add_sub_cancel_left,one_mul,shifted]
      simp [anchors,templateBlocks,templateBlock,templateRows,escapeAnchor]
  have eq (k : ℕ) : C.input k=U++C.anchors k := by
    simp only [U,input,body,anchors,templateBlocks,List.append_nil,List.append_assoc]
  have cut : 3≤C.cut := by simp [WidthAnchorRun.cut]
  have E' := E_suffix len cut (by simp : 0<([A] : Pat).length) bh ((C.input 1).length+1) m
  rw [same,←eq]
    at E'
  have pre' : C.input 1=U++[A] := by
    simpa [A,U] using C.input_succ 0
  rw [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,pre,h,pre']
  simpa only [pre'] using E'

end WidthAnchorRun

theorem EscapeSite.finalWidthAnchor_positive_run {d n : ℕ} (s : EscapeSite d n)
    (A : s.FinalWidthAnchor) :
    ∃ C : WidthAnchorRun d n, ∀ m,
      (E (s.olderStemCut 0) (m+1)).bind (moves (2^(m+1)))=
        some ((C.after (2^(m+1))).input 0) := by
  obtain ⟨u,T,h,same,even,legal⟩ := A
  let C : WidthAnchorRun d n := ⟨u,T,even,h ▸ legal⟩
  have pre : s.pre=C.input 1 := by
    change s.pre=C.input (0+1)
    rw [C.input_succ,same,h]
    simp [C,WidthAnchorRun.cut,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks]
  refine ⟨C,fun m=>?_⟩
  rw [C.copy_factor s h pre,Option.bind_some,C.moves_after]

theorem EscapeSite.finalWidthAnchor_rank_iff_after_run {d n : ℕ} (s : EscapeSite d n)
    (A : s.FinalWidthAnchor) :
    ∃ C : WidthAnchorRun d n,
      (∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
        ∀ m, ∃ α, HasRankRaw ((C.after (2^(m+1))).input 0) α := by
  classical
  obtain ⟨C,steps⟩ := s.finalWidthAnchor_positive_run A
  refine ⟨C,?_⟩
  have cut := s.olderStemCut_case 0
  have branch (m : ℕ) : ∃ p, E (s.olderStemCut 0) (m+1)=some p ∧
      moves (2^(m+1)) p=some ((C.after (2^(m+1))).input 0) := by
    have e := steps m
    cases t : E (s.olderStemCut 0) (m+1) with
    | none=>simp [t] at e
    | some p=>exact ⟨p,rfl,by simpa only [t,Option.bind_some] using e⟩
  constructor
  · rintro ⟨a,rank⟩ m
    obtain ⟨p,e,g⟩ := branch m
    obtain ⟨b,_,rb⟩ := below_E m cut e rank
    exact ⟨b,(moves_rank_iff g).mp rb⟩
  · intro all
    have H (m : ℕ) : ∃ p a, E (s.olderStemCut 0) (m+1)=some p ∧ HasRankRaw p a := by
      obtain ⟨p,e,g⟩ := branch m
      obtain ⟨a,r⟩ := all m
      exact ⟨p,a,e,(moves_rank_iff g).mpr r⟩
    choose p a H using H
    exact ⟨_,HasRankRaw.lim a p cut (fun m=>(H m).1) (fun m=>(H m).2)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.moves_after
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchor_positive_run
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchor_rank_iff_after_run
