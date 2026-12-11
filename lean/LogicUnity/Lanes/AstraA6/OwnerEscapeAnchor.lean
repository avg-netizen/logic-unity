import LogicUnity.Lanes.AstraA6.OwnerEscapeIterated

/-! When the retained template is empty, the four-entry anchor
itself rolls. The new limit points back to the carried owner link. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

def escapeAnchor (h v w : ℕ) : Row × ℕ := ([h,v,w,w+1],1)

private theorem escapeAnchorEntry {h v w x : ℕ}
    (hv : h<v) (vw : v<w) (hx : x≤h ∨ (v≤x ∧ x≤w)) :
    apEntry (escapeAnchor h v w).1 1 x=some (escapeRollAddress h v v w x) := by
  have bound : x≤w := hx.elim (fun h=>by omega) And.right
  have h0 := show ¬(w<x) from not_lt.mpr bound
  by_cases xl : x<h
  · simp [escapeAnchor,apEntry,fromEnd,escapeRollAddress,h0,xl]
  · by_cases eq : x=h
    · subst x
      simp [escapeAnchor,apEntry,fromEnd,escapeRollAddress,h0,List.idxOf,
        List.findIdx,List.findIdx.go,hv]
    · have ge : v≤x := hx.elim (fun h=>by omega) And.left
      simp [escapeAnchor,apEntry,fromEnd,escapeRollAddress,h0,xl,eq,not_lt.mpr ge]

theorem copied_escapeAnchor {pre B : Pat} {h v w : ℕ}
    (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length≠1) (adm : EscapeAdmissible h v w B) :
    copied (pre++B++[escapeAnchor h v w])=some (pre++B++B.map (escapeRollRow h v v w)) := by
  have H := @copied_block pre B [] (B.map (escapeRollRow h v v w))
    (escapeAnchor h v w).1 1 (by simp [escapeAnchor]) (by simpa [escapeAnchor,fromEnd] using preLen)
    (by simpa [escapeAnchor,fromEnd] using blockLen) (by simpa using ne)
  have map : optMap (fun r : Row × ℕ =>
      (ap r.1 (escapeAnchor h v w).1 1).map (fun xs=>(xs,r.2))) B =
      some (B.map (escapeRollRow h v v w)) := by
    apply optMap_eq_map
    intro r hr
    have apEq := ap_of_entries (s:=r.1) (t:=(escapeAnchor h v w).1) (l:=1)
      (by simp [escapeAnchor,fromEnd]; omega)
      (fun x hx=>escapeAnchorEntry hv vw (adm r hr x hx))
    rw [apEq]
    rfl
  simpa only [List.append_nil,escapeAnchor] using H map

theorem M_escapeAnchor {pre B : Pat} {h v w : ℕ}
    (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length≠1) (adm : EscapeAdmissible h v w B)
    (st : Stable (pre++B++B.map (escapeRollRow h v v w))) :
    let q := pre++B++[escapeAnchor h v w]
    Raw.case q=.M ∧ M q=some (pre++B++B.map (escapeRollRow h v v w)) := by
  dsimp only
  have C := copied_escapeAnchor hv vw preLen blockLen ne adm
  refine ⟨?_,M_of_triv C (fun r hr hs=>by simpa using st [] r hr hs)⟩
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton]; omega),C,if_neg (by simp)]
  rw [kind_concat (by simpa only [List.length_append] using ne)]
  simp [escapeAnchor]

def EscapeSite.anchorPrefix {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : Pat :=
  s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) [] k

theorem EscapeSite.anchorPrefix_length {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    (s.anchorPrefix k).length+1=s.v+k+1 := by
  have := s.size
  simp [EscapeSite.anchorPrefix]
  omega

theorem EscapeSite.anchorPrefix_stable {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    Stable (s.anchorPrefix k) := by
  have sz := s.size
  have len : (s.pre++[escapeLink d s.h s.v]).length+1=s.v+1 := by simp; omega
  exact templateBlocks_stable (h:=s.h) (v:=s.v) len (by omega)
    (stable_append_escapeLink s.stable d s.h s.v) [] k

def EscapeSite.anchorInput {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : Pat := s.anchorPrefix (k+1)

theorem EscapeSite.anchorInput_split {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    s.anchorInput k=s.anchorPrefix k++[escapeAnchor s.h s.v (s.v+k+1)] := by
  simp [EscapeSite.anchorInput,EscapeSite.anchorPrefix,templateBlocks,templateBlock,templateRows,
    escapeAnchor,List.append_assoc]
  rw [show s.v + 1 + k = s.v + k + 1 by omega]

def EscapeSite.advanceAnchor {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : EscapeSite d n where
  pre := s.anchorPrefix k
  h := s.v
  v := s.v+k+1
  dh := by have := s.dh; have := s.hv; omega
  hv := by omega
  size := s.anchorPrefix_length k
  stable := s.anchorPrefix_stable k
  chain := by unfold EscapeSite.anchorPrefix; exact (s.chain.append _).append _
  starts := by
    obtain ⟨xs,e⟩ := s.starts
    exact ⟨xs++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) [] k,
      by simp [EscapeSite.anchorPrefix,e]⟩

theorem EscapeSite.growAnchor {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    Raw.case (s.anchorInput (k+1))=.M ∧
      M (s.anchorInput (k+1))=some ((s.advanceAnchor (k+1)).anchorInput k) := by
  let K := k+1
  let W := s.v+K+1
  let B := [escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) [] K
  have eq : s.pre++B=s.anchorPrefix K := by simp [B,EscapeSite.anchorPrefix,List.append_assoc]
  have hv := s.hv
  have dh := s.dh
  have len := s.size
  have wv : s.v<W := by dsimp [W]; omega
  have bLen : B.length=W-s.v := by simp [B,W]; omega
  have ne : s.pre.length+B.length≠1 := by simp [B]; omega
  have adm : EscapeAdmissible s.h s.v W B := by
    intro r hr x hx
    rcases List.mem_append.mp hr with link|inside
    · obtain rfl := List.mem_singleton.mp link
      simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · have H := templateBlocks_bound s.hv (show s.v≤s.v+1 by omega)
        (show TemplateFits 1 [] from trivial) K r inside x hx
      dsimp [W] at *
      simp only [List.length_nil,zero_add,Nat.one_mul] at H
      omega
  have map : B.map (escapeRollRow s.h s.v s.v W) =
      [escapeLink d s.v W]++templateBlocks s.v W (W+1) [] K := by
    simp only [B,List.map_append,List.map_singleton,escapeLink_roll s.dh s.hv,
      templateBlocks_escapeRoll s.hv (show s.v≤s.v+1 by omega)]
    rw [show W+(s.v+1)-s.v=W+1 by omega]
  have qLen : (s.anchorPrefix K).length+1=W := s.anchorPrefix_length K
  have qStable := s.anchorPrefix_stable K
  have outStable : Stable (s.anchorPrefix K++[escapeLink d s.v W]++templateBlocks s.v W (W+1) [] K) := by
    have L : (s.anchorPrefix K++[escapeLink d s.v W]).length+1=W+1 := by simp; omega
    exact templateBlocks_stable (h:=s.v) (v:=W) L (by omega)
      (stable_append_escapeLink qStable d s.v W) [] K
  have shifted := M_escapeAnchor s.hv wv s.size bLen ne adm
    (by rw [eq,map,←List.append_assoc]; exact outStable)
  dsimp only at shifted
  rw [eq,map,←List.append_assoc] at shifted
  rw [s.anchorInput_split (k+1)]
  exact shifted

def EscapeSite.anchorTerminal {d n : ℕ} (s : EscapeSite d n) : Pat :=
  s.pre++[escapeLink d s.h s.v]++[nodeRow s.v (s.v+1)]

private theorem EscapeSite.finishAnchor {d n : ℕ} (s : EscapeSite d n) :
    moves (n+1) (s.anchorInput 0)=some s.anchorTerminal := by
  let u := escapeLink d s.h s.v
  let W := s.v+1
  have hv := s.hv
  have dh := s.dh
  have len := s.size
  have adm : EscapeAdmissible s.h s.v W [u] := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [u,escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    dsimp [W]
    omega
  have map : [u].map (escapeRollRow s.h s.v s.v W)=[escapeLink d s.v W] := by
    simp [u,escapeLink_roll s.dh s.hv]
  have stable : Stable (s.pre++[u]++[escapeLink d s.v W]) :=
    stable_append_escapeLink (stable_append_escapeLink s.stable d s.h s.v) d s.v W
  have prePos : 0<s.pre.length := by obtain ⟨xs,e⟩ := s.starts; simp [e]
  have ne : s.pre.length+[u].length≠1 := by
    change s.pre.length+1≠1
    omega
  have grow := M_escapeAnchor s.hv (by omega : s.v<W) s.size
    (by simp [W]) ne adm (by rwa [map])
  dsimp only at grow
  rw [map] at grow
  have finish := (s.chain.append [u]).normalize (a:=s.v) (j:=W)
    (stable_append_escapeLink s.stable d s.h s.v)
  have target : nodeRow s.v (s.v+1)=([0,1,2,s.v,s.v+1,s.v+1+1],3) := by
    rw [nodeRow,if_neg (by omega)]
  rw [s.anchorInput_split 0]
  simp only [EscapeSite.anchorPrefix,templateBlocks,List.append_nil,Nat.add_zero]
  change moves (n+1) (s.pre++[u]++[escapeAnchor s.h s.v W])=some s.anchorTerminal
  rw [moves,grow.1,if_pos rfl,grow.2,Option.bind_some]
  simpa only [u,escapeLink,EscapeSite.anchorTerminal,target,W] using finish

def EscapeSite.afterAnchor {d n : ℕ} (s : EscapeSite d n) : ℕ→EscapeSite d n
  | 0=>s
  | k+1=>(s.advanceAnchor (k+1)).afterAnchor k

theorem EscapeSite.moves_anchor_normalized {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    moves (k+n+1) (s.anchorInput k)=some (s.afterAnchor k).anchorTerminal := by
  induction k generalizing s with
  | zero=>simpa only [Nat.zero_add,EscapeSite.afterAnchor] using s.finishAnchor
  | succ k ih=>
    have step := s.growAnchor k
    rw [show k+1+n+1=(k+n+1)+1 by omega,moves,step.1,if_pos rfl,step.2,Option.bind_some,EscapeSite.afterAnchor]
    exact ih _

theorem EscapeSite.anchorTerminal_case {d n : ℕ} (s : EscapeSite d n) :
    Raw.case s.anchorTerminal=.limit := by
  obtain ⟨xs,e⟩ := s.starts
  let tail := xs++[escapeLink d s.h s.v]
  have pos : 0<tail.length := by simp [tail]
  have H := shifted_successor_output_case (c:=s.v-2) (j:=s.v+1) pos
  change Raw.case (([([0,1,2],1)] : Pat)++tail++
    [([0,1,2,s.v-2+2,s.v+1,s.v+1+1],3)])=.limit at H
  have dh := s.dh
  have hv := s.hv
  have W : s.v-2+2=s.v := by omega
  simpa [EscapeSite.anchorTerminal,nodeRow,W,show s.v≠0 by omega,
    List.singleton_append,List.append_assoc,e,tail] using H

theorem EscapeSite.return_anchor {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    (E (s.pattern []) m).bind (moves (2^m+n))=
      some (s.afterAnchor (2^m-1)).anchorTerminal := by
  let k := 2^m-1
  have pos : 0<2^m := by positivity
  have K : k+1=2^m := by dsimp [k]; omega
  have N : k+n+1=2^m+n := by omega
  rw [s.E_pattern (show TemplateFits 1 [] from trivial),Option.bind_some,←N,←K]
  exact s.moves_anchor_normalized k

theorem EscapeSite.return_anchor_rank {d n : ℕ} (s : EscapeSite d n) {α : Ordinal.{0}} :
    HasRankRaw (s.pattern []) α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m, HasRankRaw (s.afterAnchor (2^(m+1)-1)).anchorTerminal (f m)) ∧ α=⨆ m,f m := by
  have K := s.pattern_case []
  let child (m : ℕ) := s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) [] (2^(m+1))
  have Eeq : ∀ m, E (s.pattern []) (m+1)=some (child m) :=
    fun m=>s.E_pattern (show TemplateFits 1 [] from trivial) (m+1)
  have step (m : ℕ) : moves (2^(m+1)+n) (child m)=some (s.afterAnchor (2^(m+1)-1)).anchorTerminal := by
    simpa only [Eeq,Option.bind_some] using s.return_anchor (m+1)
  constructor
  · intro h
    cases h with
    | zero bad | del bad _ | succ bad _ | trans bad _ _ => rw [K] at bad; cases bad
    | lim f q _ eq ranks =>
      exact ⟨f,fun m=>(moves_rank_iff (step m)).mp
        (Option.some.inj ((eq m).symm.trans (Eeq m)) ▸ ranks m),rfl⟩
  · rintro ⟨f,ranks,rfl⟩
    exact HasRankRaw.lim f child K Eeq (fun m=>(moves_rank_iff (step m)).mpr (ranks m))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.return_anchor

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.return_anchor_rank
