import LogicUnity.Lanes.AstraA6.OwnerEscapeIterated

/-! Rolling a template ending in a six-row uses its internal pivot
for the copied owner. The final limit points to that interior pivot
rather than to the start of the retained short block. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

def escapeRollSix (h v w p j : ℕ) : Row × ℕ := ([h,v,w,w+p,j,j+1],3)

private theorem escapeRollSixEntry {h v w p j x : ℕ}
    (hv : h<v) (vw : v<w) (hx : x≤h ∨ (v≤x ∧ x≤w)) :
    apEntry (escapeRollSix h v w p j).1 3 x=some (escapeRollAddress h v (w+p) j x) := by
  have bound : x≤w := hx.elim (fun h=>by omega) And.right
  have h0 := show ¬(w<x) from not_lt.mpr bound
  by_cases xl : x<h
  · simp [escapeRollSix,apEntry,fromEnd,escapeRollAddress,h0,xl]
  · by_cases eq : x=h
    · subst x
      simp [escapeRollSix,apEntry,fromEnd,escapeRollAddress,h0,List.idxOf,
        List.findIdx,List.findIdx.go,hv]
    · have ge : v≤x := hx.elim (fun h=>by omega) And.left
      simp [escapeRollSix,apEntry,fromEnd,escapeRollAddress,h0,xl,eq,not_lt.mpr ge]

theorem copied_escapeRollSix {pre B mid : Pat} {h v w p j : ℕ}
    (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length+mid.length≠1) (adm : EscapeAdmissible h v w B) :
    copied (pre++B++mid++[escapeRollSix h v w p j])=
      some (pre++B++mid++B.map (escapeRollRow h v (w+p) j)) := by
  apply copied_block (by simp) (by simpa [fromEnd] using preLen)
    (by simpa [fromEnd] using blockLen) ne
  apply optMap_eq_map
  intro r hr
  have apEq := ap_of_entries (s:=r.1) (t:=(escapeRollSix h v w p j).1) (l:=3)
    (by simp [escapeRollSix,fromEnd]; omega)
    (fun x hx=>escapeRollSixEntry (p:=p) (j:=j) hv vw (adm r hr x hx))
  change (ap r.1 (escapeRollSix h v w p j).1 3).map _=_
  rw [apEq]
  rfl

theorem M_escapeRollSix {pre B mid : Pat} {h v w p j : ℕ}
    (h0 : 0<h) (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length+mid.length≠1) (adm : EscapeAdmissible h v w B)
    (st : Stable (pre++B++mid++B.map (escapeRollRow h v (w+p) j))) :
    let q := pre++B++mid++[escapeRollSix h v w p j]
    Raw.case q=.M ∧ M q=some (pre++B++mid++B.map (escapeRollRow h v (w+p) j)) := by
  dsimp only
  have C := copied_escapeRollSix hv vw preLen blockLen ne adm (j:=j) (p:=p)
  refine ⟨?_,M_of_triv C (fun r hr hs=>by simpa using st [] r hr hs)⟩
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton]; omega),C,if_neg (by simp)]
  rw [kind_concat (by simpa only [List.length_append] using ne)]
  simp [escapeRollSix,show h≠0 by omega]

/-- Prefix before the current six-row; previous copies keep the whole
template, including the final pivot code. -/
def sixPrefix (pre : Pat) (d h v p : ℕ) (t : EscapeTemplate) (k : ℕ) : Pat :=
  pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[some p]) k++
    templateBlock h v (v+1+(t.length+2)*k) t

theorem sixPrefix_length {pre : Pat} {d h v p : ℕ} (hu : pre.length+1=v)
    (t : EscapeTemplate) (k : ℕ) :
    (sixPrefix pre d h v p t k).length+1=v+(t.length+2)*(k+1) := by
  simp [sixPrefix,Nat.mul_succ,Nat.add_assoc]
  omega

theorem sixPrefix_stable {pre : Pat} {d h v p : ℕ} (hu : pre.length+1=v)
    (st : Stable pre) (t : EscapeTemplate) (k : ℕ) :
    Stable (sixPrefix pre d h v p t k) := by
  have H := stable_append_escapeLink st d h v
  have len : (pre++[escapeLink d h v]).length+1=v+1 := by simp; omega
  have W := templateBlocks_stable (h:=h) (v:=v) len (by omega) H (t++[some p]) k
  have hl : (pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[some p]) k).length+1 =
      v+1+(t.length+2)*k := by simp [Nat.add_assoc]; omega
  exact templateBlock_stable hl (by omega) W t

theorem sixPhase_split {pre : Pat} {d h v p : ℕ} (t : EscapeTemplate) (k : ℕ) :
    pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[some p]) (k+1)=
      sixPrefix pre d h v p t k++
        [escapeRollSix h v (v+1+(t.length+2)*k) p (v+(t.length+2)*(k+1))] := by
  have H : (t++[some p]).length+1=t.length+2 := by simp [Nat.add_assoc]
  have J : v+1+(t.length+2)*k+(1+t.length)=v+(t.length+2)*(k+1) := by
    rw [Nat.mul_succ]
    omega
  simp only [templateBlocks,H,templateBlock_snoc,templateRow,J,sixPrefix,List.append_assoc,escapeRollSix]

private theorem six_window_order (v b k p : ℕ) (hp : p+1<b) :
    v+1+b*k+p < v+b*(k+1) := by
  rw [Nat.mul_succ]
  omega

theorem six_fit_p {p : ℕ} {t : EscapeTemplate} (fit : TemplateFits 1 (t++[some p])) :
    0<p ∧ p<1+t.length := by
  have H := ((templateFits_append 1 t [some p]).mp fit).2
  exact ⟨H.1,H.2.1⟩

def EscapeSite.advanceSix {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate)
    (k p : ℕ) (hp : p<1+t.length) : EscapeSite d n where
  pre := sixPrefix s.pre d s.h s.v p t k
  h := s.v+1+(t.length+2)*k+p
  v := s.v+(t.length+2)*(k+1)
  dh := by have := s.dh; have := s.hv; omega
  hv := six_window_order _ _ _ _ (by omega)
  size := sixPrefix_length s.size t k
  stable := sixPrefix_stable s.size s.stable t k
  chain := by unfold sixPrefix; exact (((s.chain.append _).append _).append _)
  starts := by
    obtain ⟨xs,e⟩ := s.starts
    exact ⟨xs++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) (t++[some p]) k++
      templateBlock s.h s.v (s.v+1+(t.length+2)*k) t,by simp [sixPrefix,e]⟩

def EscapeSite.sixInput {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p k : ℕ) : Pat :=
  s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) (t++[some p]) (k+1)

theorem EscapeSite.growSix {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p : ℕ)
    (fit : TemplateFits 1 (t++[some p])) (k : ℕ) :
    Raw.case (s.sixInput t p (k+1))=.M ∧ M (s.sixInput t p (k+1))=
      some ((s.advanceSix t (k+1) p (six_fit_p fit).2).sixInput t p k) := by
  let K := k+1
  let T := t++[some p]
  let W := s.v+1+(t.length+2)*K
  let J := s.v+(t.length+2)*(K+1)
  let B := [escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) T K
  let mid := templateBlock s.h s.v W t
  let Q := sixPrefix s.pre d s.h s.v p t K
  have eq : s.pre++B++mid=Q := by simp [B,mid,Q,sixPrefix,T,W,List.append_assoc]
  have HV := s.hv
  have dh := s.dh
  have len := s.size
  have wv : s.v<W := by dsimp [W]; omega
  have bLen : B.length=W-s.v := by simp [B,W,T,Nat.add_assoc]; omega
  have ne : s.pre.length+B.length+mid.length≠1 := by simp [B,mid,T]; omega
  have adm : EscapeAdmissible s.h s.v W B := by
    intro r hr x hx
    rcases List.mem_append.mp hr with link|inside
    · obtain rfl := List.mem_singleton.mp link
      simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · have H := templateBlocks_bound s.hv (show s.v≤s.v+1 by omega) fit K r inside x hx
      simpa only [T,W,List.length_append,List.length_singleton,Nat.add_assoc] using H
  have map : B.map (escapeRollRow s.h s.v (W+p) J) =
      [escapeLink d (W+p) J]++templateBlocks (W+p) J (J+1) T K := by
    simp only [B,List.map_append,List.map_singleton,escapeLink_roll s.dh s.hv,
      templateBlocks_escapeRoll s.hv (show s.v≤s.v+1 by omega)]
    rw [show J+(s.v+1)-s.v=J+1 by omega]
  have qLen : Q.length+1=J := sixPrefix_length s.size t K
  have qStable : Stable Q := sixPrefix_stable s.size s.stable t K
  have outStable : Stable (Q++[escapeLink d (W+p) J]++templateBlocks (W+p) J (J+1) T K) := by
    have L : (Q++[escapeLink d (W+p) J]).length+1=J+1 := by simp; omega
    exact templateBlocks_stable (h:=W+p) (v:=J) L (by omega)
      (stable_append_escapeLink qStable d (W+p) J) T K
  have shifted := M_escapeRollSix (p:=p) (j:=J) (by omega : 0<s.h) s.hv wv s.size bLen ne adm
    (by rw [eq,map,←List.append_assoc]; exact outStable)
  dsimp only at shifted
  rw [eq,map,←List.append_assoc] at shifted
  rw [EscapeSite.sixInput,sixPhase_split t K]
  exact shifted

def EscapeSite.sixTerminal {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p : ℕ) : Pat :=
  sixPrefix s.pre d s.h s.v p t 0++[nodeRow (s.v+1+p) (s.v+t.length+2)]

private theorem EscapeSite.finishSix {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p : ℕ) :
    moves (n+1) (s.sixInput t p 0)=some (s.sixTerminal t p) := by
  let j := s.v+t.length+2
  let u := escapeLink d s.h s.v
  let W := s.v+1
  let mid := templateBlock s.h s.v W t
  let Q := sixPrefix s.pre d s.h s.v p t 0
  have eq : s.pre++[u]++mid=Q := by simp [Q,sixPrefix,templateBlocks,W,u,mid]
  have dh := s.dh
  have hv := s.hv
  have sz := s.size
  have adm : EscapeAdmissible s.h s.v W [u] := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [u,escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    dsimp [W]
    omega
  have map : [u].map (escapeRollRow s.h s.v (W+p) j)=[escapeLink d (W+p) j] := by
    simp [u,escapeLink_roll s.dh s.hv]
  have stable : Stable (Q++[escapeLink d (W+p) j]) :=
    stable_append_escapeLink (sixPrefix_stable s.size s.stable t 0) d (W+p) j
  have grow := M_escapeRollSix (p:=p) (j:=j) (by omega : 0<s.h) s.hv (by omega : s.v<W)
    s.size (by simp [W]) (by simp; omega) adm (by rwa [eq,map])
  dsimp only at grow
  rw [eq,map] at grow
  have ch : TerminalOwnerChain Q d n := by
    rw [←eq]
    exact (s.chain.append _).append _
  have finish := ch.normalize (a:=W+p) (j:=j) (sixPrefix_stable s.size s.stable t 0)
  have final : escapeLink d (W+p) j=([d,d+1,d+2,W+p,j,j+1],3) := rfl
  have target : nodeRow (W+p) j=([0,1,2,W+p,j,j+1],3) := by
    rw [nodeRow,if_neg (by dsimp [W]; omega)]
  rw [EscapeSite.sixInput,sixPhase_split t 0]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,EscapeSite.sixTerminal,←Nat.add_assoc]
  change moves (n+1) (Q++[escapeRollSix s.h s.v W p j])=some (Q++[nodeRow (W+p) j])
  simp only [moves,grow.1,if_true,grow.2,Option.bind_some,final,finish,target]

def EscapeSite.afterSix {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p : ℕ)
    (hp : p<1+t.length) : ℕ→EscapeSite d n
  | 0=>s
  | k+1=>(s.advanceSix t (k+1) p hp).afterSix t p hp k

theorem EscapeSite.moves_six_normalized {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate)
    (p : ℕ) (fit : TemplateFits 1 (t++[some p])) (k : ℕ) :
    moves (k+n+1) (s.sixInput t p k)=some ((s.afterSix t p (six_fit_p fit).2 k).sixTerminal t p) := by
  induction k generalizing s with
  | zero=>simpa only [Nat.zero_add,EscapeSite.afterSix] using s.finishSix t p
  | succ k ih=>
    have step := s.growSix t p fit k
    rw [show k+1+n+1=(k+n+1)+1 by omega]
    rw [moves,step.1,if_pos rfl,step.2,Option.bind_some,EscapeSite.afterSix]
    exact ih _

theorem EscapeSite.sixTerminal_case {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (p : ℕ) :
    Raw.case (s.sixTerminal t p)=.limit := by
  obtain ⟨xs,e⟩ := s.starts
  let tail := xs++[escapeLink d s.h s.v]++templateBlock s.h s.v (s.v+1) t
  have eq : sixPrefix s.pre d s.h s.v p t 0=([0,1,2],1)::tail := by simp [sixPrefix,e,tail,templateBlocks]
  have pos : 0<tail.length := by simp [tail]
  have H := shifted_successor_output_case (c:=s.v-1+p) (j:=s.v+t.length+2) pos
  change Raw.case (([([0,1,2],1)] : Pat)++tail++
    [([0,1,2,s.v-1+p+2,s.v+t.length+2,s.v+t.length+2+1],3)])=.limit at H
  have hd := s.dh
  have hv := s.hv
  have w : s.v-1+p+2=s.v+1+p := by omega
  rw [EscapeSite.sixTerminal,eq]
  simpa [nodeRow,w,show s.v+1+p≠0 by omega,List.singleton_append] using H

/-- For an arbitrary final six-row, all fundamental choices reach
the old local pivot within the shorter template. -/
theorem EscapeSite.strip_six {d n : ℕ} (s : EscapeSite d n) {t : EscapeTemplate} {p : ℕ}
    (fit : TemplateFits 1 (t++[some p])) (m : ℕ) :
    (E (s.pattern (t++[some p])) m).bind (moves (2^m+n))=
      some ((s.afterSix t p (six_fit_p fit).2 (2^m-1)).sixTerminal t p) := by
  let k := 2^m-1
  have pos : 0<2^m := by positivity
  have K : k+1=2^m := by dsimp [k]; omega
  have N : k+n+1=2^m+n := by omega
  rw [s.E_pattern fit,Option.bind_some,←N,←K]
  exact s.moves_six_normalized t p fit k

theorem EscapeSite.strip_six_rank {d n : ℕ} (s : EscapeSite d n) {t : EscapeTemplate} {p : ℕ}
    (fit : TemplateFits 1 (t++[some p])) {α : Ordinal.{0}} :
    HasRankRaw (s.pattern (t++[some p])) α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m, HasRankRaw ((s.afterSix t p (six_fit_p fit).2 (2^(m+1)-1)).sixTerminal t p) (f m)) ∧
      α=⨆ m,f m := by
  have K := s.pattern_case (t++[some p])
  let child (m : ℕ) := s.pre++[escapeLink d s.h s.v]++
    templateBlocks s.h s.v (s.v+1) (t++[some p]) (2^(m+1))
  have Eeq : ∀ m, E (s.pattern (t++[some p])) (m+1)=some (child m) :=
    fun m=>s.E_pattern fit (m+1)
  have step (m : ℕ) : moves (2^(m+1)+n) (child m)=
      some ((s.afterSix t p (six_fit_p fit).2 (2^(m+1)-1)).sixTerminal t p) := by
    simpa only [Eeq,Option.bind_some] using s.strip_six fit (m+1)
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

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.strip_six

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.strip_six_rank
