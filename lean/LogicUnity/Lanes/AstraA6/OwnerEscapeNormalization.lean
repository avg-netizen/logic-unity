import LogicUnity.Lanes.AstraA6.OwnerEscapeTemplate

/-! The triangular BO escape calculation on a word of arbitrary
owner-window widths. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

def templateBlocks (h v w : ℕ) (t : EscapeTemplate) : ℕ → Pat
  | 0=>[]
  | k+1=>templateBlocks h v w t k++templateBlock h v (w+(t.length+1)*k) t

@[simp] theorem templateBlocks_length (h v w : ℕ) (t : EscapeTemplate) (k : ℕ) :
    (templateBlocks h v w t k).length=(t.length+1)*k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [templateBlocks,ih,Nat.mul_succ]

theorem templateBlocks_stable {U : Pat} {h v w : ℕ} (hu : U.length+1=w)
    (vw : v<w) (st : Stable U) (t : EscapeTemplate) (k : ℕ) :
    Stable (U++templateBlocks h v w t k) := by
  induction k with
  | zero=>simpa [templateBlocks] using st
  | succ k ih=>
    have len : (U++templateBlocks h v w t k).length+1=w+(t.length+1)*k := by
      simp; omega
    simpa only [templateBlocks,List.append_assoc] using
      templateBlock_stable len (vw.trans_le (Nat.le_add_right _ _)) ih t

theorem templateBlocks_bound {h v w : ℕ} (hv : h<v) (vw : v≤w) {t : EscapeTemplate}
    (fit : TemplateFits 1 t) (k : ℕ) :
    EscapeAdmissible h v (w+(t.length+1)*k) (templateBlocks h v w t k) := by
  induction k with
  | zero=>intro r hr; simp [templateBlocks] at hr
  | succ k ih=>
    intro r hr x hx
    rw [templateBlocks,List.mem_append] at hr
    rcases hr with old|last
    · have H := ih r old x hx
      rw [Nat.mul_succ]
      omega
    · have H := templateBlock_bound hv (vw.trans (Nat.le_add_right _ _)) fit r last x hx
      simp only [templateBlock_length] at H
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact H

theorem templateBlocks_escapeRoll {h v w W j : ℕ} (hv : h<v) (vw : v≤w)
    (t : EscapeTemplate) (k : ℕ) :
    (templateBlocks h v w t k).map (escapeRollRow h v W j)=templateBlocks W j (j+w-v) t k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [templateBlocks,List.map_append,ih,
      templateBlock_escapeRoll hv (vw.trans (Nat.le_add_right _ _))]
    rw [show j+(w+(t.length+1)*k)-v=j+w-v+(t.length+1)*k by omega]

theorem templateBlock_snoc (h v w : ℕ) (t : EscapeTemplate) (u : Option ℕ) :
    templateBlock h v w (t++[u])=
      templateBlock h v w t++[templateRow h v w (1+t.length) u] := by
  simp [templateBlock,templateRows_append,templateRows]

def escapeLink (d h v : ℕ) : Row × ℕ := ([d,d+1,d+2,h,v,v+1],3)

theorem stable_append_escapeLink {P : Pat} (st : Stable P) (d h v : ℕ) :
    Stable (P++[escapeLink d h v]) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with old|last
  · simpa only [List.append_assoc] using st ([escapeLink d h v]++tail) r old hs
  · obtain rfl := List.mem_singleton.mp last
    simp [escapeLink,suitable] at hs

theorem escapeLink_roll {d h v w j : ℕ} (dh : d+2<h) (hv : h<v) :
    escapeRollRow h v w j (escapeLink d h v)=escapeLink d w j := by
  simp [escapeLink,escapeRollRow,escapeRollAddress,show d<h by omega,show d+1<h by omega,dh,
    show ¬v<h by omega,show ¬v+1<h by omega,show v≠h by omega,show v+1≠h by omega]
  omega

def escapePrefix (pre : Pat) (d h v : ℕ) (t : EscapeTemplate) (k : ℕ) : Pat :=
  pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) k++
    templateBlock h v (v+1+(t.length+2)*k) t

theorem escapePrefix_length {pre : Pat} {d h v : ℕ} (hu : pre.length+1=v)
    (t : EscapeTemplate) (k : ℕ) :
    (escapePrefix pre d h v t k).length+1=v+(t.length+2)*(k+1) := by
  simp [escapePrefix,Nat.mul_succ,Nat.add_assoc]
  omega

theorem escapePrefix_stable {pre : Pat} {d h v : ℕ} (hu : pre.length+1=v)
    (st : Stable pre) (t : EscapeTemplate) (k : ℕ) :
    Stable (escapePrefix pre d h v t k) := by
  have H := stable_append_escapeLink st d h v
  have len : (pre++[escapeLink d h v]).length+1=v+1 := by simp; omega
  have W := templateBlocks_stable (h:=h) (v:=v) len (by omega) H (t++[none]) k
  have hl : (pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) k).length+1 =
      v+1+(t.length+2)*k := by simp [Nat.add_assoc]; omega
  exact templateBlock_stable hl (by omega) W t

theorem escapePhase_split {pre : Pat} {d h v : ℕ} (t : EscapeTemplate) (k : ℕ) :
    pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) (k+1)=
      escapePrefix pre d h v t k++
        [escapeRollFive h v (v+1+(t.length+2)*k) (v+(t.length+2)*(k+1))] := by
  have H : (t++[none]).length+1=t.length+2 := by simp [Nat.add_assoc]
  have J : v+1+(t.length+2)*k+(1+t.length)=v+(t.length+2)*(k+1) := by
    rw [Nat.mul_succ]
    omega
  simp only [templateBlocks,H,templateBlock_snoc,templateRow,J,escapePrefix,List.append_assoc]

private theorem escape_window_order (v b k : ℕ) (hb : 2≤b) :
    v+1+b*k < v+b*(k+1) := by
  rw [Nat.mul_succ]
  omega

/-- One growing M move lowers the remaining positive block count by
one, and leaves all the earlier rows where they were. -/
theorem escape_growing_step {pre : Pat} {d h v : ℕ} (dh : d+2<h) (hv : h<v)
    (hu : pre.length+1=v) (st : Stable pre) (t : EscapeTemplate)
    (fit : TemplateFits 1 (t++[none])) (k : ℕ) :
    let Q := escapePrefix pre d h v t (k+1)
    let W := v+1+(t.length+2)*(k+1)
    let J := v+(t.length+2)*(k+2)
    let p := pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) (k+2)
    Raw.case p=.M ∧
      M p=some (Q++[escapeLink d W J]++templateBlocks W J (J+1) (t++[none]) (k+1)) := by
  dsimp only
  let K := k+1
  let T := t++[none]
  let W := v+1+(t.length+2)*K
  let J := v+(t.length+2)*(K+1)
  let B := [escapeLink d h v]++templateBlocks h v (v+1) T K
  let mid := templateBlock h v W t
  let Q := escapePrefix pre d h v t K
  have eq : pre++B++mid=Q := by simp [B,mid,Q,escapePrefix,T,W,List.append_assoc]
  have wv : v<W := by dsimp [W]; omega
  have jW : W<J := escape_window_order v _ K (by omega)
  have bLen : B.length=W-v := by simp [B,W,T,Nat.add_assoc]; omega
  have ne : pre.length+B.length+mid.length≠1 := by simp [B,mid,T]; omega
  have adm : EscapeAdmissible h v W B := by
    intro r hr x hx
    rcases List.mem_append.mp hr with link|inside
    · obtain rfl := List.mem_singleton.mp link
      simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · have H := templateBlocks_bound hv (show v≤v+1 by omega) fit K r inside x hx
      simpa only [T,W,List.length_append,List.length_singleton,Nat.add_assoc] using H
  have map : B.map (escapeRollRow h v W J) =
      [escapeLink d W J]++templateBlocks W J (J+1) T K := by
    simp only [B,List.map_append,List.map_singleton,escapeLink_roll dh hv,
      templateBlocks_escapeRoll hv (show v≤v+1 by omega)]
    rw [show J+(v+1)-v=J+1 by omega]
  have qLen : Q.length+1=J := escapePrefix_length hu t K
  have qStable : Stable Q := escapePrefix_stable hu st t K
  have outStable : Stable (Q++[escapeLink d W J]++templateBlocks W J (J+1) T K) := by
    have L : (Q++[escapeLink d W J]).length+1=J+1 := by simp; omega
    exact templateBlocks_stable (h:=W) (v:=J) L (by omega) (stable_append_escapeLink qStable d W J) T K
  have shifted := M_escapeRoll (j:=J) (by omega : 0<h) hv wv hu bLen ne adm
    (by rw [eq,map,←List.append_assoc]; exact outStable)
  dsimp only at shifted
  rw [eq,map,←List.append_assoc] at shifted
  rw [escapePhase_split t K]
  exact shifted

/-- Compute the next normalized limit by retaining all copies.
The index k denotes one less than the current number of blocks. -/
def escapeNormalized (pre : Pat) (d h v : ℕ) (t : EscapeTemplate) : ℕ → Pat
  | 0=>escapePrefix pre d h v t 0++[nodeRow (v+1) (v+t.length+2)]
  | k+1=>escapeNormalized (escapePrefix pre d h v t (k+1)) d
       (v+1+(t.length+2)*(k+1)) (v+(t.length+2)*(k+2)) t k

/-- Exactly k increasing copies and n+1 final owner moves, for k+1
blocks and a parent owner chain of depth n. -/
theorem moves_escape_normalized {d n : ℕ} (t : EscapeTemplate)
    (fit : TemplateFits 1 (t++[none])) (k : ℕ) :
    ∀ {pre : Pat} {h v : ℕ}, d+2<h → h<v → pre.length+1=v →
      Stable pre → TerminalOwnerChain pre d n →
      moves (k+n+1) (pre++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) (k+1)) =
         some (escapeNormalized pre d h v t k) := by
  induction k with
  | zero=>
    intro pre h v dh hv hu st ch
    let P := pre++[escapeLink d h v]++templateBlock h v (v+1) t
    have eq : escapePrefix pre d h v t 0=P := by simp [escapePrefix,templateBlocks,P]
    have stP : Stable P := eq ▸ escapePrefix_stable hu st t 0
    have chP : TerminalOwnerChain P d n := by
      change TerminalOwnerChain (pre++[escapeLink d h v]++templateBlock h v (v+1) t) d n
      exact (ch.append _).append _
    have fin := escape_finish (pre:=pre) (mid:=templateBlock h v (v+1) t) (j:=v+t.length+2)
      dh hv hu stP chP
    rw [escapePhase_split t 0]
    simpa [escapeNormalized,eq,P,escapeLink,Nat.add_assoc] using fin
  | succ k ih=>
    intro pre h v dh hv hu st ch
    let Q := escapePrefix pre d h v t (k+1)
    let W := v+1+(t.length+2)*(k+1)
    let J := v+(t.length+2)*(k+2)
    have wJ : W<J := escape_window_order v _ (k+1) (by omega)
    have dw : d+2<W := by dsimp [W]; omega
    have step := escape_growing_step dh hv hu st t fit k
    dsimp only at step
    have cQ : TerminalOwnerChain Q d n := by
      unfold Q escapePrefix
      exact (((ch.append _).append _).append _)
    have next := ih (pre:=Q) (h:=W) (v:=J) dw wJ
      (escapePrefix_length hu t (k+1)) (escapePrefix_stable hu st t (k+1)) cQ
    rw [show k+1+n+1=(k+n+1)+1 by omega]
    simp only [moves,step.1,if_true,step.2,Option.bind_some,escapeNormalized]
    exact next

def escapeTriangle : ℕ → ℕ
  | 0=>0
  | k+1=>escapeTriangle k+(k+1)

theorem double_escapeTriangle (k : ℕ) : 2*escapeTriangle k=k*(k+1) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [escapeTriangle,Nat.mul_add,ih]
    ring

theorem escapeNormalized_length (t : EscapeTemplate) (k : ℕ) :
    ∀ {pre : Pat} {d h v : ℕ}, pre.length+1=v →
      (escapeNormalized pre d h v t k).length=v+(t.length+2)*escapeTriangle (k+1) := by
  induction k with
  | zero=>
    intro pre d h v hLen
    rw [escapeNormalized,List.length_append,List.length_singleton,escapePrefix_length hLen]
    simp [escapeTriangle]
  | succ k ih=>
    intro pre d h v hLen
    rw [escapeNormalized,ih (escapePrefix_length hLen t (k+1)),
      show escapeTriangle (k+1+1)=escapeTriangle (k+1)+(k+2) from rfl]
    ring

theorem escapeNormalized_case (t : EscapeTemplate) (k : ℕ) :
    ∀ {pre : Pat} {d h v : ℕ}, (∃ xs, pre=([0,1,2],1)::xs) → 2≤v →
      Raw.case (escapeNormalized pre d h v t k)=.limit := by
  induction k with
  | zero=>
    intro pre d h v starts height
    obtain ⟨xs,e⟩ := starts
    have P : escapePrefix pre d h v t 0 = ([0,1,2],1)::(xs++[escapeLink d h v]++templateBlock h v (v+1) t) := by
      simp [escapePrefix,e,templateBlocks]
    have pos : 0 < (xs++[escapeLink d h v]++templateBlock h v (v+1) t).length := by simp
    have case' := shifted_successor_output_case (c:=v-1) (j:=v+t.length+2) pos
    change Raw.case (([([0,1,2],1)] : Pat) ++
      (xs++[escapeLink d h v]++templateBlock h v (v+1) t) ++
      [([0,1,2,v-1+2,v+t.length+2,v+t.length+2+1],3)]) = .limit at case'
    rw [escapeNormalized,P]
    simpa [nodeRow,show v-1+2=v+1 by omega,show v+1≠0 by omega,List.singleton_append] using case'
  | succ k ih=>
    intro pre d h v starts height
    obtain ⟨xs,e⟩ := starts
    rw [escapeNormalized]
    exact ih
      ⟨xs++[escapeLink d h v]++templateBlocks h v (v+1) (t++[none]) (k+1)++
        templateBlock h v (v+1+(t.length+2)*(k+1)) t,by simp [escapePrefix,e]⟩ (by omega)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.moves_escape_normalized

#print axioms LogicUnity.Lanes.AstraA6.escapeNormalized_length
