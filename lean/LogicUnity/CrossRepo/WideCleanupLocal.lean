import LogicUnity.CrossRepo.WideAlternatingRun
import LogicUnity.CrossRepo.WideLimitPair

/-! Local rules for the final ribbon cleanup: a missing old
seam forces deletion, and the last short caller really reaches
the ordinary paired limit in two moves. -/
namespace LogicUnity.CrossRepo.WideCleanupLocal

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideNormalizationTrace WideLimitPair

private theorem optMap_failed {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∃ x∈xs,f x=none) : optMap f xs=none := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨v,hv,err⟩ := h
    rcases List.mem_cons.mp hv with rfl|tail
    · simp [optMap,err]
    · rw [optMap,ih ⟨_,tail,err⟩]
      cases f x <;> rfl

theorem ap_missing {s t : Row} {l x : ℕ}
    (hx : x∈s) (ge : t.headD 0≤x)
    (lt : x<fromEnd t (l+2)) (missing : x∉t) :
    ap s t l=none := by
  unfold ap
  split
  · rfl
  · apply optMap_failed
    refine ⟨x,hx,?_⟩
    unfold apEntry
    by_cases high : fromEnd t (l+1)<x
    · rw [if_pos high]
    · rw [if_neg high,if_neg (not_lt.mpr ge),if_pos lt,if_neg missing]

theorem copied_block_missing {P B D : Pat} {t : Row} {l : ℕ}
    (hl : l+2≤t.length)
    (start : P.length+1=fromEnd t (l+2))
    (len : B.length=fromEnd t (l+1)-fromEnd t (l+2))
    (size : P.length+B.length+D.length≠1)
    (fail : ∃ r∈B, ∃ x∈r.1,
      t.headD 0≤x ∧ x<fromEnd t (l+2) ∧ x∉t) :
    copied (P++B++D++[(t,l)])=none := by
  have hc : ¬(t.length<l+2 ∨ fromEnd t (l+2)<1) := by omega
  have range : ((P++B++D++[(t,l)]).drop (fromEnd t (l+2)-1)).take
      (fromEnd t (l+1)-fromEnd t (l+2))=B := by
    rw [show fromEnd t (l+2)-1=P.length by omega,←len]
    simp [List.append_assoc]
  have failed : optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s=>(s,r.2))) B=none := by
    obtain ⟨r,hr,x,hx,hlo,hhi,bad⟩ := fail
    apply optMap_failed
    exact ⟨r,hr,by simp [ap_missing hx hlo hhi bad]⟩
  rw [copied_concat (by simp only [List.length_append]; exact size)]
  rw [copiedWith,if_neg hc,range,failed]
  rfl

/-- A missing older entry in the *actual read window* forces the
raw deletion case, independently of how the terminal looks. -/
theorem case_block_missing {P B D : Pat} {t : Row} {l : ℕ}
    (hl : l+2≤t.length)
    (start : P.length+1=fromEnd t (l+2))
    (len : B.length=fromEnd t (l+1)-fromEnd t (l+2))
    (size : P.length+B.length+D.length≠1)
    (fail : ∃ r∈B, ∃ x∈r.1,
      t.headD 0≤x ∧ x<fromEnd t (l+2) ∧ x∉t) :
    case (P++B++D++[(t,l)])=.del := by
  have sz : (P++B++D++[(t,l)]).length≠2 := by simp; omega
  rw [case,if_neg sz,copied_block_missing hl start len size fail,if_pos rfl]

def short (a j : ℕ) : Row × ℕ := ([0,1,2,3,a,j,j+1,j+2],4)

def shortInput (P : Pat) (a j : ℕ) : Pat := (P++[nodeRow a j])++[short a j]

private theorem small_copy {P : Pat} {a j : ℕ}
    (basePre : base<+:P) :
    copied (shortInput P a j)=some (P++[nodeRow a j]++[Z a j (j+1)]) := by
  obtain ⟨T,h⟩ := basePre
  have opt :
      optMap (fun r : Row × ℕ=> (ap r.1 (short a j).1 4).map (fun s=>(s,r.2)))
        [([0,1,2,3],1)] = some [Z a j (j+1)] := by rfl
  have out := copied_block (pre:=[([0,1,2],1)]) (blk:=[([0,1,2,3],1)])
    (mid:=T++[nodeRow a j]) (by simp [short]) rfl rfl (by simp; omega) opt
  simp only [shortInput,←h,base,List.append_assoc]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,short] using out

private theorem small_second_copy {P : Pat} {a j : ℕ} (pre : P.length+1=j)
    (lo : 2<a) (hi : a<j) (basePre : base<+:P) :
    copied ((P++[nodeRow a j])++[Z a j (j+1)]) = some (WideLimitPair.paired P a j) := by
  have map : ap (nodeRow a j).1 (Z a j (j+1)).1 1 = some (nodeRow j (j+1)).1 := by
    let f := sub a j 1
    have z : f 0=0 := by simp [f,sub,show 0<a by omega]
    have o : f 1=1 := by simp [f,sub,show 1<a by omega]
    have t : f 2=2 := by simp [f,sub,lo]
    have p : f a=j := by simp [f,sub]
    have J : f j=j+1 := by simp [f,sub,show ¬j<a by omega,show j≠a by omega]
    have J' : f (j+1)=j+2 := by simp [f,sub,show ¬j+1<a by omega,show j+1≠a by omega]
    have mm : (nodeRow a j).1.map f=(nodeRow j (j+1)).1 := by
      simp [nodeRow,show a≠0 by omega,show j≠0 by omega,z,o,t,p,J,J']
    rw [←mm]
    apply ap_of_entries (by simp [Z,fromEnd]; omega)
    intro x hx
    have h : x≤j+1 ∧ (x≤a ∨ j≤x) := by
      simp [nodeRow,show a≠0 by omega] at hx
      omega
    have lift := apEntry_C hi (by omega : j<j+1) h.1 h.2
    rw [show j+1-j=1 by omega] at lift
    exact lift
  have opt : optMap (fun r : Row×ℕ=>(ap r.1 (Z a j (j+1)).1 1).map (fun s=>(s,r.2)))
      [nodeRow a j] = some [nodeRow j (j+1)] := by
    simp only [optMap,map,Option.map_some]
    simp [nodeRow,show a≠0 by omega,show j≠0 by omega]
  have out := copied_block (pre:=P) (blk:=[nodeRow a j]) (mid:=[])
    (by simp [Z] : 1+2≤(Z a j (j+1)).1.length) pre
    (by change 1=j+1-j; omega)
    (by have H : 2≤P.length := basePre.length_le; simp only [List.length_nil,List.length_singleton]; omega) opt
  simpa only [List.append_nil,Z,WideLimitPair.paired] using out

private theorem unchanged_completion {Q B : Pat} {t : Row × ℕ}
    (hQ : Stable Q) (even : ∀ r∈B,suitable r.1=false)
    (copy : copied (Q++[t])=some (Q++B)) :
    M (Q++[t])=some (Q++B) := by
  rw [M,copy,Option.map_some,replay_complete_suffix_agrees _ _ hQ,replayCompleteSuffix,
    positions_none even]
  rfl

theorem short_cleanup {P : Pat} {a j : ℕ}
    (pre : P.length+1=j) (lo : 2<a) (hi : a<j)
    (basePre : base<+:P) (stable : Stable P) :
    Replay 2 (shortInput P a j) (WideLimitPair.paired P a j) ∧ case (WideLimitPair.paired P a j)=.limit := by
  let Q := P++[nodeRow a j]
  let middle := Q++[Z a j (j+1)]
  have len : Q.length+1=j+1 := by simp [Q]; omega
  have st : Stable Q := stable_even_suffix stable (by simp [nodeRow,show a≠0 by omega,suitable])
  have sz₁ : (shortInput P a j).length≠2 := by
    change (Q++[short a j]).length≠2
    simp only [List.length_append,List.length_singleton,len]
    omega
  have sz₂ : middle.length≠2 := by simp only [middle,List.length_append,List.length_singleton,len]; omega
  have cp₁ := small_copy (P:=P) (a:=a) (j:=j) basePre
  have cp₂ := small_second_copy pre lo hi basePre
  have h₁ : case (shortInput P a j)=.M := by
    rw [case,if_neg sz₁,cp₁,if_neg (Option.some_ne_none _),kind,if_neg sz₁,
      shortInput,List.getLast?_append,List.getLast?_singleton]
    simp [short]
  have h₂ : case middle=.M := Z_case sz₂ (by rw [cp₂]; exact Option.some_ne_none _)
  have m₁ : M (shortInput P a j)=some middle :=
    unchanged_completion st (by simp [Z,suitable]) cp₁
  have m₂ : M middle=some (WideLimitPair.paired P a j) :=
    unchanged_completion st (B:=[nodeRow j (j+1)])
      (by simp [nodeRow,show j≠0 by omega,suitable]) cp₂
  refine ⟨.transient h₁ m₁ (.transient h₂ m₂ (.done _)),?_⟩
  obtain ⟨T,h⟩ := basePre
  have form  : WideLimitPair.paired P a j = base++(T++[nodeRow a j])++[nodeRow j (j+1)] := by
    simp [WideLimitPair.paired,←h,List.append_assoc]
  rw [form,case_node]
  simp [show j≠0 by omega]

end LogicUnity.CrossRepo.WideCleanupLocal

#print axioms LogicUnity.CrossRepo.WideCleanupLocal.case_block_missing
#print axioms LogicUnity.CrossRepo.WideCleanupLocal.short_cleanup
