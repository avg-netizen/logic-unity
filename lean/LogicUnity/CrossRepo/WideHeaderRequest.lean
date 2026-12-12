import LogicUnity.CrossRepo.WideBareWarmHeaders

/-! The surviving length-eight header reads the previous
head's companion and the archive below the live atom.
Its interpretation is a bounded affine copy, not a
genuine ordinal successor. -/
namespace LogicUnity.CrossRepo.WideHeaderRequest

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmRead WideBareWarmFan WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideWarmExit WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

def hook (u v p a c : ℕ) : Row×ℕ := ([u,v,v+1,p,a,c,c+1,c+2],4)

def rename (u v a c x : ℕ) : ℕ :=
  if x<u then x else if x=u then a else if x=v then c else c+1+x-(v+1)

theorem newPrefix_pair {k : ℕ} (C : Chart k) (P : Pat) (a c : ℕ) :
    newPrefix C P a c=(P++[firstRow C.u C.v a c])++[hook C.u C.v C.parent a c] := by
  simp [newPrefix,evens,evenHead,firstRow,X_head,hook,List.range_succ,List.range',List.append_assoc]

theorem affine {u v a c : ℕ} (uv : u<v) (i : ℕ) :
    rename u v a c (v+1+i)=c+1+i := by
  simp [rename,show ¬v+1+i<u by omega,show ¬v+1+i=u by omega,show ¬v+1+i=v by omega]
  omega

theorem entry {u v p a c x : ℕ} (uv : u<v) (vp : v+1<p) (upper : x≤p)
    (named : x<u ∨ x=u ∨ x=v ∨ v+1≤x) :
    apEntry (hook u v p a c).1 4 x=some (rename u v a c x) := by
  rcases named with low|eq|eq|hi
  · simp [hook,apEntry,fromEnd,rename,low,not_lt.mpr upper]
  · subst x
    simp [hook,apEntry,fromEnd,rename,show ¬p<u by omega,show u<v+1 by omega]
  · subst x
    simp [hook,apEntry,fromEnd,rename,show ¬p<v by omega,show ¬v<u by omega,show v≠u by omega,
      show u≠v by omega]
  · simp [hook,apEntry,fromEnd,rename,not_lt.mpr upper,show ¬x<u by omega,
      show x≠u by omega,show x≠v by omega,show ¬x<v+1 by omega]

theorem map_hook {s t p u v a c : ℕ} (st : s<t) (tp : t+1<p) (pu : p<u) (uv : u<v) :
    mapRow (rename u v a c) (hook s t p u v)=hook s t p a c := by
  have old (x : ℕ) (hx : x<u) : rename u v a c x=x := if_pos hx
  have own : rename u v a c u=a := by simp [rename]
  have next : rename u v a c v=c := by simp [rename,show ¬v<u by omega,show v≠u by omega]
  have succ : rename u v a c (v+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
  have succ2 : rename u v a c (v+2)=c+2 := affine uv 1
  simp only [mapRow,hook,List.map_cons,List.map_nil,old s (by omega),old t (by omega),
    old (t+1) (by omega),old p pu,own,next,succ,succ2]

theorem hook_copy (Q : Pat) (S : Slice) (u v p a c : ℕ) (uv : u<v) (vp : v+1<p)
    (start : S.start=v+1) (stop : S.stop=p) (present : S.Present Q) (size : Q.length≠1)
    (named : ∀ r∈S.rows,∀ x∈r.1,x≤p ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x)) :
    copied (Q++[hook u v p a c])=some (Q++S.rows.map (mapRow (rename u v a c))) := by
  obtain ⟨L,D,lb,shape⟩ := present
  have h : S.rows.length=p-(v+1) := by unfold Slice.stop at stop; omega
  have reflect : optMap (fun r : Row×ℕ=>(ap r.1 (hook u v p a c).1 4).map (fun t=>(t,r.2)))
      S.rows=some (S.rows.map (mapRow (rename u v a c))) := by
    apply optMap_eq_map
    intro r hr
    have eq : ap r.1 (hook u v p a c).1 4=some (r.1.map (rename u v a c)) :=
      ap_of_entries (by simp [hook,fromEnd])
        (fun x hx=>entry uv vp (named r hr x hx).1 (named r hr x hx).2)
    rw [eq]
    rfl
  rw [shape]
  exact copied_block (by decide : 4+2≤8) (lb.trans start) h
    (by rw [shape] at size; simpa only [List.length_append] using size) reflect

/-- A copy with the local predecessor obligations discharged is
one unpaid raw move. The statement uses the actual slice and its
entire literal image, even when it contains old tile copies. -/
theorem hook_replay (Q : Pat) (S : Slice) (u v p a c : ℕ) (uv : u<v) (vp : v+1<p)
    (start : S.start=v+1) (stop : S.stop=p) (present : S.Present Q) (size : Q.length≠1)
    (named : ∀ r∈S.rows,∀ x∈r.1,x≤p ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x))
    (stable : Stable Q)
    (localRows : ∀ r∈S.rows.map (mapRow (rename u v a c)),suitable r.1=true →
      Local (Q++S.rows.map (mapRow (rename u v a c))) r) :
    Replay 1 (Q++[hook u v p a c]) (Q++S.rows.map (mapRow (rename u v a c))) := by
  let R := S.rows.map (mapRow (rename u v a c))
  have cp := hook_copy Q S u v p a c uv vp start stop present size named
  have m : M (Q++[hook u v p a c])=some (Q++R) := by
    apply M_of_triv cp
    intro r hr fit
    rcases List.mem_append.mp hr with old|new
    · exact stable _ r old fit
    · have lr := localRows r new fit
      let z := r.1.getD r.2 0
      let w := r.1.getD (r.2-1) 0
      change z≤w ∨ (z-1<(Q++R).length ∧ completionPredecessor (Q++R) z≤w) at lr
      change (((chainXs (Q++R) w z z).drop 1).dropLast)=[]
      by_cases le : z≤w
      · rw [chainXs_stop _ (not_lt.mpr le)]
        rfl
      · have pred : completionPredecessor (Q++R) z≤w := (lr.resolve_left le).2
        have chain : chainXs (Q++R) w z z=z::[completionPredecessor (Q++R) z] := by
          conv_lhs => arg 3; rw [show z=z-1+1 by omega]
          rw [chainXs_follow_gap _ (by omega : w<z) rfl,chainXs_stop _ (not_lt.mpr pred)]
        rw [chain]
        rfl
  exact .transient (case_of_copy size cp (by simp [hook]) (by simp [hook])) m (.done _)

theorem replay_single_hook (Q : Pat) (s t p u v a c : ℕ)
    (st : s<t) (tp : t+1<p) (pu : p<u) (uv : u<v)
    (old : (⟨v+1,[hook s t p u v]⟩ : Slice).Present Q) (size : Q.length≠1)
    (stable : Stable Q) :
    Replay 1 (Q++[hook u v (v+2) a c]) (Q++[hook s t p a c]) := by
  let S : Slice := ⟨v+1,[hook s t p u v]⟩
  have im : S.rows.map (mapRow (rename u v a c))=[hook s t p a c] := by
    change [mapRow (rename u v a c) (hook s t p u v)]=_
    rw [map_hook st tp pu uv]
  have bnd : ∀ r∈S.rows,∀ x∈r.1,x≤v+2 ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x) := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [hook,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  have out := hook_replay Q S u v (v+2) a c uv (by omega) rfl rfl old size bnd stable (by
    rw [im]
    intro r h f
    obtain rfl := List.mem_singleton.mp h
    simp [hook,suitable] at f)
  rwa [im] at out

end LogicUnity.CrossRepo.WideHeaderRequest

#print axioms LogicUnity.CrossRepo.WideHeaderRequest.hook_replay
#print axioms LogicUnity.CrossRepo.WideHeaderRequest.replay_single_hook
