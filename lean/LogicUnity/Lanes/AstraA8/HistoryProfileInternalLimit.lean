import LogicUnity.Lanes.AstraA8.HistoryProfileBoundaryExit

/-! Internal limit replication also transports under an archive. It
does not request a new old-context predecessor certificate. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {r : R} {p a b n : ℕ}

theorem Ren.unmap_limit (F : Ren H.length K.length L f)
    (on : ∀ x∈r.1,L x) (eq : mapRow f r=([0,1,2,p,a,b],3)) :
    ∃ x y z, r=([0,1,2,x,y,z],3) ∧ f x=p ∧ f y=a ∧ f z=b := by
  obtain ⟨s,k⟩ := r
  have step : k=3 := congrArg Prod.snd eq
  have names : s.map f=[0,1,2,p,a,b] := congrArg Prod.fst eq
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at names
  obtain ⟨u,S,es,eu,v,T,eS,ev,w,U,eT,ew,x,V,eU,ex,y,Z,eV,ey,z,ZZ,eZ,ez,tail⟩ := names
  subst ZZ
  rw [eS,eT,eU,eV,eZ] at es
  have lifted (z : ℕ) (member : z∈s) (key : ℕ) (le : key≤2) (eq : f z=key) : z=key := by
    have small : z≤2 := by
      by_contra! large
      have big := F.big (on _ member) large
      omega
    rw [F.fix _ small] at eq
    exact eq
  have u0 := lifted u (by rw [es];simp) 0 (by decide) eu
  have v1 := lifted v (by rw [es];simp) 1 (by decide) ev
  have w2 := lifted w (by rw [es];simp) 2 (by decide) ew
  exact ⟨x,y,z,by rw [es,u0,v1,w2,step],ex,ey,ez⟩

theorem internal_limit_pair (F : Ren H.length K.length L f)
    (v : Valid (H++B++[([0,1,2,p,a,b],3)]))
    (w : Valid (K++B.map (mapRow f)++[([0,1,2,f p,f a,f b],3)]))
    (on : OnRows L B) (inside : H.length<p) :
    ∃ D, rawStep (H++B++[([0,1,2,p,a,b],3)]) n=some (H++D) ∧
      rawStep (K++B.map (mapRow f)++[([0,1,2,f p,f a,f b],3)]) n=
        some (K++D.map (mapRow f)) ∧
      OnRows L D := by
  have high : 3≤p := by have := F.baseLen;omega
  have high' := F.big (F.high _ inside) high
  let E := B.take (p-1-H.length)
  let T := (H++B).drop (p-1)
  let D := E++RawTransientClosure.copies p T (2^(n+1))
  have src := (node_run (i:=a) (j:=b) high v n).2
  have dst := (node_run (i:=f a) (j:=f b) high' w n).2
  rw [lay inside] at src
  rw [F.lay on inside] at dst
  have cut : T=B.drop (p-1-H.length) := by
    unfold T
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
  have vB : Valid (H++B) := v.prefix
    (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by
      change 2≤(H++B).length;rw [List.length_append];have := F.baseLen;omega))
    (List.prefix_append ..)
  have keep : OnRows L D := by
    have memT : T⊆B := by rw [cut];exact fun _ m=>List.mem_of_mem_drop m
    let mark : Mark H.length L (fun _ _ _=>True) T :=
      ⟨fun _ m=>on _ (memT m),fun _ _ _=>True.intro⟩
    have copies := (mark.blocks F p inside (fun _ m=>row_mem vB (List.mem_append_right _ (memT m)))
      (2^(n+1))).1
    intro r m x hx
    rcases List.mem_append.mp m with m|m
    · exact on _ (List.mem_of_mem_take m) _ hx
    exact copies _ m _ hx
  exact ⟨D,src,dst,keep⟩

theorem archived_internal_limit (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B++[([0,1,2,p,a,b],3)]))
    (w : Valid (K++B.map (mapRow f)++[([0,1,2,f p,f a,f b],3)]))
    (on : OnRows L B) (inside : H.length<p) :
    ∃ D, rawStep (H++B++[([0,1,2,p,a,b],3)]) n=some (H++D) ∧
      rawStep (K++B.map (mapRow f)++[([0,1,2,f p,f a,f b],3)]) n=
        some (K++D.map (mapRow f)) ∧
      ArchiveMap (H++D) (K++D.map (mapRow f)) f L ∧ OnRows L D := by
  obtain ⟨D,src,dst,keep⟩ := internal_limit_pair F v w on inside (n:=n)
  exact ⟨D,src,dst,old.append F (raw_call_valid v src) keep,keep⟩

#print axioms internal_limit_pair
#print axioms Ren.unmap_limit
#print axioms archived_internal_limit
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
