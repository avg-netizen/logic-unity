import LogicUnity.CrossRepo.DotRankD2OuterDependentDirect

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {K:DotMacroClass} {x:DotRootLoc} {h k b:ℕ} {S R W T:Pat} {r:Row×ℕ}

theorem dot_direct_two_aim_sound (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T)
    (head:RootHead x.root T) (mode:DotLooseDirectMode (.up x.loc.d) [h,x.root] b r) :
    AnchorSound (.up x.loc.d) (S++(R++W++T)++[r]) := by
  have ik:x.root < k:=by have :=root.pos;omega
  have q:DotFlexGood K x.loc x.root k (W++T):=upper.here x.above ik atH gw
  have cert:=((rooted_usable _).rich ((rooted_usable _).close (q.here (L:=[]) base x.above root atK).2 atI rs)).get
  have eq:S++(R++W++T)=S++(R++(W++T)):=by simp only [List.append_assoc]
  rw [←eq] at cert
  have ready:=dot_direct_two_aim_ready base hh hb rs atI root atK atH atB gw upper head mode
  obtain ⟨X,pr,size,rfl⟩:=mode
  let l:=Site.up x.loc.d
  have len:(columnNames X.mark.site X.older).length=
      ((stageNames l [h,x.root]).take (X.older.length+2)++[[h,x.root].headD l.c]).length:=by
    simp [columnNames,List.length_take,stageNames_len] at size ⊢ <;> omega
  have even:=columns_balanced_even (columnNames X.mark.site X.older) ((stageNames l [h,x.root]).take (X.older.length+2)++[[h,x.root].headD l.c]) X.source X.stop b len
  change suitable (dotRouteMacro X l [h,x.root] b).1=false at even
  have front:=pr.front
  change X.mark.aims.headD X.mark.site.c < l.h at front
  have oldBase:=X.mark.base_bound
  have oldOrd:=X.mark.site.ord
  have oo:=l.ord
  have xc:x.loc.d.c < x.root:=by have :=x.above;omega
  have xc':l.c < x.root:=xc
  have hc:l.c < h:=xc'.trans hh
  have bc:l.c < b:=hc.trans hb
  have safe:Clear l.h l.b [dotRouteMacro X l [h,x.root] b]:=by
    intro t mt
    obtain rfl:=List.mem_singleton.mp mt
    refine ⟨fun u mu=>?_,by rw [even];simp⟩
    simp only [dotRouteMacro,columns,columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at mu
    rcases mu with (((((rfl|rfl|rfl)|a)|rfl)|rfl)|(a|rfl))|(rfl|rfl)
    all_goals try have :=X.mark.mem_bound X.src_mem
    all_goals try have :=X.mark.mem_bound X.dst_mem
    all_goals first | omega | (have :=X.mark.mem_bound (X.older_mem a);omega) |
      (have mem:=List.mem_of_mem_take a
       change u∈stageNames l [h,x.root] at mem
       change u∈[l.h,l.b,l.c,x.root] at mem
       simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
       rcases mem with rfl|rfl|rfl|rfl <;> change _ ≤ l.h ∨ l.b ≤ _ <;> omega)
  refine ⟨cert.anchor.append _,?_,?_,ready⟩
  · intro t mt
    exact (List.mem_append.mp mt).elim (cert.safe t) (safe t)
  · intro t mt su
    rcases List.mem_append.mp mt with old|new
    · exact cert.high t old su
    obtain rfl:=List.mem_singleton.mp new
    rw [even] at su
    contradiction

theorem dot_direct_two_aim_rich (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T)
    (head:RootHead x.root T) (mode:DotLooseDirectMode (.up x.loc.d) [h,x.root] b r) :
    AnchorRich (.up x.loc.d) (S++(R++W++T)++[r]) := by
  intro o f ac t
  cases o with
  | start=>exact False.elim ac.prev
  | up d=>
    have ir:x.loc.d.c < x.root:=by have :=x.above;omega
    have fc:f x.loc.d.c=d.c:=ac.c
    change Tail x.loc.d.c f at t
    have bot:d.c < f x.root:=by rw [←fc];have :=t.up _ ir.le;have :=t.le;omega
    let y:DotRootLoc:=⟨⟨d,d.c,le_rfl⟩,f x.root,bot⟩
    have m:Loc.Mor x.loc y.loc f:=by
      refine ⟨ac.prev,ac.h,ac.b,?_,fun u=>False.elim (by omega)⟩
      change f x.loc.base=d.c
      rw [base];exact ac.c
    have iK:x.root≤k:=by omega
    have iH:x.root≤h:=hh.le
    have kH:k≤h:=by omega
    have iB:x.root≤b:=by omega
    have tk:Tail k f:=t.after (ir.le.trans iK)
    have ti:Tail x.root f:=t.after ir.le
    have th:Tail h f:=ti.after iH
    have tb:Tail b f:=ti.after iB
    have adI:d.c+(tr f S).length=f x.root:=by rw [tr_len,←fc,←t.add,atI]
    have adK:f k=y.root+(tr f R).length:=by rw [tr_len,atK,ti.add]
    have adH:f k+(tr f W).length=f h:=by rw [tr_len,←tk.add,atH]
    have adB:f h+(tr f T).length=f b:=by rw [tr_len,←th.add,atB]
    have hH:y.root < f h:=by change f x.root < f h;rw [←show x.root+(h-x.root)=h by omega,ti.add];omega
    have hB:f h < f b:=by rw [←show h+(b-h)=b by omega,th.add];omega
    have sr:rooted 0 (.up d) [] (tr f S):=by simpa using rooted_map rs ac t
    have rr:DotFlexRoot K (.up d) [] y.root (tr f R):=by simpa using root.map ac ti
    have md:DotLooseDirectMode (.up d) [f h,y.root] (f b) (mapRow f r):=by
      apply dot_loose_direct_rebase mode ac.prev tb (by simp) ?_ (by rfl)
      rw [stageNames_map ac]
      rfl
    rw [tr_add,tr_add,tr_add,tr_add]
    change AnchorSound (.up d) ((tr f S)++(tr f R++tr f W++tr f T)++[mapRow f r])
    exact dot_direct_two_aim_sound (x:=y) rfl hH hB sr adI rr adK adH adB (gw.map m tk) (upper.map m th) head.map md

#print axioms dot_direct_two_aim_rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
