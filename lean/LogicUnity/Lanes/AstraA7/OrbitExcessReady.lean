import LogicUnity.Lanes.AstraA7.OrbitExcessBlock

/-! Excess return, without an arity bound: run the actual
raw read, build the whole mobile output, and reflect it
back into the original rooted stack. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l : Site} {B H : List ℕ} {h i b a : ℕ} {S : Pat}

theorem root_stack_child {X : StackMark} {h b : ℕ} {T E : Pat}
    (q : Allows (rooted X.aims.length) X.site X.aims h T)
    (u : Block rootStackWorld X h b E) (ad : h+T.length=b) :
    Allows (rooted X.aims.length) X.site X.aims h (T++E) :=
  root_stack_extend q ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ root_stack_rules⟩⟩ ad

private theorem grabbed {V D Z : Pat} {t : R} (pr : V++D<+:Z)
    (a : cutLo t=V.length+1) (b : cutHi t=V.length+D.length+1) :
    spanRows Z t=D := by
  obtain ⟨U,e⟩ := pr
  unfold spanRows
  rw [a,b,←e,show V.length+1-1=V.length by omega,
    show V.length+D.length+1-(V.length+1)=D.length by omega,
    List.append_assoc,List.drop_left,List.take_left]

/-- This theorem makes no assumption about the width or
length of the returned donor. The only syntax is the
native, equal-column excess return. -/
theorem excess_ready (w : rooted (B.length+2) l (h::i::B) S)
    (ad : l.c+S.length=b) (oldest : i::B=H++[a]) :
    let X : StackMark := ⟨l,i::B,
      fun x hx=>(rooted_order w).2.2 _ (List.mem_cons_of_mem _ hx),
      (List.pairwise_cons.mp (rooted_order w).2.1).2⟩
    let o := Site.up (excessDeck X (h:=h) (b:=b)
      (show i < h from (List.pairwise_cons.mp (rooted_order w).2.1).1 _ (by simp))
      (by obtain ⟨_,_,A,T,eq,pin,_,ok,_⟩ := w
          rw [eq,List.length_append] at ad
          have := ok.1
          omega))
    Ready l (S++([rowNode l h b]++([faceRow l a h b (b+1)]++
      (prepareColumns l o B i++[excessRibbon l o B i (o.c+B.length+1)])))) := by
  intro X o
  have sh : X.aims=i::B := rfl
  have hTop : rootStackWorld.top X < h :=
    (List.pairwise_cons.mp (rooted_order w).2.1).1 i (by simp)
  have faces : X.aims=H++[a] := sh.trans oldest
  obtain ⟨lh,low,A,T,eS,atH,y,upper,head⟩ := w
  subst S
  have w : rooted (B.length+2) l (h::i::B) (A++T) := ⟨lh,low,A,T,rfl,atH,y,upper,head⟩
  have hb : h < b := by rw [List.length_append] at ad;have := upper.1;omega
  let F := faceRow l a h b (b+1)
  let P := prepareColumns l o B i
  let N := [rowNode l h b]
  let p := o.c+B.length+1
  let r := excessRibbon l o B i p
  let C := slotColumns o.c B.length
  have deckEq : o=Site.up (excessDeck X hTop hb) := rfl
  let x : Mark := ⟨l,a,X.earlier _ (by simp [faces])⟩
  have av : View anchorMarked x rootStackWorld X := StackMark.root_mark_view rfl ⟨H,faces⟩
  have fresh : AnchorRich o [F] :=
    anchor_rich_from_projected_face root_stack_per x av
      (i:=h) (j:=b) (k:=b+1) hTop hb (by omega)
  have seed : rooted C.length o C ([F]++P) := by
    rw [slotColumns_len]
    exact prepared_columns (H:=[]) sh fresh
  obtain ⟨_,_,A0,D,eA,atI,left,action,edge⟩ := y
  subst A
  have atEnd : i+D.length=h := by rw [List.length_append] at atH;omega
  have startProof : rooted X.aims.length l X.aims (A0++D) := by
    change rooted (B.length+1) l (i::B) (A0++D)
    exact ⟨(rooted_order w).2.2 i (by simp),
      (List.pairwise_cons.mp ((List.pairwise_cons.mp (rooted_order w).2.1).2)).1,
      A0,D,rfl,atI,left,action,edge⟩
  have certified : rooted (B.length+2) l (h::i::B) (A0++D++T) := w
  have locH : h+T.length=b := by rw [List.length_append] at ad;omega
  change Ready l ((A0++D++T)++(N++([F]++(P++[r]))))
  apply ready_step
  intro V _ pin valid stable
  let U := V++(A0++D++T)++N
  let K := [F]++P
  let Z := U++K
  have vz : Valid (Z++[r]) := by simpa only [Z,U,K,List.append_assoc] using valid
  have sz : Stable (Z++[r]) := by simpa only [Z,U,K,List.append_assoc] using stable
  have pU : U.length+1=o.c := by
    change U.length+1=b+1
    simp only [U,N,List.length_append,List.length_singleton]
    omega
  have fit : Z.length+1=p := by
    simp only [Z,K,p,List.length_append,List.length_singleton,prepareColumns_len,P]
    omega
  have pold : V++(A0++D++T)<+:Z :=
    (List.prefix_append _ N).trans (List.prefix_append ..)
  have Csz : C.length=B.length := slotColumns_len _ _
  let g := CapMap r
  have ln : (columnNames l B).length=(columnNames o C).length := by simp [columnNames,Csz]
  have layout : r=columns (columnNames l B) (columnNames o C) i [] p := rfl
  have col := columns_image _ _ _ _ _ ln (layout ▸ (rowAt_last vz).increasing)
  change (columnNames l B).map g=columnNames o C at col
  obtain ⟨fh,fb,fc,phi⟩ := columnNames_image col
  have hdEq : hd r=l.h := by rw [layout,columns_head _ _ _ _ _ (by simp [columnNames])];rfl
  have rLo : cutLo r=i := by rw [layout,columns_cutLo _ _ _ _ _ ln]
  have rHi : cutHi r=h := by rw [layout,columns_cutHi _ _ _ _ _ ln (by simp [columnNames])];rfl
  have tg := table_tail (rowAt_last vz)
  rw [rLo] at tg
  have fixed : ∀ u,u < l.h → g u=u := by
    intro u m
    change CapMap r u=u
    rw [CapMap,if_pos (hdEq.symm ▸ m)]
  have proj : View arena l (excessDeck X hTop hb).M.world (excessDeck X hTop hb).x :=
    (root_stack_forget X).trans (visit_view root_stack_per X [])
  have prior : ∀ g : ℕ→ℕ,(∀ u,u < l.h → g u=u) → Prior l o g :=
    fun z zFix => prior_substitution (f:=id) (s:=z) (Across.fixed l (fun _ _=>rfl)) proj zFix
  obtain ⟨D',written,br,_⟩ := rooted_column_replay (H:=[]) certified seed pold pin pU Csz.symm
    (by rfl : h=([] : Row).headD o.h) r layout vz (stable_prefix vz sz (List.prefix_append ..)) prior
  have donor : V++A0++D<+:Z := by
    rw [List.append_assoc]
    exact ((List.prefix_append_right_inj _).mpr (List.prefix_append (A0++D) T)).trans pold
  have exactD := (grabbed donor (by rw [rLo,List.length_append];omega)
    (by rw [rHi,List.length_append];omega)).symm.trans written
  rw [←exactD] at br
  have live := excess_block sh faces hTop hb action fixed fh fb (show g l.c=b+1 from fc) phi
    (show g i=b+1+B.length+1 from tg.1.trans fit) tg.2
  have finish := (rooted_usable X.aims.length).rich ((rooted_usable X.aims.length).close
    (root_stack_child (X:=X) upper live locH) atH startProof)
  refine ⟨fun _=>Z++tr g D,by simpa only [Z,U,K,List.append_assoc] using br,fun _=>?_⟩
  refine ⟨A0++D++(T++(N++([F]++(P++tr g D)))),?_,finish⟩
  simp only [Z,U,K,List.append_assoc]

#print axioms excess_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
