import LogicUnity.CrossRepo.WideHeadTailNames
import LogicUnity.CrossRepo.RawValidCallOrder

/-! A head body retains its actual rows across outer copies.
The old histories remain in the immutable prefix. The new
body is an affine image of the old one, not a fresh premise. -/
namespace LogicUnity.CrossRepo.WideOuterHeadBody

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadPhase
open LogicUnity.CrossRepo.WideHeadRowTrace WideNativeEmptyLead
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy

structure Body (h d : ℕ) where
  pre : Pat
  block : Pat
  H : Head
  addr : pre.length+1=H.a
  nonempty : 0<block.length
  valid : Valid (pre++block)
  stable : Stable (pre++block)
  first : RowTrace (pre++block) H.s H.t d
  lead : LeadTrace (pre++block) H.g H.l H.p h

def Body.prefix {h d : ℕ} (C : Body h d) : Pat := C.pre++C.block
def Body.state {h d : ℕ} (C : Body h d) (w : List Symbol) : Pat := gate C.H C.prefix w

theorem Body.limit {h d : ℕ} (C : Body h d) (w : List Symbol) : case (C.state w)=.limit := by
  have init : base<+:(C.prefix++C.H.tape (C.prefix.length+1) w) :=
    C.valid.starts.trans (List.prefix_append ..)
  obtain ⟨D,e⟩ := init
  have pos : C.H.a≠0 := by have := C.H.old; omega
  unfold Body.state gate
  rw [←e,case_node]
  simp [pos]

/-- Every suitable row in the retained outer archive is itself a
translated body row. Stem and capsule decoration adds none. -/
def Body.archiveSuitable {h d : ℕ} (C D : Body h d) : Prop :=
  ∀ r∈D.pre.drop C.pre.length,suitable r.1=true→
    ∃ s∈C.block,∃ e,r=mapRow (sh C.H.a e) s

def Body.named {h d : ℕ} (C : Body h d) (x : ℕ) : Prop :=
  C.H.named x ∨ ∃ row∈C.block,x∈row.1

def Body.archiveNames {h d : ℕ} (C D : Body h d) : Prop :=
  ∀ r∈D.pre.drop C.pre.length,∀ x∈r.1,C.named x

theorem Body.shift_named {h d : ℕ} (C : Body h d) {x : ℕ} (known : C.named x) (e : ℕ) :
    C.named (sh C.H.a e x) := by
  by_cases old : x<C.H.a
  · simpa only [sh,if_pos old] using known
  · exact .inl (.inr (by simp only [sh,if_neg old]; omega))

def Body.reads {h d : ℕ} (C D : Body h d) : Prop :=
  ∃ e,D.H=C.H.shift e ∧ D.block=C.block.map (mapRow (sh C.H.a e)) ∧
    C.pre<+:D.pre ∧ C.archiveSuitable D ∧ C.archiveNames D

theorem map_shift_twice (a e u : ℕ) (r : Row×ℕ) :
    mapRow (sh (a+e) u) (mapRow (sh a e) r)=mapRow (sh a (e+u)) r := by
  rcases r with ⟨s,l⟩
  simp only [mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  change sh (a+e) u (sh a e x)=sh a (e+u) x
  by_cases z : x<a
  · simp [sh,z,show x<a+e by omega]
  · simp [sh,z,show ¬x+e<a+e by omega,Nat.add_assoc]

theorem Body.reads_rfl {h d : ℕ} (C : Body h d) : C.reads C := by
  refine ⟨0,(Head.shift_zero C.H).symm,?_,List.prefix_rfl,?_,?_⟩
  · have e : sh C.H.a 0=id := by funext x; simp [sh]
    have e' : mapRow (sh C.H.a 0)=id := by
      funext r
      rcases r with ⟨s,t⟩
      simp [e,mapRow]
    simp [e']
  · simp [Body.archiveSuitable]
  · simp [Body.archiveNames]

theorem Body.reads_trans {h d : ℕ} {C D F : Body h d} (cd : C.reads D) (df : D.reads F) :
    C.reads F := by
  obtain ⟨e,a,b,p,cp,cNames⟩ := cd
  obtain ⟨u,c,f,q,dq,dNames⟩ := df
  refine ⟨e+u,by rw [c,a,Head.shift_add],?_,p.trans q,?_,?_⟩
  · rw [f,b,a,List.map_map]
    apply List.map_congr_left
    intro r _
    exact map_shift_twice C.H.a e u r
  · obtain ⟨V,hv⟩ := p
    obtain ⟨W,hw⟩ := q
    have chain : F.pre.drop C.pre.length=V++W := by
      rw [←hw,←hv,List.append_assoc,List.drop_left]
    have left : D.pre.drop C.pre.length=V := by rw [←hv,List.drop_left]
    have right : F.pre.drop D.pre.length=W := by rw [←hw,List.drop_left]
    intro r hr fit
    rw [chain] at hr
    rcases List.mem_append.mp hr with old|new
    · exact cp r (left.symm ▸ old) fit
    · obtain ⟨t,ht,d,rfl⟩ := dq r (right.symm ▸ new) fit
      rw [b] at ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      refine ⟨s,hs,e+d,?_⟩
      rw [a]
      exact map_shift_twice C.H.a e d s

  · have names (x : ℕ) (hx : D.named x) : C.named x := by
      rcases hx with fixed|⟨r,hr,xr⟩
      · left
        rw [a] at fixed
        rcases fixed with old|fresh
        · exact .inl old
        · exact .inr (by change C.H.a+e≤x at fresh; omega)
      · rw [b] at hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp xr
        exact C.shift_named (.inr ⟨s,hs,hz⟩) e
    obtain ⟨V,hv⟩ := p
    obtain ⟨W,hw⟩ := q
    have chain : F.pre.drop C.pre.length=V++W := by rw [←hw,←hv,List.append_assoc,List.drop_left]
    have left : D.pre.drop C.pre.length=V := by rw [←hv,List.drop_left]
    have right : F.pre.drop D.pre.length=W := by rw [←hw,List.drop_left]
    intro r hr x hx
    rw [chain] at hr
    rcases List.mem_append.mp hr with old|new
    · exact cNames r (left.symm ▸ old) x hx
    · exact names x (dNames r (right.symm ▸ new) x hx)

theorem archive_blocks_names {h d : ℕ} (C : Body h d) (T : Pat)
    (named : C.H.names T) (pos : 0<(C.block++T).length)
    (bd : ∀ r∈C.block++T,∀ x∈r.1,x≤C.H.a+(C.block++T).length) :
    ∀ m r,r∈(suffixLayout C.H.a (C.block++T) pos bd).blocks C.H.a m→
      ∀ x∈r.1,C.named x := by
  intro m
  induction m with
  | zero => simp [Layout.blocks]
  | succ m ih =>
    intro r hr x hx
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old x hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hs with body|tape
      · exact C.shift_named (.inr ⟨s,body,hy⟩) _
      · exact C.shift_named (.inl (named s tape y hy)) _

/-- Copying a body with any even decoration cannot introduce
another suitable row in its stored replicas. -/
theorem archive_blocks {h d : ℕ} (C : Body h d) (T : Pat)
    (even : ∀ r∈T,suitable r.1=false) (pos : 0<(C.block++T).length)
    (bd : ∀ r∈C.block++T,∀ x∈r.1,x≤C.H.a+(C.block++T).length) :
    ∀ m r,r∈(suffixLayout C.H.a (C.block++T) pos bd).blocks C.H.a m→suitable r.1=true→
      ∃ s∈C.block,∃ e,r=mapRow (sh C.H.a e) s := by
  intro m
  induction m with
  | zero => simp [Layout.blocks]
  | succ m ih =>
    intro r hr fit
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old fit
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
      rcases List.mem_append.mp hs with body|tape
      · exact ⟨s,body,_,rfl⟩
      · have no := even s tape
        have yes : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using fit
        rw [no] at yes
        contradiction

theorem row_bound {P : Pat} (v : Valid P) (r : Row×ℕ) (hr : r∈P) (x : ℕ) (hx : x∈r.1) :
    x≤P.length+1 := by
  obtain ⟨i,idx,eq⟩ := List.getElem_of_mem hr
  have row := v.rows i idx
  rw [eq] at row
  have b := row.entry_le hx
  omega

theorem copy_width {P B : Pat} {a : ℕ} (addr : P.length+1=a) (v : Valid (P++B)) :
    ∀ r∈B,∀ x∈r.1,x≤a+B.length := by
  intro r hr x hx
  have b := row_bound v r (List.mem_append_right _ hr) x hx
  simpa only [List.length_append,←addr,add_right_comm] using b

theorem layout_first {a : ℕ} {W : Pat} {p : 0<W.length} {bd} :
    (suffixLayout a W p bd).atRow a=W := by
  have eq : sh a 0=id := by funext x; simp [sh]
  have e : mapRow (sh a 0)=id := by
    funext r
    rcases r with ⟨s,t⟩
    simp [mapRow,eq]
  simp [suffixLayout,e]

theorem first_block_prefix {a : ℕ} {W : Pat} {p : 0<W.length} {bd} (k : ℕ) :
    W<+:(suffixLayout a W p bd).blocks a (k+1) := by
  induction k with
  | zero => simp only [Layout.blocks,Nat.mul_zero,Nat.add_zero,layout_first,List.nil_append]; exact List.prefix_rfl
  | succ k ih =>
    rw [Layout.blocks]
    exact ih.trans (List.prefix_append ..)

theorem stable_blocks {U W : Pat} {a : ℕ} (addr : U.length+1=a) (p : 0<W.length) (bd)
    (v : Valid (U++W)) (s : Stable (U++W)) (k : ℕ) :
    Stable (U++(suffixLayout a W p bd).blocks a (k+1)) := by
  let F := suffixLayout a W p bd
  induction k with
  | zero => simpa only [Layout.blocks,Nat.mul_zero,Nat.add_zero,layout_first,List.nil_append] using s
  | succ k ih =>
    let Q := U++F.blocks a (k+1)
    have q := stable_after_copy v s (List.prefix_append U (F.blocks a (k+1))) ih
    have eq : Q.length-U.length=F.width*(k+1) := by
      dsimp only [Q]
      rw [List.length_append,Nat.add_sub_cancel_left,F.blocks_len (show F.floor≤a from le_rfl)]
    change Stable (U++F.blocks a (k+1+1))
    rw [Layout.blocks,←List.append_assoc]
    change Stable (Q++W.map (mapRow (sh a (a+F.width*(k+1)-a))))
    rw [Nat.add_sub_cancel_left]
    change Stable (Q++W.map (mapRow (sh (U.length+1) (Q.length-U.length)))) at q
    rwa [addr,eq] at q

theorem outer_open {h d : ℕ} (C : Body h d) (w : List Symbol) (good : Valid (C.state w)) (m : ℕ) :
    ∃ D : Body h d,C.reads D ∧
      E (C.state w) (m+1)=some (D.prefix++D.H.tape (D.prefix.length+1) w) := by
  let U := C.pre
  let a := C.H.a
  let T := C.H.tape (C.prefix.length+1) w
  let W := C.block++T
  have v : Valid (U++W) := by
    apply good.prefix
    · exact C.valid.starts.trans (by simp only [W,←List.append_assoc]; exact List.prefix_append ..)
    · change U++(C.block++T)<+:(C.prefix++T)++[_]
      rw [←List.append_assoc]
      exact List.prefix_append ..
  have s : Stable (U++W) := by
    rw [←List.append_assoc]
    exact tape_stable C.stable C.H (C.prefix.length+1) w
  have pos : 0<W.length := by
    have := C.nonempty
    simp only [W,List.length_append]
    omega
  let bd := copy_width C.addr v
  let F := suffixLayout a W pos bd
  let b := WideNativePortWarmLanding.copies m
  let Q := U++F.blocks a b
  let e := F.width*b
  have bp : 0<b := by
    unfold b WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have be : b+1=2^(m+1) := by
    unfold b WideNativePortWarmLanding.copies
    have := Nat.two_pow_pos (m+1)
    omega
  have hit : E ((U++W)++[nodeRow a (C.prefix.length+width w+1)]) (m+1)=
      some (U++F.blocks a (2^(m+1))) := E_suffix C.addr (by have := C.H.old; omega) pos bd
        (C.prefix.length+width w+1) (m+1)
  have stateEq : C.state w=((U++W)++[nodeRow a (C.prefix.length+width w+1)]) := by
    unfold Body.state gate
    simp only [Body.prefix,U,W,T,a,List.append_assoc]
  rw [←stateEq,←be,Layout.blocks] at hit
  have hit' : E (C.state w) (m+1)=some (Q++W.map (mapRow (sh a e))) := by
    apply hit.trans
    congr 1
    rw [←List.append_assoc]
    change Q++W.map (mapRow (sh a (a+e-a)))=Q++W.map (mapRow (sh a e))
    rw [Nat.add_sub_cancel_left]
  have qlen : Q.length=U.length+e := by
    dsimp only [Q]
    rw [List.length_append,F.blocks_len (show F.floor≤a from le_rfl)]
  have qu : U<+:Q := List.prefix_append ..
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have keepW : W<+:F.blocks a b := by rw [eq]; exact first_block_prefix k
  have keep : C.prefix<+:Q := by
    obtain ⟨L,Lq⟩ := keepW
    change W++L=F.blocks a b at Lq
    refine ⟨T++L,?_⟩
    change (U++C.block)++(T++L)=U++F.blocks a b
    rw [←Lq]
    simp [W,List.append_assoc]
  have qst : Stable Q := by
    change Stable (U++F.blocks a b)
    rw [eq]
    exact stable_blocks C.addr pos bd v s k
  have span : Valid (Q++W.map (mapRow (sh a e))) := by
    obtain ⟨A,ea,va⟩ := limit_E_total good (C.limit w) (m+1)
    exact (Option.some.inj (ea.symm.trans hit')) ▸ va
  let B := C.block.map (mapRow (sh a e))
  have bodyIn : Q++B<+:(Q++W.map (mapRow (sh a e))) := by
    rw [show W=C.block++T from rfl,List.map_append,←List.append_assoc]
    exact List.prefix_append ..
  have bodyValid := span.prefix ((C.valid.starts.trans keep).trans (List.prefix_append Q B)) bodyIn
  have bodyStable := stable_after_copy C.valid C.stable qu qst
  have cut : Q.length-U.length=e := by omega
  change Stable (Q++C.block.map (mapRow (sh (U.length+1) (Q.length-U.length)))) at bodyStable
  rw [C.addr,cut] at bodyStable
  let D : Body h d := ⟨Q,B,C.H.shift e,by have eqA : U.length+1=a := C.addr; change Q.length+1=a+e; omega,
    by simpa [B] using C.nonempty,bodyValid,bodyStable,
    C.first.extend (keep.trans (List.prefix_append Q B)),C.lead.extend (keep.trans (List.prefix_append Q B))⟩
  have archive : C.archiveSuitable D := by
    intro r hr fit
    change r∈(C.pre++F.blocks a b).drop C.pre.length at hr
    rw [List.drop_left] at hr
    exact archive_blocks C T (tape_even C.H _ w) pos bd b r hr fit
  have named : C.archiveNames D := by
    intro r hr x hx
    change r∈(C.pre++F.blocks a b).drop C.pre.length at hr
    rw [List.drop_left] at hr
    have start : C.H.a≤C.prefix.length+1 := by rw [←C.addr]; simp [Body.prefix]
    exact archive_blocks_names C T (C.H.tape_named start w) pos bd b r hr x hx
  refine ⟨D,⟨e,rfl,rfl,qu,archive,named⟩,?_⟩
  have eqLen : D.prefix.length+1=C.prefix.length+1+e := by
    simp only [Body.prefix,D,List.length_append,B,List.length_map,qlen]
    change U.length+e+C.block.length+1=U.length+C.block.length+1+e
    omega
  rw [show W=C.block++T from rfl,List.map_append,←List.append_assoc] at hit'
  change E (C.state w) (m+1)=some (D.prefix++T.map (mapRow (sh a e))) at hit'
  rw [tape_shift C.H (by have := C.addr; unfold Body.prefix; simp only [List.length_append]; omega),←eqLen] at hit'
  exact hit'

end LogicUnity.CrossRepo.WideOuterHeadBody
