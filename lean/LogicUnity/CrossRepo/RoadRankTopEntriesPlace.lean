import LogicUnity.CrossRepo.RoadRankLinkFrameStart
/-!
# Places that also keep the history up to the root block

`LinkFrame.Loc` is a nested site d (names h, b₀, c) with a base b, c or an aim above it. `Tip` adds the address i > b of the root block. Its histories contain the history up to i,
and if b is an aim, the row at address b has an entry q with c ≤ q < b.

* `face_no_copy`: if b is an aim, the row (h,b₀,b,i,a,k,n,n+1)/4 has no copy: its call only drops it.
* `tip_replay`: if b = c, its call writes the rows from b to i-1 again at the new site a, k, n, and these rows are sound there.
* `face_stem`: so this row may follow every block from k to n that aims at a. `chunk_block`: the row (h,b₀,b,a,n,n+1)/3 and any number of such rows after it are a block that aims at a.
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {f g : ℕ → ℕ} {L : List ℕ} {S T E U V W w : Pat} {i j k m n a : ℕ}

structure Tip extends Loc where
  tip : ℕ
  lt : base < tip

variable {x y z : Tip}

theorem Tip.order (x : Tip) : 2 < x.d.h ∧ x.d.h < x.d.b ∧ x.d.b < x.d.c ∧ x.d.c ≤ x.base ∧ x.base < x.tip :=
  ⟨(x.d.M.high _).trans_lt x.d.hh,x.d.hb,x.d.bc,x.le,x.lt⟩

/-- The history is present up to `tip`; if the base is an aim, the row there has an entry between c and the base. -/
def Tip.real (x : Tip) (V : Pat) : Prop :=
  x.toLoc.real V ∧ (∃ U A, Site.real (.up x.d) U ∧ U.length+1 = x.d.c ∧ x.d.c+A.length = x.tip ∧ AnchorRich (.up x.d) A ∧ U++A <+: V) ∧
    (x.d.c < x.base → ∃ r, V[x.base-1]? = some r ∧ ∃ q ∈ r.1, x.d.c ≤ q ∧ q < x.base)

structure Tip.Mor (x y : Tip) (f : ℕ → ℕ) : Prop where
  loc : Loc.Mor x.toLoc y.toLoc f
  tip : f x.tip = y.tip

def tipWorld : World where
  Ctx := Tip
  top := Tip.tip
  real := Tip.real
  mor := Tip.Mor
  high x := by have := x.order; omega
  fix := by
    intro x f a
    have := x.order
    exact ⟨.fixed _ fun u h => a u (by omega),a _ le_rfl⟩
  comp := fun p q => ⟨p.loc.comp q.loc,by simp [p.tip,q.tip]⟩

theorem tip_per : Persistent tipWorld := by
  rintro x U V ⟨p,⟨Y,A,r,s,t,u,q⟩,c⟩ e
  refine ⟨loc_per _ _ _ p e,⟨Y,A,r,s,t,u,q.trans e⟩,fun h => ?_⟩
  obtain ⟨r,a,b⟩ := c h
  obtain ⟨W,rfl⟩ := e
  exact ⟨r,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a,b⟩

/-- A tip place contains the place without tip. -/
theorem tip_loc (x : Tip) : View locWorld x.toLoc tipWorld x := by
  refine ⟨fun l (y : Tip) => l = y.toLoc,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl; exact (show y.base < y.tip from y.lt).le
  · rintro _ _ _ rfl r; exact r.1
  · rintro _ _ z f rfl a; exact ⟨z.toLoc,(show Tip.Mor _ _ _ from a).loc,rfl⟩

/-- The new row, over the names of a place. -/
def face (x : Tip) (a k n : ℕ) : R := ([x.d.h,x.d.b,x.base,x.tip,a,k,n,n+1],4)

theorem face_map (r : Tip.Mor x y f) (t : Tail n f) : tr f [face x a k n] = [face y (f a) (f k) (f n)] := by
  simp [tr,face,mapRow,r.loc.h,r.loc.b,r.loc.base,r.tip,t.add]

/-- **If the base is an aim, the new row has no copy.** -/
theorem face_no_copy (x : Tip) (c : x.d.c < x.base) (ta : x.tip < a) (ak : a < k) (kn : k < n) {Z : Pat}
    (real : x.real Z) (v : Valid (Z ++ [face x a k n])) : copied (Z ++ [face x a k n]) = none := by
  have o := x.order
  by_contra cp
  have fits := fits_of_copy v (show 3 ≤ hd (face x a k n) by change 3 ≤ x.d.h; omega) cp
  obtain ⟨r,at',q,mem,cq,qb⟩ := real.2.2 c
  have lz := (List.getElem?_eq_some_iff.mp at').1
  have sp : r ∈ spanRows Z (face x a k n) := by
    have lo : cutLo (face x a k n) = x.base := rfl
    have hi : cutHi (face x a k n) = x.tip := rfl
    rw [spanRows,lo,hi]
    apply List.mem_of_getElem? (i := 0)
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_zero]
    exact at'
  obtain ⟨u,hu⟩ := fits r sp q mem
  have no : q ∉ (face x a k n).1 := by simp [face]; omega
  have e1 : fromEnd (face x a k n).1 ((face x a k n).2+1) = x.tip := rfl
  have e2 : fromEnd (face x a k n).1 ((face x a k n).2+2) = x.base := rfl
  have e3 : (face x a k n).1.headD 0 = x.d.h := rfl
  rw [apEntry,e1,e2,e3,if_neg (by omega),if_neg (by omega),if_pos qb,if_neg no] at hu
  exact absurd hu (by simp)

/-- **If the base is c, the rows from c to the tip are sound again at the site a, k, n.** -/
theorem tip_replay (x : Tip) {D A : Pat} (block : Block tipWorld x a k D) (cut : k+D.length = n) (rich : AnchorRich (.up x.d) A) (ta : x.tip < a) (ak : a < k) :
    Block tipWorld x a k (D ++ tr (substAt (.up x.d) a k n) A) := by
  have o := x.order
  have pos := block.1
  refine ⟨by simp; omega,fun z f mp => ?_⟩
  change Tip at z
  have rel : Tip.Mor x z f := mp.rel
  have fn : f n = f k+D.length := by rw [← cut,mp.toTail.add]
  let e : Deck := ⟨sample tip_per z,[],f a,f k,f n,mp.pos,mp.lt,by omega⟩
  have pr : Prior (.up x.d) (.up e) (f ∘ substAt (.up x.d) a k n) := by
    obtain ⟨u,s,t⟩ := prior_comp (prior_fix x.d (f := substAt (.up x.d) a k n) fun u h => if_pos h) rel.loc.prior
    exact ⟨u,s,t.trans ((loc_prior z.toLoc).trans ((tip_loc z).trans (visit_view tip_per z [])))⟩
  have sub (u : ℕ) : substAt (.up x.d) a k n u = if u < x.d.h then u else if u = x.d.b then k else if u < x.d.c then a else n+u-x.d.c := rfl
  have t := mp.toTail
  have up : ∀ u, x.d.c ≤ u → f (substAt (.up x.d) a k n u) = f n+(u-x.d.c) := by
    intro u h
    have e : substAt (.up x.d) a k n u = n+(u-x.d.c) := by rw [sub]; split_ifs <;> omega
    rw [e]; exact (t.after (by omega)).add _
  have p : AnchorSound (.up e) (tr (f ∘ substAt (.up x.d) a k n) A) := by
    refine rich (.up e) _ ⟨pr,?_,?_,?_⟩ ⟨?_,?_⟩
    · change f (substAt _ _ _ _ x.d.h) = f a; congr 1; rw [sub]; split_ifs <;> omega
    · change f (substAt _ _ _ _ x.d.b) = f k; congr 1; rw [sub]; split_ifs <;> omega
    · change f (substAt _ _ _ _ x.d.c) = f n; rw [up _ le_rfl]; omega
    · change x.d.c ≤ f (substAt _ _ _ _ x.d.c); rw [up _ le_rfl]; have := t.le; omega
    · intro u hu
      change x.d.c ≤ u at hu
      change f (substAt _ _ _ _ u) = u+(f (substAt _ _ _ _ x.d.c)-x.d.c)
      rw [up _ le_rfl,up _ hu]; have := t.le; omega
  rw [tr_add,tr_comp (D := A)]
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim ((block.2 z f mp).1 r) (p.safe r)
  apply reflect_red tip_per z
  exact p.ready _ (show f k+(tr f D).length = f n by rw [tr_len,fn]) ((visit_view tip_per z []).block (block.map mp))

/-- The new row may follow every block that aims at a. -/
theorem face_stem (x : Tip) (a k n : ℕ) : Stem tipWorld x a k n [face x a k n] := by
  refine ⟨by simp,fun y f ov D eq block => ?_⟩
  change Tip at y
  have rel : Tip.Mor x y f := ov.rel
  have ta : y.tip < f a := ov.pos
  have ak := ov.lt
  have kn := ov.bc
  have o := y.order
  rw [face_map rel ov.toTail]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with u | u
    · exact (block.get ta ak).1 r u
    obtain rfl := List.mem_singleton.mp u
    simp [face,suitable]; omega
  apply Red.step
  intro V ctx sz v s
  rw [← List.append_assoc] at v s
  have size : 2 ≤ (V++D).length := by rw [List.length_append]; omega
  by_cases cp : copied (V++D++[face y (f a) (f k) (f n)]) = none
  · have ca : Raw.case (V++D++[face y (f a) (f k) (f n)]) = .del := by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton]; omega),if_pos cp]
    have e : StepR rawStep (V++D) (V++D++[face y (f a) (f k) (f n)]) := ⟨0,by rw [rawStep,ca]; simp⟩
    apply single (fun _ => V++D) _ (fun _ => ⟨_,rfl,block⟩)
    rw [← List.append_assoc]
    refine ⟨fun _ => .single e,?_⟩
    rw [forall_const]
    refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
    rintro ⟨α,b⟩
    exact ⟨α,.del ca (by simpa using b)⟩
  have ctx' : Tip.real y (V++D) := tip_per y _ _ ctx (List.prefix_append ..)
  have bc : y.base = y.d.c := by
    by_contra h
    exact cp (face_no_copy y (by omega) ta ak kn ctx' v)
  obtain ⟨_,⟨U,A,_,ad,len,q,p⟩,_⟩ := ctx
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) size) (List.prefix_append ..)
  have row : face y (f a) (f k) (f n) = faceRow (.up y.d) y.tip (f a) (f k) (f n) := by rw [face,bc]; rfl
  rw [row] at v s cp ⊢
  have ca := can_move (rowAt_last v) (show 2 ≤ y.d.c by omega) w cp
  have db : Double (.up y.d) y.tip (f a) (f k) (f n) (faceRow (.up y.d) y.tip (f a) (f k) (f n)) := .inr ⟨ta,rfl⟩
  have ma := db.call_of_high (show y.d.c < y.tip by omega) ak kn q.get.high ad len (p.trans (List.prefix_append ..)) v s ca
  exact single _ ⟨fun _ => .single ⟨0,by erw [← List.append_assoc,rawStep,ca]; exact ma⟩,
    by rw [← List.append_assoc,forall_const]; exact transRank ca ma⟩ fun _ => ⟨_,List.append_assoc ..,tip_replay y block eq q ta ak⟩

/-- The new rows at addresses k+1, …, k+q. -/
def faces (x : Tip) (a k : ℕ) : ℕ → Pat
  | 0 => []
  | q+1 => faces x a k q ++ [face x a k (k+(q+1))]

/-- A row (h,b₀,b,a,k,k+1)/3 and q new rows after it. -/
def chunk (x : Tip) (a k q : ℕ) : Pat := node x.toLoc a k :: faces x a k q

theorem chunk_len (x : Tip) (a k q : ℕ) : (chunk x a k q).length = q+1 := by
  have : (faces x a k q).length = q := by induction q with
    | zero => rfl
    | succ q ih => simp [faces,ih]
  simp [chunk,this]

/-- **A chunk is a block that aims at a.** -/
theorem chunk_block (x : Tip) (a k q : ℕ) : Block tipWorld x a k (chunk x a k q) := by
  induction q with
  | zero => exact (tip_loc x).block (loc_node x.toLoc a k)
  | succ q ih => exact (face_stem x a k (k+(q+1))).get ih (by rw [chunk_len])

#print axioms face_no_copy
#print axioms chunk_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
