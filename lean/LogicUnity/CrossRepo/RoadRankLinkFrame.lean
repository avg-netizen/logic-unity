import LogicUnity.CrossRepo.RoadRankLinkFrameGrow
import LogicUnity.CrossRepo.RoadRankAboveStarts
/-!
# A frame for units "pair, then rows that aim at this pair"

Setting: the frames of `Lanes/AstraA7/Orbit*`. At a nested site (`Site.up`) with aims L and base b (the first aim, or the third name of the site if L = []), a root block at i is
followed by units. A unit at address a is the pair (b,i,a,a+1)/1 and then blocks that aim at a, for instance rows (h,b₀,b,a,n,n+1)/3.

* `Good x i k w`: after the root block at i, the rows `w` (from address k on) may follow every history, in every place to which site, base and i can be moved together.
* `good_pair`: a pair may be added.
* `Rep x i a T`: the unit T may be added after every good w. `rep_block`: a block that aims at a may be added to a unit.
* `loc_node`: the rows (h,b₀,b,a,n,n+1)/3 are such blocks. `rep_unit`, `good_units`: hence all lists of units are good at nested sites.
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RoadRank.LinkFrame (RowsFit raiseAt grow_tail)

variable {f g : ℕ → ℕ} {L : List ℕ} {S T E U V W w : Pat} {i j k m n a : ℕ}

/-! ## Places -/

/-- A nested site with a base: its third name or an aim above it. -/
structure Loc where
  d : Deck
  base : ℕ
  le : d.c ≤ base

variable {x y z : Loc}

theorem Loc.ord (x : Loc) : 2 ≤ x.d.h ∧ x.d.h < x.d.b ∧ x.d.b < x.d.c := ⟨((x.d.M.high _).trans_lt x.d.hh).le,x.d.hb,x.d.bc⟩

theorem prior_fix (d : Deck) (h : ∀ u, u < d.h → f u = u) : Prior (.up d) (.up d) f :=
  ⟨d.x,d.M.fix fun _ e => h _ (e.trans_lt d.hh),View.refl _ _⟩

theorem prior_comp {d e e' : Deck} (s : Prior (.up d) (.up e) f) (t : Prior (.up e) (.up e') g) : Prior (.up d) (.up e') (g ∘ f) := by
  obtain ⟨x,i,j⟩ := s
  obtain ⟨y,u,v⟩ := t
  obtain ⟨z,m,n⟩ := j.back (f := g) (y' := y) (show e.M.world.mor e.x y g from u)
  exact ⟨z,d.M.comp i m,n.trans v⟩

def Loc.real (x : Loc) (V : Pat) : Prop :=
  ∃ U A, Site.real (.up x.d) U ∧ U.length+1 = x.d.c ∧ x.d.c+A.length = x.base ∧ (x.d.c < x.base → AnchorRich (.up x.d) A) ∧ U++A <+: V

structure Loc.Mor (x y : Loc) (f : ℕ → ℕ) : Prop where
  prior : Prior (.up x.d) (.up y.d) f
  h : f x.d.h = y.d.h
  b : f x.d.b = y.d.b
  base : f x.base = y.base
  cut : x.d.c < x.base → f x.d.c = y.d.c ∧ y.d.c < y.base

theorem Loc.Mor.comp (p : Loc.Mor x y f) (q : Loc.Mor y z g) : Loc.Mor x z (g ∘ f) where
  prior := prior_comp p.prior q.prior
  h := by simp [p.h,q.h]
  b := by simp [p.b,q.b]
  base := by simp [p.base,q.base]
  cut := fun e => by obtain ⟨r,s⟩ := p.cut e; obtain ⟨t,u⟩ := q.cut s; exact ⟨by simp [r,t],u⟩

theorem Loc.Mor.fixed (x : Loc) (e : ∀ u, u < x.d.h ∨ u = x.d.h ∨ u = x.d.b ∨ u = x.d.c ∨ u = x.base → f u = u) : Loc.Mor x x f :=
  ⟨prior_fix _ fun u h => e u (.inl h),e _ (by simp),e _ (by simp),e _ (by simp),fun h => ⟨e _ (by simp),h⟩⟩

def locWorld : World where
  Ctx := Loc
  top := Loc.base
  real := Loc.real
  mor := Loc.Mor
  high x := by have := x.ord; have := x.le; omega
  fix := by
    intro x f a
    have := x.ord
    have := x.le
    exact .fixed x fun u h => a u (by omega)
  comp := Loc.Mor.comp

theorem loc_per : Persistent locWorld := by
  rintro x U V ⟨Y,A,r,s,t,u,p⟩ q
  exact ⟨Y,A,r,s,t,u,p.trans q⟩

theorem loc_prior (x : Loc) : View x.d.M.world x.d.x locWorld x := by
  let R : Index → Loc → Prop := fun u y => View x.d.M.world u y.d.M.world y.d.x
  refine ⟨R,⟨?_,?_,?_⟩,View.refl _ _⟩
  · intro u y e
    change Loc at y
    exact (View.size e).trans ((y.d.hh.trans (y.d.hb.trans y.d.bc)).le.trans y.le)
  · rintro u y P e ⟨U,A,⟨U0,D,r,_,_,_,p⟩,_,_,_,q⟩
    exact View.real e (y.d.M.per _ _ _ r ((List.prefix_append ..).trans (p.trans ((List.prefix_append ..).trans q))))
  · rintro u y z f e mv
    change Loc at y z
    obtain ⟨v,s,t⟩ := (show Loc.Mor y z f from mv).prior
    obtain ⟨r,i,j⟩ := View.back (y' := v) (f := f) e (show y.d.M.world.mor y.d.x v f from s)
    exact ⟨r,i,j.trans t⟩

/-! ## The history is written again at a new site -/

theorem loc_replay (x : Loc) {D A : Pat} (q : Block x.d.M.world x.d.x x.d.h x.d.b D) (cut : x.d.b+D.length = x.d.c) (rich : AnchorRich (.up x.d) A)
    (hi : x.base < k) (kn : k < n) : Block locWorld x k n (tr (action x.d.h x.d.b n k) (D++A)) := by
  have hb := x.d.hb
  have bc := x.d.bc
  have le := x.le
  have B0 := (loc_prior x).block (acted q x.d.hh hb (show x.d.b ≤ k by omega) kn)
  rw [tr_add]
  refine ⟨by simp; have := q.1; omega,fun z f a => ?_⟩
  change Loc at z
  have rel : Loc.Mor x z f := a.rel
  let e : Deck := ⟨sample loc_per z,[],f k,f n,f n+D.length,a.pos,a.lt,by have := q.1; omega⟩
  have lt := a.lt
  have pr : Prior (.up x.d) (.up e) (f ∘ action x.d.h x.d.b n k) := by
    obtain ⟨u,s,t⟩ := prior_comp (prior_fix x.d (f := action x.d.h x.d.b n k) fun u h => if_pos h) rel.prior
    exact ⟨u,s,t.trans ((loc_prior z).trans (visit_view loc_per z []))⟩
  have ha : action x.d.h x.d.b n k x.d.h = k := by simp [action,hb]
  have hbb : ∀ u, x.d.b ≤ u → action x.d.h x.d.b n k u = n+(u-x.d.b) := by
    intro u h; unfold action; split_ifs <;> omega
  have fn := a.toTail
  have p : AnchorSound (.up e) (tr (f ∘ action x.d.h x.d.b n k) A) := by
    refine rich (.up e) _ ⟨pr,?_,?_,?_⟩ ⟨?_,?_⟩
    · change f (action _ _ _ _ x.d.h) = f k; rw [ha]
    · change f (action _ _ _ _ x.d.b) = f n; rw [hbb _ le_rfl]; simp
    · change f (action _ _ _ _ x.d.c) = f n+D.length
      rw [hbb _ bc.le,fn.add]; omega
    · change x.d.c ≤ f (action _ _ _ _ x.d.c)
      rw [hbb _ bc.le,fn.add]; have := fn.le; omega
    · intro u hu
      change x.d.c ≤ u at hu
      change f (action _ _ _ _ u) = u+(f (action _ _ _ _ x.d.c)-x.d.c)
      rw [hbb _ bc.le,hbb _ (bc.le.trans hu),fn.add,fn.add]; have := fn.le; omega
  rw [tr_add,tr_comp (D := A)]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((B0.2 z f a).1 t) (p.safe t)
  apply reflect_red loc_per z
  exact p.ready _ (show f n+(tr f (tr _ D)).length = f n+D.length by simp) ((visit_view loc_per z []).block (B0.map a))

/-- The row (h,b₀,base,k,n,n+1)/3. -/
def node (x : Loc) (k n : ℕ) : R := ([x.d.h,x.d.b,x.base,k,n,n+1],3)

theorem node_map (r : Loc.Mor x y f) (t : Tail n f) : tr f [node x k n] = [node y (f k) (f n)] := by
  simp [tr,node,mapRow,r.h,r.b,r.base,t.add]

/-- Such a row is a block that aims at k. -/
theorem loc_node (x : Loc) (k n : ℕ) : Block locWorld x k n [node x k n] := by
  refine ⟨by simp,fun y f a => ?_⟩
  change Loc at y
  have rel : Loc.Mor x y f := a.rel
  have hi : y.base < f k := a.pos
  have lt := a.lt
  have o := y.ord
  have le := y.le
  rw [node_map rel a.toTail]
  refine ⟨by simp [Clear,node,suitable]; omega,?_⟩
  apply Red.step
  rintro V ⟨U,A,⟨U0,D,_,ad,eq,q,p⟩,uc,al,rich,pre⟩ _ v s
  have hU : U0++D = U := by
    apply p.eq_of_length
    rw [List.length_append]; change U0.length+1 = y.d.b at ad; change y.d.b+D.length = y.d.c at eq; omega
  subst hU
  by_cases c : y.d.c < y.base
  · have q' := rich c
    have cl : Clear y.d.h y.d.b (D++A) := fun r hr =>
      (List.mem_append.mp hr).elim ((q.get y.d.hh y.d.hb).1 r) (q'.get.safe r)
    have br := point_copy (i := f k) (j := f n) cl ((y.d.M.high _).trans_lt y.d.hh) y.d.hb ad
      (show y.d.b+(D++A).length = y.base by rw [List.length_append]; change y.d.b+D.length = y.d.c at eq; omega) (by rw [← List.append_assoc]; exact pre) v s
    exact single _ br fun _ => ⟨_,rfl,loc_replay y q eq q' hi lt⟩
  · have e : y.base = y.d.c := by omega
    have br := point_copy (i := f k) (j := f n) (q.get y.d.hh y.d.hb).1 ((y.d.M.high _).trans_lt y.d.hh) y.d.hb ad (show y.d.b+D.length = y.base by rw [e]; exact eq)
      ((List.prefix_append ..).trans pre) v s
    exact single _ br fun _ => ⟨_,rfl,(loc_prior y).block (acted q y.d.hh y.d.hb (by omega) lt)⟩

/-! ## Rows after a root block -/

/-- The root block at i over the aims L. -/
abbrev rootAt (d : Deck) (L : List ℕ) (i : ℕ) : Pat := proposedStage (.up d) L i 0

theorem rootAt_len (d : Deck) (L : List ℕ) (i : ℕ) : (rootAt d L i).length = L.length+1 := by simp [proposedStage]

/-- The rows w, from address k on, may stand after every root block to which base, i and k can be moved. -/
def Good (x : Loc) (i k : ℕ) (w : Pat) : Prop :=
  ∀ (y : Loc) (L : List ℕ) (f : ℕ → ℕ), y.base = L.headD y.d.c → y.base < f i → Loc.Mor x y f → Tail k f → f k = f i+(L.length+1) →
    RowsFit y.base (f i) (f k) (tr f w) ∧ Allows (rooted L.length) (.up y.d) L (f i) (rootAt y.d L (f i) ++ tr f w)

theorem Good.map (q : Good x i k w) (r : Loc.Mor x y f) (t : Tail k f) : Good y (f i) (f k) (tr f w) := by
  intro z L g b lt m u at'
  have := q z L (g ∘ f) b lt (r.comp m) (t.comp u) at'
  rwa [← tr_comp] at this

theorem Good.here (q : Good x i k w) (b : x.base = L.headD x.d.c) (lt : x.base < i) (at' : k = i+(L.length+1)) :
    RowsFit x.base i k w ∧ Allows (rooted L.length) (.up x.d) L i (rootAt x.d L i ++ w) := by
  have := q x L id b lt (.fixed x fun _ _ => rfl) ⟨le_rfl,by simp⟩ at'
  simpa using this

theorem base_of_rooted {d : Deck} (r : rooted n (.up d) L S) : d.c ≤ L.headD d.c ∧ (d.c < L.headD d.c ∨ L = []) := by
  cases L with
  | nil => exact ⟨le_rfl,.inr rfl⟩
  | cons a L => have : d.c < a := (rooted_order r).2.2 a (by simp); exact ⟨this.le,.inl this⟩

/-- It suffices to test one history at a time. -/
theorem good_intro (h : ∀ (y : Loc) (L : List ℕ) (f : ℕ → ℕ), y.base = L.headD y.d.c → y.base < f i → Loc.Mor x y f → Tail k f → f k = f i+(L.length+1) →
    RowsFit y.base (f i) (f k) (tr f w) ∧ ∀ S : Pat, rooted L.length (.up y.d) L S → y.d.c+S.length = f i →
      AnchorSound (.up y.d) (S ++ (rootAt y.d L (f i) ++ tr f w))) : Good x i k w := by
  intro y L f b lt m t at'
  refine ⟨(h y L f b lt m t at').1,by simp [proposedStage],fun o g a u low lows S ad r => ?_⟩
  cases o with
  | start => exact False.elim a.prev
  | up e =>
    obtain ⟨le,cs⟩ := base_of_rooted r
    let z : Loc := ⟨e,(L.map g).headD e.c,le⟩
    have hb : g y.base = z.base := by rw [b]; exact (headD_relocate a L).symm
    have mz : Loc.Mor y z g := by
      refine ⟨a.prev,a.h,a.b,hb,fun c => ⟨a.c,?_⟩⟩
      rcases cs with c' | c'
      · exact c'
      · rw [List.map_eq_nil_iff] at c'; subst c'; exact absurd b.le (not_le.mpr c)
    have ltz : z.base < g (f i) := by
      change (L.map g).headD e.c < _
      cases L with
      | nil => exact low
      | cons v L => exact lows v (by simp)
    have tk : Tail (f k) g := u.after (by omega)
    have res := (h z (L.map g) (g ∘ f) rfl ltz (m.comp mz) (t.comp tk)
      (by simp only [Function.comp_apply,at',List.length_map]; exact u.add _)).2 S (by rw [List.length_map]; exact r) ad
    rw [tr_add,rootAt,proposedStage_map a u,tr_comp]
    exact res

theorem good_nil (x : Loc) (i k : ℕ) : Good x i k [] := by
  intro y L f _ _ _ _ _
  have e : tr f ([] : Pat) = [] := rfl
  rw [e,List.append_nil]
  exact ⟨fun r h => (List.not_mem_nil h).elim,zero_native_frame (.up y.d) L (f i)⟩

/-! ## A pair -/

theorem raise_tail {b c k n : ℕ} (kc : c ≤ n) (bk : b ≤ k) (ck : c ≤ k) : Tail k (raiseAt b c k n) := by
  have e : ∀ u, k ≤ u → raiseAt b c k n u = u+(n-c)+1 := by intro u h; unfold raiseAt; split_ifs <;> omega
  exact ⟨by rw [e _ le_rfl]; omega,fun u h => by rw [e _ h,e _ le_rfl]; omega⟩

theorem good_pair (q : Good x i k w) (a : k+w.length = n) : Good x i k (w ++ [Stages.pair x.base i n]) := by
  apply good_intro
  intro y L f b lt m t at'
  obtain ⟨ft,al⟩ := q y L f b lt m t at'
  have fn : f n = f k+(tr f w).length := by rw [← a,t.add,tr_len]
  have tn : Tail n f := t.after (by omega)
  have pm : tr f [Stages.pair x.base i n] = [Stages.pair y.base (f i) (f n)] := by simp [tr,Stages.pair,mapRow,m.base,tn.add]
  rw [tr_add,pm]
  refine ⟨ft.append ?_,fun S r ad => ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Stages.pair]; omega,by simp [Stages.pair,suitable]⟩
  set b' := y.base with hb'
  set i' := f i with hi'
  set n' := f n with hn'
  set w' := tr f w with hw'
  have o := y.ord
  have le := y.le
  have R := (rooted_usable _).rich ((rooted_usable _).close al ad r)
  have hs := R.get
  have low : ∀ v ∈ L, v < i' := by
    intro v hv
    have := (rooted_order r).2.1
    cases L with
    | nil => simp at hv
    | cons p L =>
      rw [List.headD_cons] at b
      rcases List.mem_cons.mp hv with rfl | h
      · omega
      · have := (List.pairwise_cons.mp this).1 v h; omega
  rw [show S ++ (rootAt y.d L i' ++ (w' ++ [Stages.pair b' i' n'])) = S ++ (rootAt y.d L i' ++ w') ++ [Stages.pair b' i' n'] by simp only [List.append_assoc]]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hs.safe _ hr
    obtain rfl := List.mem_singleton.mp hr
    change (∀ v ∈ (Stages.pair b' i' n').1, v ≤ y.d.h ∨ y.d.b ≤ v) ∧ _
    simp [Stages.pair,suitable]; omega
  · intro r hr su
    rcases List.mem_append.mp hr with hr | hr
    · exact hs.high _ hr su
    obtain rfl := List.mem_singleton.mp hr
    simp [Stages.pair,suitable] at su
  apply ready_step
  intro V _ loc valid stable
  change V.length+1 = y.d.c at loc
  have shape : rootAt y.d L i' = Stages.block (stageNames (.up y.d) L) b' i' L.length 0 := by rw [rootAt,proposedStage,b]; rfl
  have re : V ++ (S ++ (rootAt y.d L i' ++ w') ++ [Stages.pair b' i' n']) =
      (V++S) ++ Stages.block (stageNames (.up y.d) L) b' i' L.length 0 ++ w' ++ [Stages.pair b' i' n'] := by rw [shape]; simp only [List.append_assoc]
  rw [re] at valid stable ⊢
  have names : ∀ u ∈ stageNames (.up y.d) L, u < b' := by rw [b]; exact stageNames_low r
  obtain ⟨ca,ma⟩ := grow_tail (H := V++S) (W := w') (n := n') (by rw [List.length_append]; omega) (stageNames_len _ L) names lt (by omega)
    (by have e : i'+L.length+1 = f k := by omega
        rw [e]; exact ft) (by omega) valid (stable_prefix valid stable (List.prefix_append ..))
  let e := raiseAt b' i' (i'+L.length+1) n'
  let z : Loc := ⟨y.d,i',by omega⟩
  have ei : e i' = n' := by simp only [e,raiseAt]; split_ifs <;> omega
  have me : Loc.Mor y z e := by
    have fx : ∀ u, u < b' → e u = u := fun u h => if_pos h
    refine ⟨prior_fix _ fun u h => fx u (by omega),fx _ (by omega),fx _ (by omega),?_,fun c => ⟨fx _ c,by change y.d.c < i'; omega⟩⟩
    change e b' = i'
    simp only [e,raiseAt]; split_ifs <;> omega
  have te : Tail (f k) e := by
    have h : f k = i'+L.length+1 := by omega
    rw [h]; exact raise_tail (by omega) (by omega) (by omega)
  have nx := (q z (i'::L) (e ∘ f) rfl (by change i' < e i'; omega) (m.comp me) (t.comp te)
    (by change e (f k) = e i'+_
        rw [ei,at']; simp only [e,raiseAt,List.length_cons]; split_ifs <;> omega)).2
  rw [← tr_comp] at nx
  change Allows (rooted (L.length+1)) _ (i'::L) (e i') (proposedStage _ _ (e i') 0 ++ tr e w') at nx
  rw [ei] at nx
  have before : rooted (L.length+1) (.up y.d) (i'::L) (S ++ (rootAt y.d L i' ++ w')) :=
    ⟨by change y.d.c < i'; omega,low,S,_,rfl,ad,r,al,(block_root_head ..).append _⟩
  have after := (rooted_usable _).rich ((rooted_usable _).close nx
    (by rw [List.length_append,List.length_append,rootAt_len]; change y.d.c+_ = _; omega) before)
  have write : Stages.block (stageNames (.up y.d) L++[b']) i' n' (L.length+1) 0 = proposedStage (.up y.d) (i'::L) n' 0 := by
    simp only [proposedStage,stageNames_push,List.headD_cons,List.length_cons,b]; rfl
  rw [write] at ma
  refine ⟨_,⟨fun _ => .single ⟨0,by rw [rawStep,ca]; exact ma⟩,by rw [forall_const]; exact transRank ca ma⟩,fun _ => ⟨_,?_,after⟩⟩
  rw [← shape]
  simp only [List.append_assoc]
  rfl

/-! ## Units -/

/-- The unit T, at address a over the root block at i, may be added after every good list, in every place to which it can be moved. -/
def Rep (x : Loc) (i a : ℕ) (T : Pat) : Prop :=
  ∀ (y : Loc) (f : ℕ → ℕ), Loc.Mor x y f → Tail a f → y.base < f i → ∀ (k : ℕ) (w : Pat), f i < k → k+w.length = f a → Good y (f i) k w →
    Good y (f i) k (w ++ tr f T)

theorem Rep.map (q : Rep x i a T) (r : Loc.Mor x y f) (t : Tail a f) : Rep y (f i) (f a) (tr f T) := by
  intro z g m u lt k w ik e gw
  rw [tr_comp]
  exact q z (g ∘ f) (r.comp m) (t.comp u) lt k w ik e gw

theorem Rep.here (q : Rep x i a T) (lt : x.base < i) (ik : i < k) (e : k+w.length = a) (gw : Good x i k w) : Good x i k (w ++ T) := by
  have := q x id (.fixed x fun _ _ => rfl) ⟨le_rfl,by simp⟩ lt k w ik e gw
  simpa using this

theorem rep_pair (x : Loc) (i a : ℕ) : Rep x i a [Stages.pair x.base i a] := by
  intro y f m t lt k w ik e gw
  rw [show tr f [Stages.pair x.base i a] = [Stages.pair y.base (f i) (f a)] by simp [tr,Stages.pair,mapRow,m.base,t.add]]
  exact good_pair gw e

theorem Rep.slide (q : Rep x i a T) (lt : x.base < i) (ia : i < a) (d : ℕ) : Rep x i (a+d) (tr (sh a d) T) := by
  have le := x.le
  have o := x.ord
  have := q.map (y := x) (f := sh a d) (.fixed x fun u h => if_pos (by omega)) (Tail.shift a d)
  rwa [show sh a d i = i from if_pos ia,show sh a d a = a+d from if_neg (by omega)] at this

theorem Rep.copies (q : Rep x i a T) (lt : x.base < i) (ik : i < k) (e : k+w.length = a) (gw : Good x i k w) (m : ℕ) :
    Good x i k (w ++ RawTransientClosure.copies a T m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using gw
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact (q.slide lt (by omega) (T.length*m)).here lt ik (by rw [List.length_append,copies_len]; omega) ih

/-- The test on blocks that aim at the start a of a unit T. -/
def OnUnit : Check locWorld := fun (x : Loc) a n E =>
  ∀ (i k : ℕ) (w T : Pat) (L : List ℕ) (S : Pat), x.base < i → k = i+(L.length+1) → k+w.length = a → a+T.length = n → 0 < T.length → Rep x i a T → Good x i k w →
    x.base = L.headD x.d.c → rooted L.length (.up x.d) L S → x.d.c+S.length = i → Ready (.up x.d) (S ++ (rootAt x.d L i ++ (w ++ (T ++ E))))

/-- The entries of a block that can be moved. -/
theorem entries {A : Check locWorld} (u : Moves locWorld A x a n E) (hi : x.base < a) (lt : a < n) : ∀ r ∈ E, ∀ v ∈ r.1, v ≤ x.base ∨ v = a ∨ n ≤ v := by
  intro r hr v hv
  by_contra! bad
  let f := fun u => if u = v then n else if u < n then u else u+1
  have fa : f a = a := by simp [f,bad.2.1.symm,lt]
  have fup : ∀ u, n ≤ u → f u = u+1 := by intro u h; simp only [f]; split_ifs <;> omega
  have le := x.le
  have o := x.ord
  have mv : Map locWorld x x a n f := by
    refine ⟨⟨by rw [fup _ le_rfl]; omega,fun u h => by rw [fup _ h,fup _ le_rfl]; omega⟩,Loc.Mor.fixed x fun u h => ?_,by rw [fa]; exact hi,by rw [fa,fup _ le_rfl]; omega⟩
    simp only [f]; split_ifs <;> omega
  have c := ((u.2 x f mv).1 (mapRow f r) (List.mem_map_of_mem hr)).1 (f v) (List.mem_map_of_mem hv)
  rw [fa,fup _ le_rfl,show f v = n by simp [f]] at c
  omega

theorem loc_free (x : Loc) : ∀ u, x.d.h < u → u < x.d.b → 2 < u ∧ ∀ f : ℕ → ℕ, (∀ v, v ≠ u → f v = v) → locWorld.mor x x f := by
  intro u h b
  have o := x.ord
  have le := x.le
  exact ⟨by omega,fun f e => Loc.Mor.fixed x fun v h => e v (by omega)⟩

theorem rep_extend (q : Rep x i a T) (u : Moves locWorld OnUnit x a n E) (ad : a+T.length = n) (pos : 0 < T.length) : Rep x i a (T ++ E) := by
  intro y f m t lty k w ik e gw
  have g1 := q y f m t lty k w ik e gw
  rw [tr_add,← List.append_assoc]
  apply good_intro
  intro z L g b ltz mz tk at'
  have G1 := g1 z L g b ltz mz tk at'
  have ga : g (f a) = g k+w.length := by rw [← e,tk.add]
  have tz : Tail a (g ∘ f) := t.comp (tk.after (by omega))
  have tn : Tail n (g ∘ f) := tz.after (by omega)
  have gn : (g ∘ f) n = (g ∘ f) a+T.length := by rw [← ad,tz.add]
  have hi : z.base < (g ∘ f) a := by change _ < g (f a); omega
  have aln : (g ∘ f) a < (g ∘ f) n := by omega
  have r := u.map (show Map locWorld x z a n (g ∘ f) from ⟨tn,m.comp mz,hi,aln⟩)
  have cl := (r.get hi aln).1
  rw [tr_add (D := w ++ tr f T),tr_comp (D := E)]
  have ga' : (g ∘ f) a = g k+w.length := ga
  refine ⟨G1.1.append fun p hp => ⟨fun v hv => ?_,fun su => ?_⟩,fun S rs sz => ?_⟩
  · rcases entries r hi aln p hp v hv with h | h | h
    · exact .inl h
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
  · have := (cl p hp).2 su; omega
  have w0 := (G1.2.apply (S := S) (by change z.d.c < _; have := z.le; omega) (by
      intro v hv
      have := (rooted_order rs).2.1
      cases L with
      | nil => simp at hv
      | cons p L =>
        rw [List.headD_cons] at b
        rcases List.mem_cons.mp hv with rfl | h
        · omega
        · have := (List.pairwise_cons.mp this).1 v h; omega) sz rs)
  have o := z.ord
  have le := z.le
  have re : S ++ (rootAt z.d L (g (f i)) ++ (tr g (w ++ tr f T) ++ tr (g ∘ f) E)) = S ++ (rootAt z.d L (g (f i)) ++ tr g (w ++ tr f T)) ++ tr (g ∘ f) E := by
    simp only [List.append_assoc]
  rw [re]
  refine ⟨w0.anchor.append _,r.avoid hi aln w0.safe (by change z.d.b ≤ _; omega) (loc_free z),?_,?_⟩
  · intro p hp su
    rcases List.mem_append.mp hp with h | h
    · exact w0.high _ h su
    · have := (cl p h).2 su; change z.d.c ≤ _; omega
  have rd := (r.get hi aln).2 (g (f i)) (g k) (tr g w) (tr (g ∘ f) T) L S ltz at' (by rw [tr_len]; omega) (by rw [tr_len]; omega) (by simpa using pos)
    (q.map (m.comp mz) tz) (gw.map mz tk) b rs sz
  rw [tr_add,tr_comp (D := T)]
  simpa only [List.append_assoc] using rd

theorem rep_many (q : Rep x i a T) (u : Moves locWorld OnUnit x a n E) (ad : a+T.length = n) (pos : 0 < T.length) (lt : x.base < i) (ia : i < a) (m : ℕ) :
    Rep x i a (T ++ RawTransientClosure.copies n E m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact rep_extend ih (u.slide (lt.trans ia) (by omega) _) (by rw [List.length_append,copies_len]; omega) (by simp; omega)

theorem unit_rules : Rules locWorld OnUnit := by
  constructor
  · intro x a n i k w T L S lt kk ka an _ q gw b rs sz
    change Loc at x
    have le := x.le
    have o := x.ord
    apply ready_step
    intro V _ loc v _
    change V.length+1 = x.d.c at loc
    have re : V ++ (S ++ (rootAt x.d L i ++ (w ++ (T ++ [pt a n])))) = (V ++ (S ++ (rootAt x.d L i ++ w))) ++ (T ++ [pt a n]) := by simp only [List.append_assoc]
    rw [re] at v ⊢
    have br := read (D := T) (U := V ++ (S ++ (rootAt x.d L i ++ w))) (b := a) (i := n) (by omega)
      (by simp only [List.length_append,rootAt_len]; omega) v
    exact ⟨_,br,fun m => ⟨S ++ (rootAt x.d L i ++ (w ++ RawTransientClosure.copies a T (2^(m+1)))),by simp only [List.append_assoc],
      (rooted_usable _).rich ((rooted_usable _).close ((q.copies lt (by omega) ka gw _).here b lt kk).2 sz rs)⟩⟩
  intro x a n E e i k w T L S lt kk ka an pos q gw b rs sz
  change Loc at x
  have le := x.le
  have o := x.ord
  apply ready_step
  intro V ctx loc v s
  change V.length+1 = x.d.c at loc
  have re : V ++ (S ++ (rootAt x.d L i ++ (w ++ (T ++ E)))) = (V ++ (S ++ (rootAt x.d L i ++ (w ++ T)))) ++ E := by simp only [List.append_assoc]
  rw [re] at v s ⊢
  have rl : locWorld.real x (V ++ (S ++ (rootAt x.d L i ++ (w ++ T)))) := by
    cases L with
    | nil =>
      exact ⟨V,[],ctx,loc,by simpa using b.symm,fun h => absurd b.le (not_le.mpr h),by simp⟩
    | cons p L =>
      obtain ⟨_,A,pre,al,rich⟩ := rooted_source rs (List.mem_cons_self ..)
      rw [List.headD_cons] at b
      exact ⟨V,A,ctx,loc,by rw [b]; exact al,fun _ => rich,(List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))⟩
  obtain ⟨p,r,h⟩ := e _ rl (by simp only [List.length_append,rootAt_len]; omega) v s
  refine ⟨p,r,fun m => ?_⟩
  obtain ⟨F,c,eq,mv⟩ := h m
  exact ⟨S ++ (rootAt x.d L i ++ (w ++ (T ++ RawTransientClosure.copies n F (c+1)))),by rw [eq]; simp only [List.append_assoc],
    (rooted_usable _).rich ((rooted_usable _).close (((rep_many q mv an pos lt (by omega) (c+1)).here lt (by omega) ka gw).here b lt kk).2 sz rs)⟩

/-- A block that aims at the start of a unit may be added to it. -/
theorem rep_block (q : Rep x i a T) (u : Block locWorld x a n E) (ad : a+T.length = n) (pos : 0 < T.length) :
    Rep x i a (T ++ E) :=
  rep_extend q ⟨u.1,fun _ _ r => ⟨(u.2 _ _ r).1,(u.2 _ _ r).2 _ unit_rules⟩⟩ ad pos

/-- The pair at a and r rows that aim at it. -/
def unit (x : Loc) (i a : ℕ) : ℕ → Pat
  | 0 => [Stages.pair x.base i a]
  | r+1 => unit x i a r ++ [node x a (a+(r+1))]

theorem unit_len (x : Loc) (i a r : ℕ) : (unit x i a r).length = r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [unit,ih]

theorem rep_unit (lt : x.base < i) (ia : i < a) (r : ℕ) : Rep x i a (unit x i a r) := by
  induction r with
  | zero => exact rep_pair x i a
  | succ r ih => exact rep_block ih (loc_node x a _) (by rw [unit_len]) (by rw [unit_len]; omega)

/-- A list of units, from address a on. -/
def units (x : Loc) (i : ℕ) : ℕ → List ℕ → Pat
  | _, [] => []
  | a, r::ds => unit x i a r ++ units x i (a+(r+1)) ds

/-- **Every list of units may follow a root block at a nested site.** -/
theorem good_units (lt : x.base < i) (ik : i < k) (ds : List ℕ) : Good x i k (units x i k ds) := by
  suffices h : ∀ (ds : List ℕ) (w : Pat) (a : ℕ), k+w.length = a → Good x i k w → Good x i k (w ++ units x i a ds) by
    simpa using h ds [] k rfl (good_nil x i k)
  intro ds
  induction ds with
  | nil => intro w a _ g; simpa [units] using g
  | cons r ds ih =>
    intro w a e g
    rw [units,← List.append_assoc]
    exact ih _ _ (by rw [List.length_append,unit_len]; omega) ((rep_unit lt (by omega) r).here lt ik e g)

theorem unit_frame (d : Deck) (L : List ℕ) (i : ℕ) (le : d.c ≤ L.headD d.c) (lt : L.headD d.c < i) (ds : List ℕ) :
    Allows (rooted L.length) (.up d) L i (rootAt d L i ++ units ⟨d,L.headD d.c,le⟩ i (i+(L.length+1)) ds) :=
  ((good_units (x := ⟨d,L.headD d.c,le⟩) lt (by omega) ds).here rfl lt rfl).2

#print axioms unit_frame
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
