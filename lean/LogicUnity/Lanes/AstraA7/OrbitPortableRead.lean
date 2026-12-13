import LogicUnity.Lanes.AstraA7.OrbitAnchoredTwoRich

/-! An admissible first-layer packet can be read
without fixing its width or its literal contents.
Mobility excludes names not carried by its base
anchors and its own current address interval. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l o : Site} {D : Pat} {i j k c p : ℕ}

def Portable (l : Site) (i : ℕ) (D : Pat) : Prop :=
  ∀ r∈D,∀ x∈r.1,x<l.h ∨ x=l.h ∨ x=l.b ∨ x=l.c ∨ i≤x

private theorem spaced_receiver (l : Site) (i : ℕ) :
    ∃ o : Site,o.h+1<o.b ∧ i≤o.c ∧ ∀ f : ℕ→ℕ,
      (∀ u,u<l.h → f u=u) → f l.h=o.h → f l.b=o.b → f l.c=o.c → Across l o f := by
  cases l with
  | start =>
    let e : Deck := save .start (i:=3) (j:=5) (k:=max i 6) (by decide) (by decide) (by omega)
    exact ⟨.up e,by change 3+1<5;decide,by change i≤max i 6;omega,fun _ _ a b c=>⟨trivial,a,b,c⟩⟩
  | up d =>
    let e : Deck := ⟨d.M,d.x,d.h,d.h+2,max i (d.h+3),d.hh,by omega,by omega⟩
    refine ⟨.up e,by change d.h+1<d.h+2;omega,by change i≤max i (d.h+3);omega,fun f fix a b c=>⟨?_,a,b,c⟩⟩
    exact ⟨d.x,d.M.fix fun _ small=>fix _ (small.trans_lt d.hh),View.refl _ _⟩

/-- This support conclusion comes from an actual
change of the receiving world, not a restriction
on admissible literal donors. -/
theorem allows_portable (q : Allows (levels 0) l [] i D) (late : l.c < i) :
    Portable l i D := by
  intro r mem x input
  by_contra! bad
  obtain ⟨o,gap,inf,move⟩ := spaced_receiver l i
  obtain ⟨hb,bc,_⟩ := l.ord
  let f := fun u => if i≤u then o.c+1+(u-i) else
    if u=l.h then o.h else if u=l.b then o.b else if u=l.c then o.c else
    if u=x then o.h+1 else u
  have phi : f i=o.c+1 := by simp [f]
  have a : Across l o f := by
    apply move f
    · intro u h
      simp [f,show ¬i≤u by omega,show u≠l.h by omega,show u≠l.b by omega,show u≠l.c by omega,show u≠x by omega]
    · simp [f,show ¬ i≤l.h by omega]
    · simp [f,show ¬ i≤l.b by omega,hb.ne']
    · simp [f,show ¬ i≤l.c by omega,(hb.trans bc).ne',bc.ne']
  have t : Tail i f := by
    refine ⟨by rw [phi];omega,?_⟩
    intro u hu
    rw [phi]
    simp [f,hu];omega
  have found := q.2 o f a t (by rw [phi];omega) (by simp)
    [Stages.pair o.h o.b o.c] (by rw [phi];rfl) ⟨rfl,(seed o).anchor⟩
  have image := (found.safe (mapRow f r) (List.mem_append_right _ (List.mem_map_of_mem mem))).1
    (f x) (List.mem_map_of_mem input)
  have p : f x=o.h+1 := by simp [f,show ¬i≤x by omega,bad.2.1,bad.2.2.1,bad.2.2.2.1]
  rw [p] at image
  omega

/-- Old unnamed entries below the first anchor are
unchanged. The three named entries change roles
and the copied interval is translated. -/
def launch (l : Site) (i j k c p : ℕ) (u : ℕ) : ℕ :=
  if u<l.h then u else if u=l.h then j else if u=l.b then k else
  if u=l.c then c else p+(u-i)

theorem launch_h (l : Site) (i j k c p : ℕ) : launch l i j k c p l.h=j := by simp [launch]
theorem launch_b (l : Site) (i j k c p : ℕ) : launch l i j k c p l.b=k := by
  have a := l.ord.1
  simp [launch,not_lt.mpr a.le,a.ne']
theorem launch_c (l : Site) (i j k c p : ℕ) : launch l i j k c p l.c=c := by
  obtain ⟨hb,bc,_⟩ := l.ord
  simp [launch,show ¬l.c<l.h by omega,(hb.trans bc).ne',bc.ne']
theorem launch_after (late : l.c < i) {u : ℕ} (hu : i≤u) : launch l i j k c p u=p+(u-i) := by
  obtain ⟨hb,bc,_⟩ := l.ord
  simp [launch,show ¬u<l.h by omega,show u≠l.h by omega,show u≠l.b by omega,show u≠l.c by omega]
theorem launch_tail (late : l.c < i) (ad : i≤p) : Tail i (launch l i j k c p) := by
  refine ⟨by rw [launch_after late le_rfl];omega,?_⟩
  intro u hu
  rw [launch_after late hu,launch_after late le_rfl]
  omega

theorem prior_substitution {l o : Site} {f s : ℕ→ℕ} {e : Deck}
    (a : Across l o f) (v : View arena o e.M.world e.x)
    (fixed : ∀ n,n<l.h → s n=n) : Prior l (.up e) (f ∘ s) := by
  cases l with
  | start => trivial
  | up d =>
    obtain ⟨g,r,q⟩ := (prior_view d).back (y':=o) (f:=f)
      (show arena.mor (.up d) o f from a)
    exact ⟨g,d.M.comp (d.M.fix fun _ h=>fixed _ (h.trans_lt d.hh)) r,q.trans v⟩

/-- Move the whole admissible donor proof to the
receiver seeded by the W8 at k+1. The read packet
can have arbitrary length and need not consist of
a root and pairs. -/
theorem portable_ribbon_stem (x : Mark) (q : Allows (levels 0) x.site [] x.aim D)
    (j k : ℕ) (hi : x.aim<j) (hk : j<k) :
    Stem anchorMarked x j k (k+1)
      ([faceRow x.site x.aim j k (k+1)]++tr (launch x.site x.aim j k (k+1) (k+2)) D) := by
  refine ⟨by simp,fun y f a B cut z=>?_⟩
  change Mark at y
  have old : Across x.site y.site f := a.rel.1
  have aim : f x.aim=y.aim := a.rel.2
  let e : Deck := ⟨sample anchorMarked_per y,[],f j,f k,f (k+1),a.pos,a.lt,a.bc⟩
  let o := Site.up e
  let s := launch x.site x.aim j k (k+1) (k+2)
  have tail : Tail x.aim (f ∘ s) := by
    refine (launch_tail x.lt (by omega : x.aim≤k+2)).comp ?_
    rw [launch_after x.lt le_rfl,Nat.sub_self,Nat.add_zero]
    exact a.toTail.after (by omega)
  have a' : Across x.site o (f ∘ s) := by
    have prior : View arena y.site e.M.world e.x :=
      (anchor_mark_view y).trans (visit_view anchorMarked_per y [])
    refine ⟨prior_substitution old prior (fun n hn=>if_pos hn),?_,?_,?_⟩
    · change f (launch x.site x.aim j k (k+1) (k+2) x.site.h)=f j
      rw [launch_h]
    · change f (launch x.site x.aim j k (k+1) (k+2) x.site.b)=f k
      rw [launch_b]
    · change f (launch x.site x.aim j k (k+1) (k+2) x.site.c)=f (k+1)
      rw [launch_c]
  have w : AnchorRich o [faceRow y.site y.aim (f j) (f k) (f (k+1))] :=
    anchor_rich_from_mark_face y a.pos a.lt a.bc
  have cut' : o.c+1=(f ∘ s) x.aim := by
    change f (k+1)+1=f (s x.aim)
    rw [show s x.aim=k+2 by simp [s,launch_after x.lt le_rfl]]
    exact (a.add 1).symm
  have sound := q.2 o (f ∘ s) a' tail (by rw [←cut'];omega) (by simp)
    [faceRow y.site y.aim (f j) (f k) (f (k+1))] (by exact cut') ⟨rfl,w⟩
  have one : tr f [faceRow x.site x.aim j k (k+1)]=
      [faceRow y.site y.aim (f j) (f k) (f (k+1))] := by
    simp [tr,mapRow,faceRow,old.h,old.b,old.c,aim,a.add]
  rw [tr_add,tr_comp,one]
  exact ⟨fun r m=> (List.mem_append.mp m).elim ((z.get a.pos a.lt).1 r) (sound.safe r),
    reflect_red anchorMarked_per y (sound.ready _ cut ((visit_view anchorMarked_per y []).block z))⟩

theorem portable_ribbon_block (x : Mark) (q : Allows (levels 0) x.site [] x.aim D)
    (j k : ℕ) (hi : x.aim<j) (hk : j<k) :
    Block anchorMarked x j k ([rowNode x.site j k]++
      ([faceRow x.site x.aim j k (k+1)]++tr (launch x.site x.aim j k (k+1) (k+2)) D)) :=
  (portable_ribbon_stem x q j k hi hk).get ((anchor_mark_view x).block (site_node x.site j k)) rfl

#print axioms allows_portable
#print axioms portable_ribbon_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
