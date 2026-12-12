import LogicUnity.Lanes.AstraA8.Next

/-! Exact reduction at width six. The pair clause includes the
subsequent jump, with a position strictly past the old donor. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ}

def PairChain (Z : Pat) (r t : R) :=
  let p := act r (src t)
  ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧ Failure W q ∧
    ReturnAt Z (cutLo r) p W q y T u ∧ Failure T u ∧ hd r≤hd y ∧
    W.length<cutHi u ∧ Beyond T u

def LinkedGap (Z : Pat) (r : R) :=
  SixGap Z r ∧
  ∀ t∈spanRows Z r, src t<cutLo r → cutLo r<act r (src t) →
    t.1.length=4 → act r (hd t)=cutLo r →
    Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t) → PairChain Z r t

theorem linked (f : Failure Z r) (early : Earlier (src r))
    (small : ∀ b,cost (src r) b<cost (src r) (hd r)→¬Bad Six (src r) b) :
    LinkedGap Z r := by
  obtain ⟨hi,_,_⟩ := f.wide early
  obtain ⟨t,W,q,l,up,bad⟩ := f.beyond early
  have v := f.six.1
  have a := rowAt_last v
  have b := cuts a
  have hc : 3≤cutLo r := hi.trans (head_le_cut a.increasing a.step_fits)
  have sr : src r=cutLo r := if_neg (by omega)
  rw [sr] at early small
  have low : src t<cutLo r := by
    have lt : src t≤(Z.take (cutLo r-1)).length := l.2.1
    rw [List.length_take] at lt;omega
  have late : cutLo r<act r (src t) := b.1.trans_le (up.trans_eq l.data.2.1)
  have follow : Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t) := by
    obtain ⟨_,_,B,u,s,h,stamp',sup,path,vx,cx,ax,rfl,rfl,se,he,vw,vy,cy,down,aw⟩ := l
    exact ⟨B,u,s,h,stamp',sup,path,vx,cx,ax,se,he,vw,vy,cy,bad.six,down,aw,bad.fail⟩
  have fit := bad_fit v f.pre f.start f.fail hi
  refine ⟨six_gap f.six hi (high_case v hi fit) ⟨t,l.1,low,late,follow,
    fun zero=>gap_return six_closed v hi early small low late zero follow,
    fun sz=>triple_return six_closed v hi early small low late sz follow,
    fun sz=>low_pair six_closed early late sz follow,
    fun sz head=>pair_return six_closed v hi early small low late sz head follow⟩,?_⟩
  intro z mz lt jump len head fol
  obtain ⟨U,o,y,T,u,link,fq,back,g,le⟩ := pair_follow v hi early small mz lt jump len head fol
  refine ⟨U,o,y,T,u,link,fq,back,g,le,?_⟩
  obtain ⟨_,_,_,pre,_,_,_,_,_,eq,_,_,_,_,_,reach,_⟩ := back
  exact ⟨pre.length_le.trans_lt reach,g.beyond (by rwa [eq])⟩

theorem linked_iff :
    (∀ P, Six P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        LinkedGap Z r → Ranked Z → Ranked (Z++[r]) := by
  constructor
  · exact fun all _ _ s _ _ _ _=>all _ s
  intro hyp
  have none : ∀ p b, ¬Bad Six p b := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p early =>
      suffices ∀ k b, cost p b=k → ¬Bad Six p b from fun _=>this _ _ rfl
      intro k
      induction k using Nat.strong_induction_on with
      | h k small =>
        rintro b eq ⟨Z,r,vz,v,_,d,a,no,rfl,rfl⟩
        have f : Failure Z r := ⟨vz,d,a,no⟩
        obtain ⟨hi,_,_⟩ := f.wide early
        have g := linked f early (fun b l=>small _ (l.trans_eq eq) b rfl)
        have go := high_case v hi (bad_fit v vz a no hi)
        exact no ((ranked_iff_acc v).mp (hyp _ _ d hi go g ((ranked_iff_acc vz).mpr a)))
  intro P s
  apply (clean_iff_lateClosure six_closed).mpr _ P s.1 s.2.1 s
  intro Z r vz v c d _ _ _ a
  apply (ranked_iff_acc v).mpr
  by_contra no
  exact none _ _ ⟨Z,r,vz,v,c,d,(ranked_iff_acc vz).mp a,no,rfl,rfl⟩

/-- A positive test. Every rank premise in the links is on a source
continuation, a prefix, or a previously constructed block. -/
def Ready (Z : Pat) (r : R) :=
  r.1.length=6 ∧ ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
    let p := act r (src t)
    (t.1.length=6 ∧ 3≤hd t ∧ OldBand Z r t ∨
      ∃ y∈Z.drop (p-1),cutLo r≤src y ∧ src y<p) ∧
    (t.1.length=4 → act r (hd t)=cutLo r ∧ ClearAt (cutLo r) p Z ∧
      ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧
        ReturnAt Z (cutLo r) p W q y T u ∧ hd r≤hd y ∧ W.length<cutHi u ∧
        ∃ z Y w, Link (copyOp T u) (spanRows T u) z Y w ∧ cutHi u≤src w)

theorem LinkedGap.ready (g : LinkedGap Z r) : Ready Z r := by
  obtain ⟨⟨six,t,m,l,j,f,old,pair⟩,chain⟩ := g
  refine ⟨six,t,m,l,j,?_,?_⟩
  · rcases old with wide|⟨y,my,le,lt,_⟩
    · exact .inl wide
    exact .inr ⟨y,my,le,lt⟩
  intro four
  obtain ⟨head,clear,_⟩ := pair four
  obtain ⟨W,q,y,T,u,link,_,back,_,le,lt,z,Y,w,l',eq,_⟩ := chain t m l j four head f
  exact ⟨head,clear,W,q,y,T,u,link,back,le,lt,z,Y,w,l',eq⟩

/-- A positive residual, asking only for accessibility of the
positive operator relation above this particular copy. -/
theorem operator_iff :
    (∀ P, Six P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        Ready Z r → Ranked Z → Acc JumpRequest (copyOp Z r) := by
  constructor
  · intro all Z r s h go _ _
    apply jump_iff.mp
    intro V t
    rw [show V=spanRows Z r from t.allowed]
    have ne : copied (Z++[r])≠none := by
      intro eq
      unfold Raw.case at go
      rw [if_neg (by have := cuts (rowAt_last s.1)
                     have := h.trans (show hd r≤cutLo r from head_le_cut
                       (rowAt_last s.1).increasing (rowAt_last s.1).step_fits)
                     simp;omega),if_pos eq] at go
      contradiction
    have fit := fits_of_copy s.1 h ne
    have child : StepR rawStep ((copyOp Z r).out (spanRows Z r)) (Z++[r]) :=
      ⟨0,by simp only [rawStep,go,if_pos,m_run s.1 (clean_pre s.2.1 (List.prefix_append ..)) h fit];rfl⟩
    have good := six_step s child
    exact (ranked_iff_acc good.1).mp (all _ good)
  intro hyp
  apply linked_iff.mpr
  intro Z r s h go g a
  have vz : Valid Z := by
    have b := cuts (rowAt_last s.1)
    have := h.trans (show hd r≤cutLo r from head_le_cut
      (rowAt_last s.1).increasing (rowAt_last s.1).step_fits)
    simpa using s.1.dropLast (by simp;omega)
  apply (ranked_iff_acc s.1).mpr
  by_contra fail
  have f : Failure Z r := ⟨vz,s,(ranked_iff_acc vz).mp a,fail⟩
  obtain ⟨test,_,no⟩ := f.copy h
  exact no (jump_red (hyp _ _ s h go g.ready a) _ test)

#print axioms linked
#print axioms linked_iff
#print axioms LinkedGap.ready
#print axioms operator_iff
end LogicUnity.Lanes.AstraA8.Transform
