import LogicUnity.Lanes.AstraA8.Pull

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem Failure.jump (f : Failure T r) (early : Earlier (src r)) :
    ∃ p, OnlyLate r p ∧ cutHi r≤p ∧ p≤T.length ∧
      ∃ t W q, Link (copyOp T r) (spanRows T r) t W q ∧ src q=p ∧ Failure W q := by
  obtain ⟨hi,_,sz⟩ := f.wide early
  obtain ⟨t,W,q,l,b,g⟩ := f.beyond early
  have u := rowAt_last f.six.1
  have bd := cuts u
  have h : 3≤cutLo r := hi.trans (head_le_cut u.increasing u.step_fits)
  have low : src t<cutLo r := by
    have e := l.2.1
    change src t≤(T.take (cutLo r-1)).length at e
    rw [List.length_take] at e;omega
  have dom := (bad_fit f.six.1 f.pre f.start f.fail hi).dom _ l.1 _
    (src_mem (row_mem f.pre (sub_span l.1)).choose_spec)
  have se : src q=act r (src t) := l.data.2.1
  obtain ⟨p,one⟩ := six_only u sz
  have le := (act_ren u hi).low dom (by omega)
  have eq := one _ dom low (by omega)
  exact ⟨p,one,by omega,by omega,t,W,q,l,se.trans eq,g⟩

theorem Slide.next (s : Slide c o) (v : Test o V) (l : Link o V t T r)
    (f : Failure T r) (early : Earlier c) :
    src r=c ∧ o.K.length<cutHi r := by
  obtain ⟨hi0,_,fix⟩ := id s
  have u := (row_mem v.valid (List.mem_append_right _ l.1)).choose_spec
  have low := s.2.1 _ (v.supported _ l.1 _ (src_mem u)) l.2.1
  have eq := l.data.2.1.trans (fix _ low)
  have se : src r=c := by
    by_contra! ne; exact early _ (by omega) _ f.bad
  have h := (f.wide (by rwa [se])).1
  have b := cuts (rowAt_last f.six.1)
  refine ⟨se,?_⟩
  rw [src,if_neg (by omega)] at se
  obtain ⟨x,m,e⟩ := l.image (x:=cutHi r) (end_mem (by omega) (by
    have := (rowAt_last f.six.1).step_fits;omega))
  by_cases lo : x≤o.H.length
  · have a := s.2.1 _ m lo
    rw [fix _ a] at e;omega
  rw [v.ren.shift _ (by omega)] at e;have := v.ren.le;omega

/-- At a second pair return the first link's ranked input strictly
decreases, unless a wide exit survives in the lifted copy. -/
theorem Echo.second {U : Pat} {y z : R} {a : ℕ}
    (e : Echo U c a y T r) (lo : 3≤c) (ca : c<a) (bound : a≤U.length)
    (f : Failure T r) (early : Earlier c)
    (l : Link (copyOp T r) (spanRows T r) z W q) (g : Failure W q)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (cp : c<p) :
    WidePeak T r p ∨ ∃ X, TransGen (StepR rawStep) X U ∧ Slip c X ∧
      ∃ j h u, T.drop (p-1)=(X.drop (j-1)).map (mapRow h) ∧ r=mapRow h u ∧
        A (X++[u]) ∧ RawLiteralReach.Reaches U (X++[u]) ∧
        TransGen (StepR rawStep) X (X++[u]) := by
  obtain ⟨k,pos,v,link⟩ := e
  let o := repeatAt U c a k
  have sl : Slide c o := by
    have h : o.H.length+1=a := by change (U.take _).length+1=a;rw [List.length_take];omega
    refine ⟨by omega,?_,fun _ _=>if_pos (by change _<o.H.length+1;omega)⟩
    intro x sx le;change x≤c ∨ a≤x at sx;omega
  obtain ⟨sr,lt⟩ := sl.next v link f early
  obtain ⟨p',one,b,le,t',W',q',l',eq',g'⟩ := f.jump (by rwa [sr])
  have u := rowAt_last f.six.1
  have hi := (f.wide (by rwa [sr])).1
  have d := (bad_fit f.six.1 f.pre f.start f.fail hi).dom _ l.1 _
    (src_mem (row_mem f.pre (sub_span l.1)).choose_spec)
  have low := l.2.1
  change src z≤(T.take (cutLo r-1)).length at low
  rw [List.length_take] at low
  have se : act r (src z)=p := l.data.2.1.symm.trans eq
  have st := sr
  rw [src,if_neg (by omega)] at st
  have pp : p=p' := se.symm.trans (one _ d (by omega) (by omega))
  rw [←pp] at one b le
  by_cases flex : Flex p T
  · exact .inl (f.at_flex (by rwa [sr]) one b le flex)
  have clear := pair_clear g.six.1 g.pre g.start g.fail (by omega) len
  rw [src,if_neg (by omega)] at eq
  rw [head,eq] at clear
  have cl : ClearAt c p T := by
    obtain ⟨L,h⟩ := l.data.1
    change T++L=W at h
    unfold ClearAt at clear
    rw [←h,List.drop_append_of_le_length (by omega)] at clear
    exact fun _ m=>clear _ (List.mem_append_left _ m)
  obtain ⟨X,down,bad,tail,u,im,au,path,ltu⟩ := pull lo sl v link (by omega) le cl flex
  change TransGen _ X (U.take (a-1)++U.drop (a-1)) at down
  rw [List.take_append_drop] at down
  change RawLiteralReach.Reaches (U.take (a-1)++U.drop (a-1)) _ at path
  rw [List.take_append_drop] at path
  exact .inr ⟨X,down,bad,_,_,u,tail,im,au,path,ltu⟩

/-- The two outstanding tests have only positive premises. -/
def Residue : Prop :=
  (∀ T r p t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length →
    Link (copyOp T r) (spanRows T r) t W q → src q=p →
    ¬ClearAt (src r) p T → Acc JumpRequest (copyOp T r)) ∧
  (∀ T r p d K B t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ClearAt (src r) p T → Insert p T d K →
    let o := relocate (copyOp T r) p d K
    Test o B → RawLiteralReach.Reaches (o.H++spanRows T r) (o.H++B) →
    Link o B t W q → src q=p+d → 3≤hd q → q.1.length=6 → Supplier T r p t → Flex (p+d) W →
    Six (W++[q]) → Acc JumpRequest (copyOp W q))

theorem Failure.rigid (f : Failure T r) (early : Earlier (src r)) (hyp : Residue) :
    ∃ p, cutHi r≤p ∧ p≤T.length ∧ ClearAt (src r) p T ∧ ¬Flex p T := by
  obtain ⟨p,one,b,le,t,W,q,l,eq,_⟩ := f.jump early
  obtain ⟨hi,_,len⟩ := f.wide early
  have clear : ClearAt (src r) p T := by
    by_contra n
    obtain ⟨v,_,fail⟩ := f.copy hi
    exact fail (jump_red (hyp.1 _ _ _ _ _ _ f.six f.start len hi one b le l eq n) _ v)
  refine ⟨p,b,le,clear,?_⟩
  intro flex
  obtain ⟨d,K,B,t,W,q,i,v,path,l,e,hq,sz,sup,g,bad⟩ := f.at_flex early one b le flex
  obtain ⟨u,_,fail⟩ := bad.copy hq
  exact fail (jump_red (hyp.2 _ _ _ _ _ _ _ _ _ f.six f.start len hi one b le clear i v path
    l e hq sz sup g bad.six) _ u)

theorem no_slip (hyp : Residue) (lo : 3≤c) (early : Earlier c) (a : A P) : ¬Slip c P := by
  induction acc_transGen_iff.mpr a with
  | intro X _ ih =>
    rintro ⟨o,V,s,v,rfl,d,n⟩
    obtain ⟨t,T,r,l,f⟩ := failed_link v d n
    obtain ⟨e,b⟩ := s.next v l f early
    obtain ⟨p,l',le,cl,bad⟩ := f.rigid (by rwa [e]) hyp
    rw [e] at cl
    obtain ⟨Y,lt,x,_⟩ := pull lo s v l (b.trans_le l') le cl bad
    exact ih Y lt (acc_transGen_iff.mp ((acc_transGen_iff.mpr v.ranked).inv lt)) x

theorem residue_iff : (∀ P, Six P → Ranked P) ↔ Residue := by
  constructor
  · intro all
    have close : ∀ T r, Six (T++[r]) → A T → 3≤hd r → Acc JumpRequest (copyOp T r) := by
      intro T r s a h
      apply jump_iff.mp
      intro V v
      have e : V=spanRows T r := v.allowed
      subst V
      exact (ranked_iff_acc v.target).mp (all _ ⟨v.target,v.pure,by
        intro y m
        change y∈T++_ at m
        rcases List.mem_append.mp m with old|new
        · exact s.2.2 y (List.mem_append_left _ old)
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
        simpa [mapRow] using s.2.2 z (List.mem_append_left _ (sub_span mz))⟩)
    constructor
    · exact fun _ _ _ _ _ _ s a _ h _ _ _ _ _ _=>close _ _ s a h
    intro T r p d K B t W q _ _ _ _ _ _ _ _ _ o _ _ l _ h _ _ _ s
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ := l
    exact close _ _ s a h
  intro hyp
  apply linked_iff.mpr
  have none : ∀ c, ∀ b, ¬Bad Six c b := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c early =>
      rintro b ⟨T,r,x,_,_,s,a,n,rfl,rfl⟩
      have f : Failure T r := ⟨x,s,a,n⟩
      obtain ⟨p,b,le,cl,bad⟩ := f.rigid early hyp
      obtain ⟨hi,lt,_⟩ := f.wide early
      have lo : 3≤src r := by omega
      have cp : src r<p := by
        have := cuts (rowAt_last s.1)
        rw [src,if_neg (by omega)];omega
      exact no_slip hyp lo early a (slip_of_rigid lo cp le x
        (clean_pre s.2.1 (List.prefix_append ..)) a cl bad)
  intro T r s h go _ a
  have x : Valid T := by
    have u := rowAt_last s.1
    have b := cuts u
    have l : 3≤cutLo r := h.trans (head_le_cut u.increasing u.step_fits)
    simpa using s.1.dropLast (by simp;omega)
  apply (ranked_iff_acc s.1).mpr
  by_contra n
  exact none _ _ (Failure.bad ⟨x,s,(ranked_iff_acc x).mp a,n⟩)

#print axioms Echo.second
#print axioms no_slip
#print axioms residue_iff
end LogicUnity.Lanes.AstraA8.Transform
