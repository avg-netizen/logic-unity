import LogicUnity.Lanes.AstraA8.Contribution

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem exit_gap (u : RowAt (T.length+1) r) (hi : 3≤hd r) (one : OnlyLate r p)
    (b : cutHi r≤p) (le : p≤T.length) (len : K.length=T.length+d)
    (im : ∀ x∈q.1, ∃ z, Dom r z ∧ sh p d (act r z)=x) :
    ∀ x∈q.1, x≤cutLo r ∨ x=p+d ∨ K.length<x := by
  intro x m
  obtain ⟨z,dom,rfl⟩ := im x m
  have g := cuts u
  have minCut : 3≤cutLo r := hi.trans (head_le_cut u.increasing u.step_fits)
  by_cases a : z<cutLo r
  · by_cases low : act r z≤cutLo r
    · rw [sh,if_pos (by omega)];omega
    rw [one z dom a (by omega),sh,if_neg (by omega)];omega
  rw [(act_ren u hi).shift _ (by omega),sh,if_neg (by omega)];omega

theorem Failure.clean_gap (f : Failure W q) (pre : K<+:W) (eq : src q=p)
    (cp : c<p) (le : p≤K.length) (gap : ∀ x∈q.1,x≤c ∨ x=p ∨ K.length<x)
    (h : 3≤hd q) (ne : hd q≠p) :
    hd q≤c ∧ K.length<cutHi q ∧ ClearAt c p K := by
  have u := rowAt_last f.six.1
  have b := cuts u
  have hs := hd_src u
  have gh := gap _ (head_mem u)
  have gt := gap (cutHi q) (end_mem (by omega : 0<q.2+1) (by have := u.step_fits;omega) :
    cutHi q ∈ q.1)
  rw [src,if_neg (by omega)] at eq hs
  refine ⟨by omega,by omega,?_⟩
  intro y m x mx
  by_contra! no
  have vy := f.pre.prefix (List.prefix_of_prefix_length_le f.pre.starts pre
    (by change 2≤K.length;omega)) pre
  have cap := (Five.addr vy (List.mem_of_mem_drop m)).2.1
  have old : y∈W.drop (cutLo q-1) := by
    obtain ⟨L,rfl⟩ := pre
    rw [eq,List.drop_append_of_le_length (by omega)]
    exact List.mem_append_left _ m
  exact f.blocked h old (by omega) mx (by omega) (by omega)
    (fun a=>by have := gap _ a;omega)

/-- Ask only for the repeat or triple child in the first clause.
In the second clause the new upper cut must cross all of K. -/
def FrontsFor (pay : Op → Prop) : Prop :=
  (∀ T r p a W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ¬ClearAt (src r) p T →
    AtRow a (copyOp T r) W q → src q=p → (hd q=p ∨ hd q<3) →
    (∀ V, Test a V → Six (a.out V)) → pay a) ∧
  (∀ T r p d K B t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ClearAt (src r) p T → Insert p T d K →
    let o := relocate (copyOp T r) p d K
    Test o B → RawLiteralReach.Reaches (o.H++spanRows T r) (o.H++B) →
    Link o B t W q → src q=p+d → 3≤hd q → q.1.length=6 → Supplier T r p t → Flex (p+d) W →
    Six (W++[q]) → hd q≤src r → K.length<cutHi q → ClearAt (src r) (p+d) W →
    pay (copyOp W q))

def Fronts := FrontsFor (Acc JumpRequest)

theorem Fronts.rigid (hyp : Fronts) (f : Failure T r) (early : Earlier (src r)) :
    ∃ p, cutHi r≤p ∧ p≤T.length ∧ ClearAt (src r) p T ∧ ¬Flex p T := by
  obtain ⟨p,one,b,le,t,W,q,l,eq,g⟩ := f.jump early
  obtain ⟨hi,_,len⟩ := f.wide early
  have u := rowAt_last f.six.1
  have bd := cuts u
  have sr : src r=cutLo r := if_neg (by omega)
  have clear : ClearAt (src r) p T := by
    by_contra n
    have gap := exit_gap (T:=T) (K:=T) (d:=0) (q:=q) u hi one b le rfl (by
      intro x m
      obtain ⟨z,d,h⟩ := l.image m
      refine ⟨z,d,?_⟩
      change act r z=x at h
      simp [sh,h])
    have simple : hd q=p ∨ hd q<3 := by
      by_contra! no
      exact n (sr.symm ▸ (g.clean_gap (K:=T) (c:=cutLo r) l.data.1 eq (by omega)
        le gap no.2 no.1).2.2)
    obtain ⟨a,edge,fail,s⟩ := g.edge (f.copy hi).1 l
    exact fail (jump_red (hyp.1 _ _ _ _ _ _ f.six f.start len hi one b le n edge eq simple s))
  refine ⟨p,b,le,clear,?_⟩
  intro flex
  obtain ⟨d,K,B,t,W,q,i,v,path,link,e,hq,sz,sup,g,bad⟩ := f.at_flex early one b le flex
  have gap := exit_gap (T:=T) (K:=K) (q:=q) u hi one b le i.len (fun _ m=>link.image m)
  have ne : hd q≠p+d := by
    intro a
    rw [src,if_neg (by omega)] at e
    have := head_cut_short (rowAt_last bad.six.1) (a.trans e.symm)
    omega
  have lk := i.len
  obtain ⟨head,up,_⟩ := bad.clean_gap (K:=K) (c:=cutLo r) link.data.1 e (by omega)
    (by omega) gap hq ne
  have cw : ClearAt (src r) (p+d) W := by
    obtain ⟨_,_,B',z,_,_,_,s,_,_,_,_,eW,_⟩ := link
    rw [sr,eW,Op.out]
    change ClearAt _ _ (K++B'.map _)
    unfold ClearAt
    rw [List.drop_append_of_le_length (by omega)]
    intro y m x mx
    rcases List.mem_append.mp m with old|new
    · rw [i.tailEq] at old
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
      obtain ⟨x,mm,rfl⟩ := List.mem_map.mp mx
      have := clear _ mz _ mm
      unfold sh;split <;> omega
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
    have a := exit_gap (T:=T) (K:=K) (q:=mapRow (sh p d ∘ act r) z) u hi one b le i.len (by
      intro j mj
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mj
      exact ⟨x,s z (List.mem_append_left _ mz) _ mx,rfl⟩) x mx
    omega
  obtain ⟨test,_,fail⟩ := bad.copy hq
  exact fail (jump_red (hyp.2 _ _ _ _ _ _ _ _ _ f.six f.start len hi one b le clear i v path
    link e hq sz sup g bad.six (by omega) up cw) _ test)

theorem fronts_iff : (∀ P, Six P → Ranked P) ↔ Fronts := by
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · intro T r p a W q _ _ _ _ _ _ _ _ _ _ _ s
      apply jump_iff.mp
      exact fun V v=>(ranked_iff_acc v.target).mp (all _ (s V v))
    intro T r p d K B t W q s a len hi one b le cl i o v path l e hq sz sup g w _ _ _
    exact (residue_iff.mp all).2 T r p d K B t W q s a len hi one b le cl i v path l e hq sz sup g w
  intro hyp
  have none : ∀ c, ∀ b, ¬Bad Six c b := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c early =>
      rintro b ⟨T,r,x,_,_,s,a,n,rfl,rfl⟩
      have f : Failure T r := ⟨x,s,a,n⟩
      obtain ⟨p,b,le,cl,bad⟩ := hyp.rigid f early
      obtain ⟨hi,lt,_⟩ := f.wide early
      have lo : 3≤src r := by omega
      have cp : src r<p := by
        have := cuts (rowAt_last s.1)
        rw [src,if_neg (by omega)];omega
      have slip := slip_of_rigid lo cp le x (clean_pre s.2.1 (List.prefix_append ..)) a cl bad
      suffices ∀ X, A X → ¬Slip (src r) X from this T a slip
      intro X ax
      induction acc_transGen_iff.mpr ax with
      | intro X _ ih =>
        rintro ⟨o,V,z,v,rfl,d,m⟩
        obtain ⟨t,Y,q,l,g⟩ := failed_link v d m
        obtain ⟨e,h⟩ := z.next v l g early
        obtain ⟨p,b,le,cl,bad⟩ := hyp.rigid g (by rwa [e])
        rw [e] at cl
        obtain ⟨Z,lt,u,_⟩ := pull lo z v l (h.trans_le b) le cl bad
        exact ih Z lt (acc_transGen_iff.mp ((acc_transGen_iff.mpr v.ranked).inv lt)) u
  intro P s
  apply (clean_iff_lateClosure six_closed).mpr _ P s.1 s.2.1 s
  intro Z r vz v c d _ _ _ a
  apply (ranked_iff_acc v).mpr
  by_contra no
  exact none _ _ ⟨Z,r,vz,v,c,d,(ranked_iff_acc vz).mp a,no,rfl,rfl⟩

#print axioms Fronts.rigid
#print axioms fronts_iff
end LogicUnity.Lanes.AstraA8.Transform
