import LogicUnity.CrossRepo.WideNativeHeadCapsule

/-! Empty carrier recall does not invent an arbitrary older
head. At each unpaid return the source advances one rung,
and the next rung copies exactly one fewer lead. -/
namespace LogicUnity.CrossRepo.WideNativeRecallStair

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeShortRecall
open LogicUnity.CrossRepo.WideNativeHeadCapsule
open LogicUnity.CrossRepo.WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativePortRecallDescent (copy_zero)
open LogicUnity.CrossRepo.WideNormalizationTrace

inductive Stair {n : ℕ} (C : Carrier n) (initial : ℕ) : ℕ→Carrier n→Prop
  | start : Stair C initial initial C
  | step {k : ℕ} {U V : Carrier n} : Stair C initial (k+1) U→
      U.port=U.v+1→U.word=[]→ShortImage U (k+1) V→Stair C initial k V

theorem stair_last {n : ℕ} {C U : Carrier n} {q : ℕ} (s : Stair C q 1 U) :
    (q=1 ∧ U=C) ∨ ∃ V : Carrier n,Stair C q 2 V ∧ V.port=V.v+1 ∧ V.word=[] ∧
      Nonempty (ShortImage V 2 U) := by
  cases s with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | step earlier a b i => exact Or.inr ⟨_,earlier,a,b,⟨i⟩⟩

theorem descend_with_stair {n h : ℕ} {C : Carrier n} {q : ℕ} :
    ∀ d (U : Carrier n),Stair C q (d+1) U→U.port=U.v+1→U.word=[]→
      LeadTrace U.before U.s U.t U.p h →
      ∃ (N : Carrier n) (S : Capsule N h),N.port=N.v+1 ∧ N.word=[] ∧ N.depth=U.depth ∧
        LeadTrace N.before N.s N.t N.p h ∧ Stair C q 1 S.prev ∧
        Replay ((d+1)*(h+2)) (shortState (U.copy (d+1))) (shortState N)
  | 0,U,stair,adj,w,trace => by
    obtain ⟨N,a,b,depth,t,⟨image⟩,first⟩ := loop_image U adj 0 w trace
    rw [copy_zero] at first
    exact ⟨N,⟨U,adj,w,trace,image,depth⟩,a,b,depth,t,stair,by simpa only [Nat.zero_add,Nat.one_mul] using first⟩
  | d+1,U,stair,adj,w,trace => by
    obtain ⟨V,a,b,depth,t,⟨image⟩,first⟩ := loop_image U adj (d+1) w trace
    obtain ⟨N,S,c,ww,ld,tt,path,rest⟩ := descend_with_stair (h:=h) d V
      (.step stair adj w image) a b t
    refine ⟨N,S,c,ww,ld.trans depth,tt,path,?_⟩
    rw [show (d+1+1)*(h+2)=(h+2)+(d+1)*(h+2) by rw [Nat.succ_mul,Nat.add_comm]]
    exact first.append rest

theorem empty_with_stair {n h : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    (empty : C.word=[]) (trace : LeadTrace C.before C.s C.t C.p h) (m : ℕ) :
    let q := WideNativePortWarmLanding.copies m
    ∃ (N : Carrier n) (S : Capsule N h),N.port=N.v+1 ∧ Stair C q 1 S.prev ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧ Replay (h+1+q*(h+2)+(C.depth+1)) Q (headLimit N) := by
  let q := WideNativePortWarmLanding.copies m
  have pos : 0<q := by
    unfold q WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨Q,openAt,first⟩ := empty_child C empty trace m
  change Replay (h+1) Q (shortState (C.copy q)) at first
  rw [e] at first
  have start : Stair C q (d+1) C := e ▸ Stair.start
  obtain ⟨N,S,a,w,dep,t,path,rest⟩ := descend_with_stair d C start adj empty trace
  have finish : Replay (C.depth+1) (shortState N) (headLimit N) := by
    unfold shortState headLimit
    rw [a,←dep]
    exact short_finish N.history N.stable N.base_in
  have all := (first.append rest).append finish
  have ee : q=d+1 := e
  rw [←ee] at all
  exact ⟨N,S,a,path,Q,openAt,all⟩

end LogicUnity.CrossRepo.WideNativeRecallStair
