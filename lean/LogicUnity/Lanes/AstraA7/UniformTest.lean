import LogicUnity.CrossRepo.RawRelativeClosure
import LogicUnity.Lanes.AstraA7.UniformReturn
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


open RawRelativeClosure
variable {N : ℕ}

def Stock (N : ℕ) (V : Pat) (n : ℕ) :=
  (∃ D k, Lower 5 D ∧ N≤k ∧ Ledger (Stages.startTape 1++copies 5 D k) V) ∧
  N≤n ∧ Calls (lastRun V n) (Stages.startTape 2)

def RunTest (N : ℕ) := ∀ V n,Stock N V n → Ranked (lastRun V n)

theorem stock_pick (N m) :
    ∃ V n,Stock N V n ∧ Pick (first m) (lastRun V n) := by
  obtain ⟨D,k,a,b,V,n,r,l,t⟩ := firstRead N m
  exact ⟨V,n,⟨⟨D,k,a,b,r⟩,l,t.1.trans (first_path m).2.2⟩,t⟩

theorem run_iff (N) : Ranked (Stages.startTape 2) ↔ RunTest N := by
  constructor
  · exact fun r _ _ t=>RawLiteralReach.Reaches.ranked t.2.2 r
  intro all
  apply (show Ranked (Stages.startTape 2) ↔ Ranked Floor.limit2 from
    exists_congr fun _=>AstraA6.moves_rank_iff Floor.controls.1).mpr
  apply start_branch.iff_rank.mpr
  intro m
  obtain ⟨V,n,t,p⟩ := stock_pick N m
  exact p.2 (all _ _ t)

theorem stock_path (x : Stock N V n) : Valid (lastRun V n) ∧ Stable (lastRun V n) := by
  have path := x.2.2
  generalize lastRun V n=Z at path ⊢
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide)⟩
  | head e _ ih => exact ⟨raw_call_valid ih.1 e.choose_spec,raw_stable ih.1 ih.2 e⟩

theorem ledger_pre (l : Ledger U V) : U <+: V := by
  induction l with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

def front (V : Pat) (n : ℕ) :=
  V++copies (V.length+1) [pt 3 (V.length+1)] (count n)

theorem stock_eq (x : Stock N V n) :
    lastRun V n=front V n++[pt 3 ((front V n).length+1)] := by
  obtain ⟨⟨D,k,_,_,l⟩,_⟩ := x
  have len := ((List.prefix_append ..).trans (ledger_pre l)).length_le
  change 4≤V.length at len
  rw [lastRun,←count_eq,RawTransientClosure.copies,←List.append_assoc]
  unfold front
  simp only [List.length_append,copies_len,List.length_singleton,Nat.one_mul]
  congr 1
  simp [pt,mapRow,sh,show 3<V.length+1 by omega,show 2<V.length+1 by omega];constructor
  · intro e;simp [e] at len
  omega

def shifted (V : Pat) (n m : ℕ) :=
  base++copies 3 ((front V n).drop 2) (2^(m+1))

theorem shift_step (x : Stock N V n) (m) : rawStep (lastRun V n) m=some (shifted V n m) := by
  have v := (stock_path x).1
  rw [stock_eq x] at v ⊢
  obtain ⟨le,e⟩ := node_run (p:=3) le_rfl v m
  have b : base <+: front V n := List.prefix_of_prefix_length_le v.starts
    (List.prefix_append ..) (by change 2≤_;omega)
  have t : (front V n).take 2=base := (List.prefix_iff_eq_take.mp b).symm
  erw [e,t];rfl

def ShiftTest (N : ℕ) := ∀ V n,Stock N V n → ∀ m,N≤m → Ranked (shifted V n m)

theorem shift_iff (N) : RunTest N ↔ ShiftTest N := by
  constructor
  · exact fun r V n x m _=>(limit_branch (shift_step x)).iff_rank.mp (r V n x) m
  intro t V n x
  obtain ⟨v,s⟩ := stock_path x
  have ca : Raw.case (lastRun V n)=.limit := by
    have e := shift_step x 1
    cases z : Raw.case (lastRun V n) <;> simp [rawStep,z] at e ⊢
  apply (limit_branch (shift_step x)).iff_rank.mpr
  exact fun m=>RawLimitCofinal.child_mono v s ca (Nat.le_add_right m N)
    (shift_step x m) (shift_step x (m+N)) (t V n x _ (by omega))

theorem under_rank {P Q : Pat} (v : Valid P) (s : Stable P) (r : Ranked P)
    (a : Under P Q) : Valid Q ∧ Stable Q ∧ Ranked Q := by
  induction a with
  | self => exact ⟨v,s,r⟩
  | step _ e ih => exact ⟨raw_call_valid ih.1 e.choose_spec,raw_stable ih.1 ih.2.1 e,
      RawLiteralReach.Reaches.ranked (.single e) ih.2.2⟩
  | pre _ pre b ih =>
    have w := ih.1.prefix b pre
    have t := stable_prefix ih.1 ih.2.1 pre
    obtain ⟨_,h⟩ := ih.2.2
    obtain ⟨β,_,a⟩ := below_prefix t w.base_len pre h
    exact ⟨w,t,β,a⟩

def FrontierTest (N : ℕ) := ∀ V n,Stock N V n → ∀ m,N≤m →
  ∀ X, Under (shifted V n m) X → Valid X → Stable X →
    Raw.case X=.M → Ranked X.dropLast → Ranked X

theorem frontier_iff (N) : ShiftTest N ↔ FrontierTest N := by
  have z {V n} (x : Stock N V n) (m) :=
    (limit_branch (shift_step x)).post (stock_path x).1 (stock_path x).2 m
  constructor
  · exact fun t V n x m b _ y _ _ _ _=>
      (under_rank (z x m).1 (z x m).2 (t V n x m b) y).2.2
  exact fun t V n x m b=>ranked_of_under (z x m).1 (z x m).2 (t V n x m b)

theorem two_frontier (N) : Ranked (Stages.startTape 2) ↔ FrontierTest N :=
  (run_iff N).trans ((shift_iff N).trans (frontier_iff N))

theorem cofinal_frontier (k N) : CofinalTest k ↔ FrontierTest N :=
  (four_cofinal k).symm.trans (four_iff.symm.trans (two_frontier N))

theorem frontier_bo (t : FrontierTest N) : Ranked AstraA.Named.bo :=
  cofinal_bo ((cofinal_frontier 0 N).mpr t)

#print axioms stock_pick
#print axioms run_iff
#print axioms stock_path
#print axioms ledger_pre
#print axioms stock_eq
#print axioms shift_step
#print axioms shift_iff
#print axioms under_rank
#print axioms frontier_iff
#print axioms two_frontier
#print axioms cofinal_frontier
#print axioms frontier_bo

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
