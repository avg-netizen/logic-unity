import LogicUnity.Lanes.AstraA7.TwoBO
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem bare_step (n : ℕ) :
    Floor.bare (n+1+1) = Floor.bare (n+1) ++ Named.pair (5+2*n) := by
  rw [Floor.bare,Named.pairs,←List.append_assoc,show 3+2*(n+1)=5+2*n by omega];rfl

theorem bare_under (n : ℕ) :
    Under Floor.F (Floor.bare n) ∧ Valid (Floor.bare n) ∧ Stable (Floor.bare n) := by
  have pre : ∀ k,n≤k → Floor.bare n <+: Floor.bare k := by
    intro k l
    induction l with
    | refl => simp
    | step _ ih =>
      apply ih.trans
      unfold Floor.bare
      rw [Named.pairs,←List.append_assoc]
      exact List.prefix_append ..
  have e : rawStep Floor.F n=some (Floor.bare (2^(n+1))) := by
    erw [rawStep,show Raw.case Floor.F=.limit by decide];exact Floor.spread _
  have v : Valid Floor.F := valid_iff_syntax.mpr (by decide)
  have s : Stable Floor.F := stable_of_local (by decide)
  have b : base <+: Floor.bare n := List.prefix_append ..
  have k := pre (2^(n+1)) (by have := Nat.lt_two_pow_self (n:=n+1);omega)
  have w := raw_call_valid v e
  exact ⟨.pre (.step .self ⟨n,e⟩) k b,w.prefix b k,stable_prefix w (raw_stable v s ⟨n,e⟩) k⟩

theorem bare_call (n : ℕ) :
    (Floor.bare (n+1)).length+1=5+2*n ∧
    M (Floor.bare (n+1+1))=some (top (Floor.bare (n+1)) (5+2*n)) := by
  have len (i) : (Named.pairs 3 i).length=2*i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [Named.pairs,Named.pair,ih];omega
  have ad : (Floor.bare (n+1)).length+1=5+2*n := by simp [Floor.bare,base,len];omega
  have roots (i) : PairMoves.RootSuitable (Named.pairs 3 i) := by
    induction i with
    | zero => simp [PairMoves.RootSuitable,Named.pairs]
    | succ i ih =>
      intro r hr su
      rw [Named.pairs,List.mem_append] at hr
      rcases hr with hr|hr
      · exact ih _ hr su
      simp [Named.pair] at hr
      rcases hr with rfl|rfl
      · exact ⟨_,rfl⟩
      · simp [suitable] at su
  refine ⟨ad,?_⟩
  rw [bare_step,show Named.pair (5+2*n)=[rt (5+2*n)]++[Stages.pair 2 (5+2*n) (5+2*n+1)] by rfl,
    ←List.append_assoc]
  exact PairMoves.first (by omega) ad (roots _)

theorem bare_probe (r : Ranked (Floor.bare (n+1))) :
    Ranked (Floor.bare (n+1+1)) ↔ Probe (Floor.bare (n+1)) (5+2*n) := by
  obtain ⟨_,v,s⟩ := bare_under (n+1+1)
  obtain ⟨ad,m⟩ := bare_call n
  rw [bare_step] at v s m ⊢
  exact pair_iff (by omega) ad r v s m

theorem probe_iff (r : Ranked (paired n)) :
    Probe (paired n) (5+2*n) ↔ Probe (Floor.bare (n+1)) (5+2*n) := by
  have x := (exists_congr (Floor.paired_iff n)).mp r
  rw [←paired_probe r,←bare_probe x]
  exact exists_congr (Floor.paired_iff _)

def FloorTest := ∀ n,Ranked (Floor.bare (n+1)) → Probe (Floor.bare (n+1)) (5+2*n)

theorem floor_test : Ranked Named.bo ↔ FloorTest := by
  rw [bo_test]
  constructor
  · intro g n r
    have x := (exists_congr (Floor.paired_iff n)).mpr r
    exact (probe_iff x).mp (g n x)
  exact fun g n r=>(probe_iff r).mpr (g n ((exists_congr (Floor.paired_iff n)).mp r))

theorem floor_cap (n : ℕ) : Under Floor.F (top (Floor.bare (n+1)) (5+2*n)) ∧
    Raw.case (top (Floor.bare (n+1)) (5+2*n))=.M := by
  obtain ⟨u,v,s⟩ := bare_under (n+1+1)
  obtain ⟨ad,m⟩ := bare_call n
  let h := 5+2*n
  have eq : Floor.bare (n+1+1)=Floor.bare (n+1)++[rt h]++[Stages.pair 2 h (h+1)] := by
    rw [bare_step,List.append_assoc];rfl
  rw [eq] at u v s m
  have w : Valid (Floor.bare (n+1)++[rt h]) := by
    have q := v.dropLast (by simp;omega)
    simpa using q
  have ca := can_move (rowAt_last v) (show 2≤h by unfold h;omega) w
    (by intro z;rw [M,z] at m;contradiction)
  have e : StepR rawStep _ _ := ⟨0,by erw [rawStep,ca];exact m⟩
  have p : Floor.bare (n+1) <+: seat (Floor.bare (n+1)) h :=
    (List.prefix_append ..).trans (List.prefix_append ..)
  have sz : (seat (Floor.bare (n+1)) h).length+1=h+2 := by simp [seat,h];omega
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ 5+2*n=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  exact ⟨.step u e,(big_copy ad p sz (M_valid v m) (raw_stable v s e) (.inl shape)).1⟩

#print axioms bare_step
#print axioms bare_under
#print axioms bare_call
#print axioms bare_probe
#print axioms probe_iff
#print axioms floor_test
#print axioms floor_cap
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

