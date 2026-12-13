import LogicUnity.Lanes.AstraA7.OrbitCapTable
import LogicUnity.Lanes.AstraA7.OrbitStackInterval

/-! An actual cap can read an arbitrarily thick interval
of a saved stack and rebuild its intervening frames in
the new world. The exact cap table, rather than a list of
hand-coded width rules, transports the donor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA

variable {l o : Site} {S K V Z : Pat} {i j n : ℕ} {t : R}

/-- Extract the row interval *and* the stack produced
when it is transported. Intermediate saved frames are
not lost merely because the read crosses them. -/
theorem levels.interval_world_replay (H I B : List ℕ)
    (w : levels n l (H++j::(I++i::B)) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧ StackPortable l B i D ∧
    ∀ o f,Across l o f → Tail i f → o.c < f i → (∀ a∈B,f a < f i) →
      ∀ K,o.c+K.length=f i → levels B.length o (B.map f) K →
        levels (I++i::B).length o ((I++i::B).map f) (K++tr f D) := by
  obtain ⟨F,pre,q⟩ := w.drop_newer H
  change levels ((I++i::B).length+1) l (j::(I++i::B)) F at q
  obtain ⟨_,_,P,T,rfl,pin,v,_⟩ := q
  obtain ⟨A,D,rfl,ai,seed,pos,replay⟩ := v.join_from_replay I B
  have go : Allows (levels B.length) l B i D :=
    ⟨pos,fun o f a t ci low K ad k=>(replay o f a t ci low K ad k).rich.get⟩
  have cert := v.order_data
  have im : i∈I++i::B := by simp
  have below : ∀ a∈B,a < i := (List.pairwise_cons.mp (List.pairwise_append.mp cert.2.1).2.1).1
  refine ⟨A,D,(List.prefix_append ..).trans pre,ai,?_,allows_stack_portable seed go (cert.2.2 _ im) below ai,replay⟩
  rw [List.length_append] at pin
  omega

private theorem interval_unique {P D Z : Pat} {t : R}
    (pre : P++D<+:Z) (lo : cutLo t=P.length+1)
    (hi : cutHi t=P.length+D.length+1) : spanRows Z t=D := by
  unfold spanRows
  obtain ⟨Q,e⟩ := pre
  rw [lo,hi,←e,show P.length+1-1=P.length by omega,
    show P.length+D.length+1-(P.length+1)=D.length by omega,
    List.append_assoc,List.drop_left,List.take_left]

private theorem cap_M_case {Z D : Pat} {t : R} (zn : 2  ≤  Z.length) (big : 7  ≤  t.1.length)
    (cp : copied (Z++[t])=some (Z++tr (CapMap t) D)) :
    Raw.case (Z++[t])=.M := by
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
    cp,if_neg (by simp),kind_concat (by omega)]
  obtain ⟨s,l⟩ := t
  have no6 : s.length≠6 := by change 7 ≤ s.length at big;omega
  have no5 : s.length≠5 := by change 7 ≤ s.length at big;omega
  simp [no6,no5]

/-- Bridge the proved table to the self-sampling interpreter:
the cap returns both a literal rank-neutral branch and the
replayed stack at the recipient. Neither a fixed arity nor
an exact old row snapshot is used. -/
theorem reattach_saved_interval (H I B : List ℕ)
    (w : levels n l (H++j::(I++i::B)) S)
    (prior : V++S<+:Z) (atSite : V.length+1=l.c)
    (v : Valid (Z++[t])) (s : Stable Z) (wide : 7 ≤ t.1.length)
    (lo : cutLo t=i) (hi : cutHi t=j) (hdEq : hd t=l.h)
    (keys : ∀ a∈l.h::l.b::l.c::B,a∈t.1)
    (m : Across l o (CapMap t))
    (seed : levels B.length o (B.map (CapMap t)) K)
    (newPos : o.c+K.length=Z.length+1)
    (ok : ExternalStops t Z (spanRows Z t)) :
    ∃ D,spanRows Z t=D ∧
      Branch (Z++[t]) (fun _=>Z++tr (CapMap t) D) ∧
      levels (I++i::B).length o ((I++i::B).map (CapMap t)) (K++tr (CapMap t) D) := by
  obtain ⟨A,D,inside,ai,ij,portable,replay⟩ := w.interval_world_replay H I B
  let U := V++A
  have fit : U.length+1=i := by simp only [U,List.length_append];omega
  have pref : U++D<+:Z := by
    change V++A++D<+:Z
    rw [List.append_assoc]
    exact ((List.prefix_append_right_inj _).mpr inside).trans prior
  have atLo : cutLo t=U.length+1 := lo.trans fit.symm
  have atHi : cutHi t=U.length+D.length+1 := by omega
  have sp := interval_unique pref atLo atHi
  have contains := pref.trans (List.prefix_append Z [t])
  have before := w.order_data
  have im : i∈H++j::(I++i::B) := by simp
  have late : l.c < i := before.2.2 _ im
  have away : ∀ a∈B,a < i := by
    have cut := (List.pairwise_cons.mp (List.pairwise_append.mp before.2.1).2.1).2
    exact (List.pairwise_cons.mp (List.pairwise_append.mp cut).2.1).1
  have ij0 : i < j := by
    have cut := (List.pairwise_cons.mp (List.pairwise_append.mp before.2.1).2.1).1
    exact cut _ (by simp)
  have vv : Valid (U++D) :=
    v.prefix (List.prefix_of_prefix_length_le v.starts contains
      (by simp only [List.length_append,show base.length=2 from rfl];have := l.ord.2.2;omega)) contains
  have ks : AdmittedBody t D := by
    intro r hr a ar
    have bound := valid_suffix_bounds vv rfl fit r hr a ar
    refine ⟨by omega,?_⟩
    rcases portable r hr a ar with p|rfl|rfl|rfl|p|p
    · exact .inl (hdEq ▸ p)
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp [p])))
    · exact .inr (.inr (lo ▸ p))
  have oldPos : 3 ≤ cutLo t := by have := l.ord.2.2;omega
  have cp := actual_table_copy pref atLo atHi oldPos ks v
  have move := (cap_replay_iff pref atLo atHi oldPos ks v s).mpr (sp ▸ ok)
  have zn : 2  ≤  Z.length := by have h := pref.length_le;simp only [List.length_append] at h;omega
  have cas := cap_M_case zn wide cp
  have row := rowAt_last v
  have tails := table_tail row
  have fI : CapMap t i=Z.length+1 := lo ▸ tails.1
  have strict {a : ℕ} (ac : a∈t.1) (below : a < i) : CapMap t a < CapMap t i :=
    apEntry_strict row.increasing row.step_pos row.step_fits below
      (actual_table_entry ⟨by omega,.inr (.inl ac)⟩)
      (actual_table_entry ⟨by omega,.inr (.inr lo.le)⟩)
  have lt : o.c < CapMap t i := m.c ▸ strict (keys _ (by simp)) late
  have y := replay o (CapMap t) m (lo ▸ tails.2) lt
    (fun a ha=>strict (keys _ (by simp [ha])) (away _ ha)) K (fI.symm ▸ newPos) seed
  refine ⟨D,sp,⟨fun _=>.single ⟨0,by simp [rawStep,cas,move]⟩,?_⟩,y⟩
  exact (Two.transRank cas move).trans ⟨fun z _=>z,fun z=>z 0⟩

#print axioms levels.interval_world_replay
#print axioms reattach_saved_interval
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
