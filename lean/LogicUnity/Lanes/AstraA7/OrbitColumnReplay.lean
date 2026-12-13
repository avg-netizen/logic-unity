import LogicUnity.Lanes.AstraA7.OrbitRootEdgeMap

/-! The same native replay theorem closes balanced reads
and excess returns. In the latter, the old upper endpoint
is also the first new receiver name. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {V S U K : Pat} {H B C J : List ℕ} {i j p n : ℕ}

def columnNames (l : Site) (L : List ℕ) : Row := [l.h,l.b,l.c]++L.reverse

theorem columnNames_move {f : ℕ→ℕ} (a : Across l o f) (L : List ℕ) :
    (columnNames l L).map f=columnNames o (L.map f) := by
  simp [columnNames,a.h,a.b,a.c,List.map_reverse]

theorem columnNames_image {f : ℕ→ℕ} (u : (columnNames l B).map f=columnNames o C) :
    f l.h=o.h ∧ f l.b=o.b ∧ f l.c=o.c ∧ B.map f=C := by
  simp only [columnNames,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.cons.injEq] at u
  exact ⟨u.1,u.2.1,u.2.2.1,(List.reverse_inj.mp (by simpa [List.map_reverse] using u.2.2.2))⟩

private theorem keep_edge {Z U : Pat} {i j : ℕ} (pr : U<+:Z)
    (pos : 0 < i) (bnd : i≤U.length) (old : predecessor U i=j) :
    predecessor Z i=j := by
  obtain ⟨W,eq⟩ := pr
  unfold predecessor at *
  rwa [←eq,List.getD_append _ _ _ _ (by omega)]

/-- The interpretation accepts the actual table, not a
particular layout. Only its older-name columns and
cuts need to be identified. -/
theorem rooted_table_replay
    (w : rooted n l (H++j::i::B) S) (recv : rooted C.length o C K)
    (pre : V++S<+:U++K) (oldPin : V.length+1=l.c) (newPin : U.length+1=o.c)
    (size : B.length=C.length) (t : Row×ℕ)
    (v : Valid (U++K++[t])) (s : Stable (U++K))
    (wide : 7≤t.1.length) (lo : cutLo t=i) (hi : cutHi t=j) (hdEq : hd t=l.h)
    (bind : (columnNames l B).map (CapMap t)=columnNames o C)
    (names : ∀ u∈columnNames l B,u∈t.1)
    (prior : ∀ g : ℕ→ℕ,(∀ u,u < l.h → g u=u) → Prior l o g) :
    ∃ D, spanRows (U++K) t=D ∧ Branch (U++K++[t]) (fun _=>U++K++tr (CapMap t) D) ∧
      rooted (B.length+1) o (CapMap t i::C) (K++tr (CapMap t) D) := by
  let Z := U++K
  obtain ⟨fh,fb,fc,ff⟩ := columnNames_image bind
  have Eold := (rooted_edges w oldPin pre).drop H
  have e : Edges Z l.c B := Eold.2.2
  have er : Edges Z o.c C := rooted_edges recv newPin (List.prefix_refl _)
  have new : Edges Z o.c (B.map (CapMap t)) := ff.symm ▸ er
  have oldRich := ((rooted_usable _).rich w)
  have oldA : predecessor Z l.c=l.b :=
    keep_edge pre (by have := l.ord.2.2;omega)
      (by have := oldRich.pos;simp only [List.length_append];omega)
      (oldRich.get.anchor.predecessor oldPin)
  have newA : predecessor Z o.c=o.b := ((rooted_usable _).rich recv).get.anchor.predecessor newPin
  have fit : ∀ u∈l.h::l.b::l.c::B,u∈t.1 := by
    intro u hu
    apply names
    simp only [columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at hu ⊢
    tauto
  have oOrd := rooted_order w
  have xOrd := (List.pairwise_append.mp oOrd.2.1).2.1
  have lc := oOrd.2.2 j (by simp)
  have small (u : ℕ) (m : u∈l.h::l.b::l.c::B) : Admitted t u := by
    refine ⟨?_,.inr (.inl (fit _ m))⟩
    rw [hi]
    have lr := l.ord
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · omega
    · omega
    · omega
    · have chain := (List.pairwise_cons.mp xOrd).1
      exact (chain _ (by simp [m])).le
  have stops : NamedStops t Z (l.c::B) :=
    named_of_rooted_edges fc fb oldA newA e new (small _ (by simp))
      (fun y h=>small _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have across : Across l o (CapMap t) :=
    ⟨prior _ (fun _ h=>by rw [CapMap,if_pos (hdEq.symm ▸ h)]),fh,fb,fc⟩
  have seed : rooted B.length o (B.map (CapMap t)) K := by rw [ff,size];exact recv
  obtain ⟨D,ds,branch,next⟩ := reattach_rooted_interval H [] B w pre oldPin
    v s wide lo hi hdEq fit across seed (by simp only [Z,List.length_append];omega) stops
  rw [List.nil_append,List.length_cons,List.map_cons,ff] at next
  exact ⟨D,ds,branch,next⟩

theorem rooted_column_replay
    (w : rooted n l (H++j::i::B) S) (recv : rooted C.length o C K)
    (pre : V++S<+:U++K) (oldPin : V.length+1=l.c) (newPin : U.length+1=o.c)
    (size : B.length=C.length) (upper : j=J.headD o.h)
    (t : Row×ℕ) (layout : t=columns (columnNames l B) (columnNames o C) i J p)
    (v : Valid (U++K++[t])) (s : Stable (U++K))
    (prior : ∀ g : ℕ→ℕ,(∀ u,u < l.h → g u=u) → Prior l o g) :
    ∃ D, spanRows (U++K) t=D ∧ Branch (U++K++[t]) (fun _=>U++K++tr (CapMap t) D) ∧
      rooted (B.length+1) o (CapMap t i::C) (K++tr (CapMap t) D) := by
  have ln : (columnNames l B).length=(columnNames o C).length := by simp [columnNames,size]
  have map : (columnNames l B).map (CapMap t)=columnNames o C := by
    rw [layout]
    exact columns_image _ _ _ _ _ ln (layout ▸ (rowAt_last v).increasing)
  have hdEq : hd t=l.h := by rw [layout,columns_head _ _ _ _ _ (by simp [columnNames])];rfl
  have lo : cutLo t=i := by rw [layout,columns_cutLo _ _ _ _ _ ln]
  have hi : cutHi t=j := by
    rw [layout,columns_cutHi _ _ _ _ _ ln (by simp [columnNames]),upper]
    rfl
  have wide : 7≤t.1.length := by
    rw [layout,columns_width _ _ _ _ _ ln]
    simp [columnNames];omega
  have names : ∀ u∈columnNames l B,u∈t.1 := by
    intro u m
    rw [layout,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  exact rooted_table_replay w recv pre oldPin newPin size t v s wide lo hi hdEq map names prior

#print axioms rooted_table_replay
#print axioms rooted_column_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
