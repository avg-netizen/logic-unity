import LogicUnity.Lanes.AstraA8.HistoryFreshRelayBoundaryCharge

/-! A literal rewind can enlarge a right shelf, but
this is not automatically a new Fresh obligation.
The previous Real certificate pays every supported
name strictly to the left of the relay head. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {P A B V K J : Pat} {r t : R} {g : ℕ→ℕ}
variable {a x : ℕ}

theorem saved_of_supported_strict_left (u : Unbounded.Real Γ P)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (d : available P r x) (left : x<hd r) :
    x≤2 ∨ x∈Γ := by
  rcases d.2 with sm|⟨z,mz,mx⟩|late
  · exact .inl sm
  · exact u.exposed cut head strict (List.mem_of_mem_take mz) mx left
  omega

/-- A reminted supported terminal also inherits the
older receipt. This proof uses the marked action's
whole supported domain, not its source stamp or a
literal equality to a single initial donor row. -/
theorem fresh_strict_left_needs_rewind
    (u : Unbounded.Real Γ P) (rTag : RowAt (P.length+1) r)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (nativeWidth : t.1.length=6)
    (sup : available P r (History.receiving t))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act r))) g)
    (left : History.receiving t<hd r)
    (v : Valid K) (next : Valid (K++[mapRow (g∘act r) t]))
    (high : 3≤hd (mapRow (g∘act r) t))
    (fit : Fits (mapRow (g∘act r) t) (spanRows K (mapRow (g∘act r) t)))
    (need : History.needsTarget Δ K (mapRow (g∘act r) t)) :
    History.receiving t∈Γ ∧
      g (History.receiving t)∉Δ ∧ g (hd r)∉Δ ∧
        ∀ j∈Γ,History.receiving t≤j → g j∉Δ := by
  let T := mapRow (g∘act r) t
  let x := History.receiving t
  have rHigh := (u.bound head).1
  have zero : (g∘act r) 0=0 := by
    change g (act r 0)=0
    rw [(act_ren rTag rHigh).fix 0 (by decide),move.fix 0 (by decide)]
  have image : History.receiving T=g x := by
    change (t.1.map (g∘act r)).getD 3 0=g x
    rw [RawReplicaCompletion.mapped_getD _ _ zero]
    change g (act r x)=g x
    rw [Loose.fix rTag left]
  obtain ⟨z,mz,ext,late,top⟩ := need
  obtain ⟨_,zrow⟩ := row_mem v (sub_span mz)
  have tw : T.1.length=6 := by simpa only [T,mapRow,List.length_map] using nativeWidth
  have dom := fit.dom _ mz _ (src_mem zrow)
  have row := rowAt_last next
  have y := (History.fresh_image row tw dom ext late).1
  change act T (src z)=History.receiving T at y
  have newer : ∀ z∈Δ,z<g x := by rw [←image,←y];exact top
  change 3≤hd T at high
  change cutLo T<act T (src z) at late
  have bound : 3≤g x := by
    rw [←image,←y]
    have e : hd T≤cutLo T := head_le_cut row.increasing row.step_fits
    omega
  have rep : x∈Γ := (saved_of_supported_strict_left u head cut strict sup left).resolve_left
    (fun small=>by rw [move.fix _ small] at bound;omega)
  have age : g x<g (hd r) := move.lt (.inr (.inl rep)) (.inr (.inl head)) left
  refine ⟨rep,fun m=>(newer _ m).false,fun m=>((newer _ m).trans age).false,?_⟩
  intro j mj hj keep
  have notLt : ¬g j<g x := (move.ren.cmp (.inr (.inl mj)) (.inr (.inl rep))).not.mpr (not_lt.mpr hj)
  exact notLt (newer _ keep)

/-- If the next test retains the relay head receipt,
a strict-left claim of Fresh is impossible, uniformly
over sparse reindexing and supported native reminting. -/
theorem retained_relay_head_no_left_fresh
    (u : Unbounded.Real Γ P) (rTag : RowAt (P.length+1) r)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (nativeWidth : t.1.length=6)
    (sup : available P r (History.receiving t))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act r))) g)
    (left : History.receiving t<hd r) (kept : g (hd r)∈Δ)
    (v : Valid K) (next : Valid (K++[mapRow (g∘act r) t]))
    (high : 3≤hd (mapRow (g∘act r) t))
    (fit : Fits (mapRow (g∘act r) t) (spanRows K (mapRow (g∘act r) t))) :
    ¬History.needsTarget Δ K (mapRow (g∘act r) t) :=
  fun need=>(fresh_strict_left_needs_rewind u rTag head cut strict nativeWidth sup move
    left v next high fit need).2.2.1 kept

/-- A same-head Fresh continuation that retains the
relay head or its lower receipts must spend the old same-head
budget when exposed as a prefix of the exact write.
It cannot use the strict-left reset arm at all. -/
theorem retained_same_head_fresh_spends
    (vA : Valid A) (v : Valid (A++B)) (vr : Valid (A++B++[r]))
    (high : 3≤a) (ahead : a<hd r) (head : hd t=a)
    (gap : HeadGap B a (hd r)) (rWidth : r.1.length=6) (rStep : r.2=3)
    (recv : A.length<History.receiving r)
    (fit : Fits r (spanRows (A++B) r))
    (out : Valid ((A++B)++(spanRows (A++B) r).map (mapRow (act r))))
    (pre : J++[mapRow (act r) t]<+:(A++B)++(spanRows (A++B) r).map (mapRow (act r)))
    (mt : t∈spanRows (A++B) r)
    (paid : Unbounded.Real Γ (A++B)) (rHead : hd r∈Γ) (rCut : cutLo r∈Γ)
    (widthT : t.1.length=6) (stepT : t.2=2)
    (move : SparseMove Γ ((A++B).length+1) ((V++[t]).map (mapRow (act r))) g)
    (keep : g (hd r)∈Δ ∨ (lowerSaved Γ r).map g ⊆ Δ)
    (vK : Valid K) (next : Valid (K++[mapRow (g∘act r) t]))
    (tHigh : 3≤hd (mapRow (g∘act r) t))
    (tFit : Fits (mapRow (g∘act r) t) (spanRows K (mapRow (g∘act r) t)))
    (fresh : History.needsTarget Δ K (mapRow (g∘act r) t)) :
    sameHeadRight a (cutHi (mapRow (act r) t)) J<sameHeadRight a (cutLo r) A := by
  have e := same_head_bounce_spends_or_strict_left vA v vr high ahead head gap rWidth
    rStep recv fit out pre mt
  apply e.resolve_right
  intro rewind
  have upper := step_two_target_eq_upper widthT stepT
  obtain ⟨_,rt⟩ := row_mem v (sub_span mt)
  have mem : History.receiving t∈t.1 := by
    rw [upper]
    exact end_mem (by have := rt.step_pos;omega) (by have := rt.step_fits;omega)
  have sup : available (A++B) r (History.receiving t) :=
    ⟨fit.dom _ mt _ mem,.inr (.inl ⟨t,mt,mem⟩)⟩
  have lt : hd r<cutLo r := by
    have ar : arity r=1 := by unfold arity;omega
    have j := (named (rowAt_last vr) (j:=0) (by omega : 0<arity r)).2.1
    rwa [←head_getD] at j
  have left := upper.trans_lt rewind.1
  have debt := fresh_strict_left_needs_rewind paid (rowAt_last vr) rHead rCut lt widthT sup
    move left vK next tHigh tFit fresh
  rcases keep with head|lower
  · exact debt.2.2.1 head
  have mem : History.receiving t∈lowerSaved Γ r :=
    List.mem_filter.mpr ⟨debt.1,decide_eq_true left⟩
  exact debt.2.1 (lower (List.mem_map_of_mem mem))

/-- A hypothetical bad strict-left call with the
retained receipts belongs to ordinary paid descent,
not the Fresh debt case. The smaller obstruction
keeps all its current paid names, up to an order
preserving sparse reindexing. -/
theorem retained_left_obstruction_descends
    (u : Unbounded.Real Γ P) (rTag : RowAt (P.length+1) r)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (nativeWidth : t.1.length=6)
    (sup : available P r (History.receiving t))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act r))) g)
    (left : History.receiving t<hd r)
    (keep : g (hd r)∈Δ ∨ (lowerSaved Γ r).map g ⊆ Δ)
    (o : Unbounded.Obstruction Δ K (mapRow (g∘act r) t))
    (hz : Horizon Δ (mapRow (g∘act r) t)) :
    ∃ k Z s, Unbounded.Carries Δ k ∧ Unbounded.Obstruction (Δ.map k) Z s ∧
      Horizon (Δ.map k) s ∧ weight (Δ.map k) s<weight Δ (mapRow (g∘act r) t) := by
  apply o.descend_labeled hz
  rintro ⟨z,mz,outside,later,notPaid⟩
  have high := o.moving.1
  have row := rowAt_last o.2.2.tape.1
  have fit := bad_fit o.2.2.tape.1 o.2.2.pre o.2.2.start o.2.2.fail high
  have h : hd (mapRow (g∘act r) t)≤cutLo (mapRow (g∘act r) t) :=
    head_le_cut row.increasing row.step_fits
  have mem := (act_old row outside (by omega) (by omega)).2
  have gt : 3≤act (mapRow (g∘act r) t) (src z) := by omega
  have grown : History.needsTarget Δ K (mapRow (g∘act r) t) :=
    ⟨z,mz,outside,later,hz _ mem gt notPaid⟩
  have owed := fresh_strict_left_needs_rewind u rTag head cut strict nativeWidth sup move
    left o.2.2.pre o.2.2.tape.1 high fit grown
  rcases keep with relay|lower
  · exact owed.2.2.1 relay
  have m : History.receiving t∈lowerSaved Γ r :=
    List.mem_filter.mpr ⟨owed.1,decide_eq_true left⟩
  exact owed.2.1 (lower (List.mem_map_of_mem m))

#print axioms saved_of_supported_strict_left
#print axioms fresh_strict_left_needs_rewind
#print axioms retained_same_head_fresh_spends
#print axioms retained_left_obstruction_descends

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
