import LogicUnity.Lanes.AstraA8.HistoryPayment

/-! Paying one genuine width-six receiver reduces an arbitrary donor
obstruction to the old support descent, provided the intervening cut
endpoint is also saved. The support decrease is relative to that enlarged
world; it is not a measure on successive enlargements. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ Δ : List ℕ} {W : Pat} {q : R} {n x : ℕ}

theorem needs_missing (h : needsTarget Γ W q) : Missing Γ W q := by
  obtain ⟨t,m,ext,late,above⟩ := h
  exact ⟨t,m,ext,late,fun h=>Nat.lt_irrefl _ (above _ h)⟩

theorem before_receiver (r : RowAt n q) (width : q.1.length=6)
    (mem : x∈q.1) (bound : x<receiving q) :
    x≤cutLo q ∨ q.2=3 ∧ x=cutHi q := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  have j3 : j<3 := by
    by_contra! ge
    rw [receiving,List.getD_eq_getElem _ _ (by omega : 3<q.1.length)] at bound
    rcases ge.eq_or_lt with same|less
    · subst j;omega
    have h := (List.pairwise_iff_getElem.mp r.increasing) 3 j (by omega) hj less
    omega
  have st : q.2=2∨q.2=3 := by
    have h := r.step; unfold StepAllowed at h;omega
  have mono (k : ℕ) (lk : k<q.1.length) (h : j≤k) : q.1[j]≤q.1[k] := by
    rcases h.eq_or_lt with eq|lt
    · subst k;exact le_rfl
    exact (List.pairwise_iff_getElem.mp r.increasing _ _ hj lk lt).le
  rcases st with a|b
  · have e : cutLo q=q.1.getD 2 0 := by unfold cutLo fromEnd;rw [a,width]
    rw [e,List.getD_eq_getElem _ _ (by omega : 2<q.1.length)]
    exact .inl (mono 2 (by omega) (by omega))
  by_cases h : j≤1
  · have e : cutLo q=q.1.getD 1 0 := by unfold cutLo fromEnd;rw [b,width]
    rw [e,List.getD_eq_getElem _ _ (by omega : 1<q.1.length)]
    exact .inl (mono 1 (by omega) h)
  have eq : j=2 := by omega
  subst j
  have e : cutHi q=q.1.getD 2 0 := by unfold cutHi fromEnd;rw [b,width]
  rw [e,List.getD_eq_getElem _ _ (by omega : 2<q.1.length)]
  exact .inr ⟨b,rfl⟩

theorem horizon_paid (r : RowAt n q) (width : q.1.length=6) (hi : 3≤hd q)
    (save : Saved Γ q) (z : Horizon Γ q) (between : q.2=3 → cutHi q∈Γ) :
    Horizon (receiving q::Γ) q := by
  intro y m l absent x mx
  have old : y∉Γ := fun h=>absent (List.mem_cons_of_mem _ h)
  rcases List.mem_cons.mp mx with rfl|mem
  · by_contra! ge
    have neq : y≠receiving q := fun e=>absent (e.symm ▸ List.mem_cons_self ..)
    have lt : y<receiving q := by omega
    rcases before_receiver r width m lt with below|⟨a,b⟩
    · apply old
      apply save _ m l
      rwa [src,if_neg (by omega)]
    exact old (b.symm ▸ between a)
  exact z _ m l old _ mem

theorem Obstruction.paid_descent_traced (o : Obstruction Γ W q) (h : needsTarget Γ W q)
    (world : Real Δ W) (incl : receiving q::Γ ⊆ Δ) (z : Horizon Δ q) :
    ∃ g Y r, Move (W.length+1) g ∧ Obstruction (Δ.map g) Y r ∧
      Horizon (Δ.map g) r ∧ weight (Δ.map g) r < weight Δ q ∧ Boundary Δ W q g Y r := by
  have high := o.moving.1
  have ⟨width,cs⟩ := o.wide (needs_missing h)
  have s := o.2.2.six
  have pay := targets_paid o.1 s o.2.1 high width (copyFits s high cs) h
  have save : Saved Δ q :=
    fun x m lo upper=>incl (List.mem_cons_of_mem _ (o.2.1 x m lo upper))
  have obj : Obstruction Δ W q := ⟨world,save,o.2.2⟩
  apply obj.descend_traced z
  rintro ⟨t,mt,external,late,unpaid⟩
  obtain ⟨_,row⟩ := row_mem o.2.2.pre (sub_span mt)
  have big : 3≤src t := by
    by_contra! lt
    have e := Loose.fix (rowAt_last s.1) (show src t<hd q by omega)
    omega
  exact unpaid (incl (pay _ mt _ (src_mem row) big external))

theorem Obstruction.paid_descent_map (o : Obstruction Γ W q) (h : needsTarget Γ W q)
    (world : Real Δ W) (incl : receiving q::Γ ⊆ Δ) (z : Horizon Δ q) :
    ∃ g Y r, Move (W.length+1) g ∧ Obstruction (Δ.map g) Y r ∧
      Horizon (Δ.map g) r ∧ weight (Δ.map g) r < weight Δ q := by
  obtain ⟨g,Y,r,mv,b,hz,lt,_⟩ := o.paid_descent_traced h world incl z
  exact ⟨g,Y,r,mv,b,hz,lt⟩

theorem Obstruction.paid_descent (o : Obstruction Γ W q) (h : needsTarget Γ W q)
    (world : Real Δ W) (incl : receiving q::Γ ⊆ Δ) (z : Horizon Δ q) :
    ∃ Ξ Y r, Obstruction Ξ Y r ∧ Horizon Ξ r ∧ weight Ξ r < weight Δ q := by
  obtain ⟨g,Y,r,_,b,hy,lt⟩ := o.paid_descent_map h world incl z
  exact ⟨Δ.map g,Y,r,b,hy,lt⟩

/-- For a step-two caller adding its fourth entry is the only payment.
For step three this conclusion needs the upper cut already saved. -/
theorem Obstruction.reclaim_descent (o : Obstruction Γ W q) (h : needsTarget Γ W q)
    (z : Horizon Γ q) (recv : CertifiedReceiver Γ W q) (between : q.2=3 → cutHi q∈Γ) :
    ∃ Ξ Y r, Obstruction Ξ Y r ∧ Horizon Ξ r ∧ weight Ξ r < weight (receiving q::Γ) q := by
  obtain ⟨width,cs⟩ := o.wide (needs_missing h)
  have s := o.2.2.six
  have high := o.moving.1
  have a := targetData o.1 s o.2.1 high width (copyFits s high cs) h
  have w := (o.1.saveAbove (right_prefix o.1 s) a.target_hi a.target_le a.target_new).mpr recv
  exact o.paid_descent h w (fun _ m=>m)
    (horizon_paid (rowAt_last s.1) width high o.2.1 z between)

#print axioms needs_missing
#print axioms before_receiver
#print axioms horizon_paid
#print axioms Obstruction.paid_descent
#print axioms Obstruction.reclaim_descent

/-- Recover the missing target's aperture from the actual donor occurrence;
the caller's saved horizon then puts that aperture above every save. -/
theorem need_of_missing (o : Obstruction Γ W q) (z : Horizon Γ q) (m : Missing Γ W q) :
    needsTarget Γ W q := by
  obtain ⟨width,cs⟩ := o.wide m
  have h := o.moving.1
  have row := rowAt_last o.2.2.six.1
  have fit := copyFits o.2.2.six h cs
  obtain ⟨t,mt,ext,late,no⟩ := m
  obtain ⟨_,v⟩ := row_mem o.2.2.pre (sub_span mt)
  have eq := (fresh_image row width (fit.dom _ mt _ (src_mem v)) ext late).1
  have entry : q.1.getD 3 0∈q.1 := by
    rw [List.getD_eq_getElem _ _ (by omega : 3<q.1.length)]
    exact List.getElem_mem _
  refine ⟨t,mt,ext,late,?_⟩
  apply z _ (eq.symm ▸ entry) _ no
  have lo : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  omega

/-- An affordable receiver exposes another missing receiver. The old
world is transported injectively and the new aperture is strictly beyond
the transported address of the receiver just paid for. -/
theorem Obstruction.escalate (o : Obstruction Γ W q) (h : Missing Γ W q)
    (z₀ : Horizon Γ q) (world : Real Δ W) (incl : receiving q::Γ ⊆ Δ) (z : Horizon Δ q) :
    ∃ g Y r, StrictMono g ∧ Obstruction (Δ.map g) Y r ∧ Horizon (Δ.map g) r ∧
      Missing (Δ.map g) Y r ∧ g (receiving q)<receiving r ∧
      weight (Δ.map g) r<weight Δ q := by
  obtain ⟨g,Z,t,mv,a,hz,lt⟩ := o.paid_descent_map (need_of_missing o z₀ h) world incl z
  obtain ⟨f,Y,r,mono,_,b,hy,missing,le⟩ := a.escape_map hz
  have qd : receiving q∈Δ := incl (List.mem_cons_self ..)
  have label : f (g (receiving q))∈(Δ.map g).map f :=
    List.mem_map_of_mem (List.mem_map_of_mem qd)
  have top := need_of_missing b hy missing
  have width := (b.wide missing).1
  have sz := b.2.2.six
  have hi := b.moving.1
  have d := targetData b.1 sz b.2.1 hi width (copyFits sz hi (b.wide missing).2) top
  refine ⟨f∘g,Y,r,mono.comp mv.mono,?_⟩
  rw [←List.map_map]
  exact ⟨b,hy,missing,d.target_new _ label,le.trans_lt lt⟩

def AllAffordable :=
  ∀ Γ W q, Obstruction Γ W q → Horizon Γ q → Missing Γ W q →
    ∃ Δ, Real Δ W ∧ receiving q::Γ ⊆ Δ ∧ Horizon Δ q

theorem failed_six_has_missing (fail : ¬ LateClosure Six) :
    ∃ Γ W q, Obstruction Γ W q ∧ Horizon Γ q ∧ Missing Γ W q := by
  have no : ¬ Fresh := fun h=> fail (fresh_iff.mpr h)
  unfold Fresh at no
  push Not at no
  obtain ⟨Γ,W,q,u,save,z,s,_,_,_,need,rank⟩ := no
  have fr : Failure W q := ⟨(right_prefix u s).1,s,u.base.2,
    fun x=>rank ((ranked_iff_acc s.1).mpr x)⟩
  exact ⟨Γ,W,q,⟨u,save,fr⟩,z,needs_missing need⟩

/-- If every demand can be afforded, failure is not confined to a fixed
receiver band. It forces missing receiver addresses past every bound. -/
theorem failure_unbounded_receivers (aff : AllAffordable) (fail : ¬ LateClosure Six) (N : ℕ) :
    ∃ Γ W q, Obstruction Γ W q ∧ Horizon Γ q ∧ Missing Γ W q ∧ N≤receiving q := by
  induction N with
  | zero =>
    obtain ⟨Γ,W,q,o,z,m⟩ := failed_six_has_missing fail
    exact ⟨Γ,W,q,o,z,m,Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨Γ,W,q,o,z,m,le⟩ := ih
    obtain ⟨Δ,u,incl,hz⟩ := aff _ _ _ o z m
    obtain ⟨g,Y,r,mono,b,hy,m',j,_⟩ := o.escalate m z u incl hz
    have inc : receiving q≤g (receiving q) := mono.id_le (receiving q)
    exact ⟨Δ.map g,Y,r,b,hy,m',by omega⟩

#print axioms need_of_missing
#print axioms Obstruction.escalate
#print axioms failed_six_has_missing
#print axioms failure_unbounded_receivers


theorem Real.saved_nodup (u : Real Γ W) : Γ.Nodup := by
  induction Γ generalizing W with
  | nil => exact List.nodup_nil
  | cons a Γ ih =>
    have r := pushed.mp u
    refine List.nodup_cons.mpr ⟨?_,ih r.1⟩
    intro m
    have b := (r.2.2.2.1.bound m).2
    rw [List.length_take] at b
    have p := r.2.1
    omega

theorem added_save {Γ Δ : List ℕ} {W : Pat} {q : R}
    (u : Real Γ W) (new : ∀ z∈Γ, z<receiving q) (incl : receiving q::Γ ⊆ Δ) :
    Γ.length<Δ.length := by
  have nd : (receiving q::Γ).Nodup :=
    List.nodup_cons.mpr ⟨fun m=>Nat.lt_irrefl _ (new _ m),u.saved_nodup⟩
  have s : (receiving q::Γ).toFinset ⊆ Δ.toFinset :=
    fun _ h=>List.mem_toFinset.mpr (incl (List.mem_toFinset.mp h))
  have le := (List.toFinset_card_of_nodup nd).symm.trans_le
    ((Finset.card_le_card s).trans (List.toFinset_card_le Δ))
  simpa using le

/-- A failing clean graph with universally affordable receivers must have
obstructions with arbitrarily many live saves, not just large tapes. -/
theorem failure_unbounded_saves (aff : AllAffordable) (fail : ¬ LateClosure Six) (N : ℕ) :
    ∃ Γ W q, Obstruction Γ W q ∧ Horizon Γ q ∧ Missing Γ W q ∧
      N≤receiving q ∧ N≤Γ.length := by
  induction N with
  | zero =>
    obtain ⟨Γ,W,q,o,z,m⟩ := failed_six_has_missing fail
    exact ⟨Γ,W,q,o,z,m,Nat.zero_le _,Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨Γ,W,q,o,z,m,le,sz⟩ := ih
    obtain ⟨Δ,u,incl,hz⟩ := aff _ _ _ o z m
    obtain ⟨g,Y,r,mono,b,hy,m',j,_⟩ := o.escalate m z u incl hz
    have inc : receiving q≤g (receiving q) := mono.id_le (receiving q)
    have h := o.moving.1
    have ⟨width,cs⟩ := o.wide m
    have s := o.2.2.six
    have a := targetData o.1 s o.2.1 h width (copyFits s h cs) (need_of_missing o z m)
    have grow := added_save o.1 a.target_new incl
    refine ⟨Δ.map g,Y,r,b,hy,m',by omega,?_⟩
    rw [List.length_map]
    omega

#print axioms Real.saved_nodup
#print axioms added_save
#print axioms failure_unbounded_saves

end LogicUnity.Lanes.AstraA8.Transform.History

