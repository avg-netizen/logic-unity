import LogicUnity.Lanes.AstraA8.HistoryReceiverStages

/-! A paid obstruction cannot be followed by a missing receiver in the old
part of the tested tape, even after any number of ordinary support descents.
This controls where a truly new demand is created, not termination. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ Δ : List ℕ} {W Z : Pat} {q r : R} {g : ℕ→ℕ} {p : ℕ}

/-- All high names used by the caller strictly below the fence have a save. -/
def Fence (Γ : List ℕ) (q : R) (p : ℕ) :=
  ∀ y∈q.1, 3≤y → y<p → y∈Γ

theorem Boundary.transport (b : Boundary Γ W q g Z r) (mono : StrictMono g)
    (fix : ∀ x, x≤2 → g x=x) (limit : p≤W.length+1) (f : Fence Γ q p) :
    g p≤Z.length+1 ∧ Fence (Γ.map g) r (g p) := by
  refine ⟨(mono.monotone limit).trans b.fits,?_⟩
  intro y m lo lt
  rcases b.provenance y m lo (lt.trans_le (mono.monotone limit)) with saved|⟨x,hx,_,eq⟩
  · exact saved
  have l : x<p := mono.lt_iff_lt.mp (eq ▸ lt)
  have h : 3≤x := by
    by_contra! low
    rw [←eq,fix _ (by omega)] at lo
    omega
  exact eq ▸ List.mem_map_of_mem (f x hx h l)

theorem width_six_old (row : RowAt (W.length+1) q) (width : q.1.length=6)
    {y : ℕ} (m : y∈q.1) (old : y<W.length+1) : y≤receiving q := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  have h₄ : 4<q.1.length := by omega
  have h₃ : 3<q.1.length := by omega
  have own := row.own
  unfold fromEnd at own
  rw [show q.1.length-2=4 by omega,List.getD_eq_getElem _ _ h₄] at own
  have j4 : j<4 := by
    by_contra! ge
    rcases ge.eq_or_lt with eq|lt
    · subst j; omega
    have h := (List.pairwise_iff_getElem.mp row.increasing) _ _ h₄ hj lt
    omega
  rw [receiving,List.getD_eq_getElem _ _ h₃]
  rcases (show j≤3 by omega).eq_or_lt with eq|lt
  · subst j; exact le_rfl
  exact ((List.pairwise_iff_getElem.mp row.increasing) _ _ hj h₃ lt).le

theorem paid_fence (row : RowAt (W.length+1) q) (width : q.1.length=6)
    (z : Horizon Δ q) (target : receiving q∈Δ) : Fence Δ q (W.length+1) := by
  intro y m lo old
  by_contra no
  exact (z y m lo no _ target).not_ge (width_six_old row width m old)

theorem Obstruction.escape_fenced (o : Obstruction Γ W q) (hz : Horizon Γ q)
    (limit : p≤W.length+1) (f : Fence Γ q p) :
    ∃ g Y r, StrictMono g ∧ (∀ x, x≤2 → g x=x) ∧ Obstruction (Γ.map g) Y r ∧
      Horizon (Γ.map g) r ∧ Missing (Γ.map g) Y r ∧
      g p≤Y.length+1 ∧ Fence (Γ.map g) r (g p) ∧ weight (Γ.map g) r≤weight Γ q := by
  generalize e : weight Γ q=n
  induction n using Nat.strong_induction_on generalizing Γ W q p with
  | h n ih =>
    by_cases m : Missing Γ W q
    · refine ⟨id,W,q,strictMono_id,by intros;rfl,?_⟩
      simp only [List.map_id,id_eq]
      exact ⟨o,hz,m,limit,f,e.le⟩
    obtain ⟨g,Z,r,mv,b,z,l,tr⟩ := o.descend_traced hz m
    obtain ⟨cap,ff⟩ := tr.transport mv.mono mv.fix limit f
    obtain ⟨u,Y,t,mono,fix,d,hy,my,cap',ff',le⟩ := ih _ (l.trans_eq e) b z cap ff rfl
    refine ⟨u∘g,Y,t,mono.comp mv.mono,?_,?_⟩
    · intro x lx
      simp only [Function.comp_apply,mv.fix x lx,fix x lx]
    rw [←List.map_map]
    exact ⟨d,hy,my,cap',ff',le.trans (l.trans_eq e).le⟩

/-- One payment and all subsequent ordinary descents take the next missing
receiver beyond the transported old tape, not merely beyond the most recent
save. Both facts survive changing the tested context. -/
theorem Obstruction.escalate_boundary (o : Obstruction Γ W q) (m : Missing Γ W q)
    (z₀ : Horizon Γ q) (world : Real Δ W) (incl : receiving q::Γ ⊆ Δ) (z : Horizon Δ q) :
    ∃ g Y r, StrictMono g ∧ (∀ x, x≤2 → g x=x) ∧ Obstruction (Δ.map g) Y r ∧
      Horizon (Δ.map g) r ∧ Missing (Δ.map g) Y r ∧
      g (W.length+1)≤receiving r ∧ weight (Δ.map g) r<weight Δ q := by
  obtain ⟨g,Z,t,mv,b,hz,lt,tr⟩ := o.paid_descent_traced (need_of_missing o z₀ m) world incl z
  have target : receiving q∈Δ := incl (List.mem_cons_self ..)
  have f := paid_fence (rowAt_last o.2.2.six.1) (o.wide m).1 z target
  obtain ⟨cap,ff⟩ := tr.transport mv.mono mv.fix le_rfl f
  obtain ⟨u,Y,r,mono,fix,c,hy,missing,_,f',w⟩ := b.escape_fenced hz cap ff
  have high := c.moving.1
  have width := (c.wide missing).1
  have needs := need_of_missing c hy missing
  have d := targetData c.1 c.2.2.six c.2.1 high width
    (copyFits c.2.2.six high (c.wide missing).2) needs
  have mem : receiving r∈r.1 := by
    rw [receiving,List.getD_eq_getElem _ _ (by omega : 3<r.1.length)]
    exact List.getElem_mem _
  have beyond : u (g (W.length+1))≤receiving r := by
    by_contra! lo
    have paid := f' _ mem d.target_hi lo
    exact (d.target_new _ paid).false
  refine ⟨u∘g,Y,r,mono.comp mv.mono,?_,?_⟩
  · intro x hx
    simp only [Function.comp_apply,mv.fix _ hx,fix _ hx]
  rw [←List.map_map]
  exact ⟨c,hy,missing,beyond,w.trans_lt lt⟩

#print axioms Boundary.transport
#print axioms width_six_old
#print axioms paid_fence
#print axioms Obstruction.escape_fenced
#print axioms Obstruction.escalate_boundary
end LogicUnity.Lanes.AstraA8.Transform.History
