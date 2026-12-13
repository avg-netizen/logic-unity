import LogicUnity.Lanes.AstraA8.HistoryPaidDescent

/-! To certify an augmented world at an upper target it suffices to certify
the two required suffixes, if both addresses are fresh. Passing the earlier
save as a new context parameter does not require repeating the target
suffix's accessibility proof; only its support condition is new. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {W D : Pat} {q : R} {i j n : ℕ}

theorem Block.withExtraSave (b : Block Γ i D) (c : Clear (j::Γ) i D) :
    Block (j::Γ) i D := by
  refine ⟨c,?_⟩
  intro B p f mv K e u s
  have x : Real (f j::Γ.map f) K := by simpa only [List.map_cons] using u
  exact b.2 _ p _ mv _ e x.tail s

theorem Tight.extraClear (t : Tight Γ i D) : Clear (j::Γ) i D := by
  intro r mr x mx
  rcases t r mr x mx with a|b|c
  · exact .inl a
  · exact .inr (.inl (List.mem_cons_of_mem _ b))
  exact .inr (.inr (.inl c))

theorem step_three_upper (r : RowAt n q) (width : q.1.length=6)
    (h : q.2=3) (hi : 3≤hd q) :
    cutHi q∈q.1 ∧ 3≤cutHi q ∧ cutHi q<receiving q := by
  have e : cutHi q=q.1.getD 2 0 := by unfold cutHi fromEnd;rw [h,width]
  have f : hd q=q.1.getD 0 0 := by rw [hd,head_getD]
  have l₂ : 2<q.1.length := by omega
  have l₃ : 3<q.1.length := by omega
  have l₀ : 0<q.1.length := by omega
  have a := (List.pairwise_iff_getElem.mp r.increasing) 0 2 l₀ l₂ (by decide)
  have b := (List.pairwise_iff_getElem.mp r.increasing) 2 3 l₂ l₃ (by decide)
  rw [e,receiving,List.getD_eq_getElem _ _ l₂,List.getD_eq_getElem _ _ l₃]
  rw [f,List.getD_eq_getElem _ _ l₀] at hi
  exact ⟨List.getElem_mem _,by omega,b⟩

/-- The optional earlier block arises only at step three when the excluded
upper endpoint has not yet been saved. -/
def ReceiverCertificates (Γ : List ℕ) (W : Pat) (q : R) :=
  CertifiedReceiver Γ W q ∧
  (q.2=3 → cutHi q∉Γ →
    Block Γ (cutHi q) (W.drop (cutHi q-1)) ∧
    Clear (cutHi q::Γ) (receiving q) (W.drop (receiving q-1)))

/-- The exact sequential requirement allows the later suffix to depend on
the newly saved upper cut. It need not be accessible over the old world. -/
def SequentialReceivers (Γ : List ℕ) (W : Pat) (q : R) :=
  (∀ (_ : q.2=3) (_ : cutHi q∉Γ),
    Block Γ (cutHi q) (W.drop (cutHi q-1)) ∧
    Block (cutHi q::Γ) (receiving q) (W.drop (receiving q-1))) ∧
  ((q.2=3 → cutHi q∈Γ) → CertifiedReceiver Γ W q)

noncomputable def receiverWorld (Γ : List ℕ) (q : R) : List ℕ :=
  if q.2=3 ∧ cutHi q∉Γ then receiving q::cutHi q::Γ else receiving q::Γ

theorem Obstruction.canonical_paid (o : Obstruction Γ W q) (m : Missing Γ W q)
    (z : Horizon Γ q) (cert : SequentialReceivers Γ W q) :
    Real (receiverWorld Γ q) W ∧ receiving q::Γ ⊆ receiverWorld Γ q ∧
      Horizon (receiverWorld Γ q) q := by
  have s := o.2.2.six
  have h := o.moving.1
  have row := rowAt_last s.1
  obtain ⟨width,cs⟩ := o.wide m
  have a := targetData o.1 s o.2.1 h width (copyFits s h cs) (need_of_missing o z m)
  have v := right_prefix o.1 s
  by_cases extra : q.2=3 ∧ cutHi q∉Γ
  · obtain ⟨b,c⟩ := cert.1 extra.1 extra.2
    obtain ⟨mem,lo,lt⟩ := step_three_upper row width extra.1 h
    have r := (o.1.saveAbove v lo (lt.le.trans a.target_le) (z _ mem lo extra.2)).mpr b
    have rd : Real (receiving q::cutHi q::Γ) W :=
      (r.saveAbove v a.target_hi a.target_le (by
        intro x m
        rcases List.mem_cons.mp m with eq|m
        · rwa [eq]
        exact a.target_new _ m)).mpr c
    have save : Saved (cutHi q::Γ) q :=
      fun _ mem hi le=>List.mem_cons_of_mem _ (o.2.1 _ mem hi le)
    have hz : Horizon (cutHi q::Γ) q := by
      intro y my ly no x mx
      have notOld : y∉Γ := fun hy=>no (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.mp mx with rfl|mx
      · by_contra! ge
        rcases before_receiver row width my (by omega) with a|⟨_,eq⟩
        · apply notOld
          apply o.2.1 _ my ly
          rwa [src,if_neg (by omega)]
        exact no (eq.symm ▸ List.mem_cons_self ..)
      exact z _ my ly notOld _ mx
    rw [receiverWorld,if_pos extra]
    refine ⟨rd,?_,horizon_paid row width h save hz (fun _=>by simp)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · simp
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  have between : q.2=3 → cutHi q∈Γ :=
    fun q3=>Classical.byContradiction fun no=>extra ⟨q3,no⟩
  have r := (o.1.saveAbove v a.target_hi a.target_le a.target_new).mpr (cert.2 between)
  rw [receiverWorld,if_neg extra]
  exact ⟨r,fun _ x=>x,horizon_paid row width h o.2.1 z between⟩

theorem sequential_of_world (u : Real (receiverWorld Γ q) W) :
    SequentialReceivers Γ W q := by
  unfold receiverWorld at u
  split at u
  · rename_i h
    exact ⟨fun _ _ => ⟨(pushed.mp u.tail).2.2.2.2,(pushed.mp u).2.2.2.2⟩,
      fun a => (h.2 (a h.1)).elim⟩
  · rename_i h
    exact ⟨fun a b=>(h ⟨a,b⟩).elim,fun _=>(pushed.mp u).2.2.2.2⟩

theorem Obstruction.sequential_iff_world (o : Obstruction Γ W q)
    (m : Missing Γ W q) (z : Horizon Γ q) :
    SequentialReceivers Γ W q ↔ Real (receiverWorld Γ q) W :=
  ⟨fun c=>(o.canonical_paid m z c).1,sequential_of_world⟩

theorem ReceiverCertificates.sequential (cert : ReceiverCertificates Γ W q) :
    SequentialReceivers Γ W q :=
  ⟨fun a b => ⟨(cert.2 a b).1,cert.1.withExtraSave (cert.2 a b).2⟩,fun _=>cert.1⟩

theorem Obstruction.affordable_of_certificates (o : Obstruction Γ W q) (m : Missing Γ W q)
    (z : Horizon Γ q) (cert : ReceiverCertificates Γ W q) :
    ∃ Δ, Real Δ W ∧ receiving q::Γ ⊆ Δ ∧ Horizon Δ q :=
  ⟨_,o.canonical_paid m z cert.sequential⟩

theorem affordable_from_certificates
    (sup : ∀ Γ W q, Obstruction Γ W q → Horizon Γ q → Missing Γ W q →
      ReceiverCertificates Γ W q) : AllAffordable :=
  fun _ _ _ o z m=>o.affordable_of_certificates m z (sup _ _ _ o z m)

#print axioms Block.withExtraSave
#print axioms Tight.extraClear
#print axioms step_three_upper
#print axioms Obstruction.canonical_paid
#print axioms sequential_of_world
#print axioms Obstruction.sequential_iff_world
#print axioms ReceiverCertificates.sequential
#print axioms Obstruction.affordable_of_certificates
#print axioms affordable_from_certificates
end LogicUnity.Lanes.AstraA8.Transform.History

