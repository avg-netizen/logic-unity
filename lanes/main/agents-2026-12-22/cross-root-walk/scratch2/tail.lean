/-! ## The translator -/

section Translator

variable {T : ℕ → Pat} {F : O → O} {P : Pat} {fuel : ℕ} {u : Expr} {p : Mixed}
open Mixed.Normal

/-- **The Mixed translator without scans over path codes.** Input: a raw tape alone. -/
def transMixedR (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (Mixed.Normal.describe (T 5) P).bind fun u =>
    ((writeExprR T u).run fuel).bind fun r =>
      (nameFor T fuel (lastStage u) (stem ++ r.1)).map fun ms => (lastStage u,ms)

theorem transMixedR_sound (g : Jumps T F) {i : CutAddr} (k : transMixedR T fuel P = some i) :
    acceptsC T i = true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ x < height F := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  obtain ⟨v,rp,d,_⟩ := Mixed.Normal.describe_in g r
  obtain ⟨out',hit,rc⟩ := write_specR g (described_printable g r) d
  obtain rfl : out' = out := hit.unique ⟨fuel,w⟩
  obtain ⟨acc,_,x,rx,dx,lt⟩ := nameCut_sound g (nameFor_sound hn)
  rw [hasRankRaw_unique rx rc.block.rank] at dx lt
  exact ⟨acc,v,_,rp,dx,lt⟩

theorem transMixedR_mono {fuel' : ℕ} {i : CutAddr} (l : fuel ≤ fuel')
    (k : transMixedR T fuel P = some i) : transMixedR T fuel' P = some i := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  rw [transMixedR,r,Option.bind_some,(writeExprR T u).stays l w,Option.bind_some,
    nameFor_mono l hn]
  rfl

theorem transMixedR_described (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P = some u) :
    ∃ fuel ms, transMixedR T fuel P = some (lastStage u,ms) ∧
      denotesC T (lastStage u,ms) (u.val F) := by
  obtain ⟨_,_,d,_⟩ := Mixed.Normal.describe_in g k
  obtain ⟨out,⟨f1,w⟩,rc⟩ := write_specR g (described_printable g k) d
  obtain ⟨c,_,z⟩ := atRoot_hits g rc.here
  obtain ⟨f2,ms,hn,hc⟩ := nameFor_complete g z
  refine ⟨max f1 f2,ms,?_,?_⟩
  · rw [transMixedR,k,Option.bind_some,(writeExprR T u).stays (le_max_left f1 f2) w,
      Option.bind_some,nameFor_mono (le_max_right f1 f2) hn]
    rfl
  · obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
    rwa [hasRankRaw_unique rx rc.block.rank] at dx

/-- **Total on the legal Mixed terms.** -/
theorem transMixedR_total (g : Jumps T F) (v : p.legal) :
    ∃ fuel ms, transMixedR T fuel (p.tape T) = some (lastStage (form p),ms) ∧
      denotesC T (lastStage (form p),ms) (p.rank F) := by
  obtain ⟨k,ms,c,d⟩ := transMixedR_described g (describe_out g v)
  rw [(form_data g p).2.2] at d
  exact ⟨k,ms,c,d⟩

theorem transMixedR_domain (g : Jumps T F) :
    (∃ fuel i, transMixedR T fuel P = some i) ↔
      (Mixed.Normal.describe (T 5) P).isSome = true := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨u,r,_⟩ := Option.bind_eq_some_iff.mp k
    exact Option.isSome_iff_exists.mpr ⟨u,r⟩
  intro k
  obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨n,ms,c,_⟩ := transMixedR_described g r
  exact ⟨n,_,c⟩

/-- **Agreement.** Whatever `transMixedR`, `transMixedC` and `transMixed` return on one tape:
the two names with cuts are in the same root and name the same tape, and all three denote
the rank of the tape. -/
theorem transMixedR_agrees (g : Jumps T F) {f₁ f₂ f₃ : ℕ} {i j : CutAddr} {ij : ℕ × ℕ}
    (a : transMixedR T f₁ P = some i) (b : transMixedC T f₂ P = some j)
    (c : transMixed T f₃ P = some ij) :
    i.1 = j.1 ∧ nameCut T i = nameCut T j ∧
      ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ denotesC T j x ∧ denotes T ij x := by
  obtain ⟨_,_,x,rx,dx,_⟩ := transMixedR_sound g a
  obtain ⟨_,_,y,ry,dy,_⟩ := transMixedC_sound g b
  obtain ⟨_,_,z,rz,dz,_⟩ := transMixed_sound g c
  obtain rfl := hasRankRaw_unique rx ry
  obtain rfl := hasRankRaw_unique rx rz
  have e : i.1 = j.1 := by
    obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
    obtain ⟨u',r',m'⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨out',w',m2'⟩ := Option.bind_eq_some_iff.mp m'
    obtain ⟨ms',hn',rfl⟩ := Option.map_eq_some_iff.mp m2'
    obtain rfl : u = u' := Option.some.inj (r.symm.trans r')
    rfl
  exact ⟨e,name_unique g e dx dy,x,rx,dx,dy,dz⟩

end Translator

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.debit_stopR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.debit_stepR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_boundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_totalR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_fixedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pass_boundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.axis_passR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.scan_passR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.free_spendR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.exact_spendR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.run_scanR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.run_moveR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.earlier_exactR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.choose_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letterR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.moreR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.record_hitsR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.write_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_described
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_agrees
