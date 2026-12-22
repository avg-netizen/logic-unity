/-! ## The clause -/

section Clause

/-- A limit program with names with cuts as output: input the tape and the stage. -/
abbrev LimitCodeC := Pat → ℕ → Option CutAddr

/-- Soundness on every target, and halting on the class `K` from some stage on. -/
structure LimitLawOnC (K : Pat → Prop) (f : LimitCodeC) : Prop where
  safe : ∀ ⦃P x⦄, Target P x → ∀ ⦃n i⦄, f P n = some i → denotesC epsStep i x
  solves : ∀ ⦃P⦄, K P → ∃ k, ∀ n ≥ k, (f P n).isSome = true

theorem LimitLawOnC.names {K : Pat → Prop} {f : LimitCodeC} (h : LimitLawOnC K f) {P : Pat}
    {x : O} (tg : Target P x) (c : K P) :
    ∃ k, ∀ n ≥ k, ∃ i, f P n = some i ∧ denotesC epsStep i x := by
  obtain ⟨k,hk⟩ := h.solves c
  refine ⟨k,fun n hn => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (hk n hn)
  exact ⟨i,ei,h.safe tg ei⟩

/-- First success of two programs. -/
def orCodeC (f f' : LimitCodeC) : LimitCodeC := fun P n => (f P n).orElse fun _ => f' P n

theorem LimitLawOnC.or {K K' : Pat → Prop} {f f' : LimitCodeC} (h : LimitLawOnC K f)
    (h' : LimitLawOnC K' f') : LimitLawOnC (fun P => K P ∨ K' P) (orCodeC f f') := by
  constructor
  · intro P x tg n i e
    unfold orCodeC at e
    cases c : f P n with
    | some j =>
      rw [c] at e
      obtain rfl : j = i := Option.some.inj e
      exact h.safe tg c
    | none =>
      rw [c] at e
      exact h'.safe tg e
  · rintro P (c|c)
    · obtain ⟨k,hk⟩ := h.solves c
      refine ⟨k,fun n hn => ?_⟩
      obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (hk n hn)
      unfold orCodeC
      rw [ei]
      rfl
    · obtain ⟨k,hk⟩ := h'.solves c
      refine ⟨k,fun n hn => ?_⟩
      unfold orCodeC
      cases d : f P n with
      | some j => rfl
      | none => exact hk n hn

/-- **The clause for closing rows over a base with the same head, runnable.** -/
def sameGR : LimitCodeC := fun P n => firstSome (bodySR P n) n

theorem sameGR_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {i : CutAddr}
    (h : sameGR P n = some i) : denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryS_soundR tg hc

theorem sameGR_solves {P : Pat} (K : SameG P) :
    ∃ k₀, ∀ n ≥ k₀, (sameGR P n).isSome = true := by
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  have g := epsilon_jump
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := snoc_namedR g k (wDigit_pos e.ht)
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (segCode e))
  refine ⟨max n₁ (c+1),fun n hn => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodySR
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,segCode_spec e _ le_rfl]
  unfold trySR
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (if cmpExpr u (Mixed.Normal.form p.term) = .eq ∧
      cmpExpr v (Mixed.Normal.form q.term) = .eq then
    ((nameHeadR epsStep 0 u v (s ++ [(none,wDigit e.ht)])
      (lastStage (.move 0 u v s))).run n).map
      fun c => (lastStage (Expr.move 0 u v s),c) else none).isSome = true
  rw [if_pos ⟨cu,cv⟩,(nameHeadR epsStep 0 u v _ _).stays l1 hit]
  rfl

/-- **The runnable clause is sound on every target and halts on the class `SameG`.** -/
theorem sameGR_law : LimitLawOnC SameG sameGR :=
  ⟨fun _ _ tg _ _ h => sameGR_safe tg h,fun _ K => sameGR_solves K⟩

/-- On the class the parent is a target, and the clause returns a name with cuts of its
rank from some stage on. -/
theorem sameGR_names {P : Pat} (K : SameG P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∃ i, sameGR P n = some i ∧ denotesC epsStep i x := by
  obtain ⟨x,tg,_⟩ := sameG_names K
  exact ⟨x,tg,sameGR_law.names tg K⟩

end Clause

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.smallWR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.writeSmall_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.atRootR_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameHead_hitsR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.snoc_namedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tryS_soundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.LimitLawOnC.or
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_safe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_solves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_names
