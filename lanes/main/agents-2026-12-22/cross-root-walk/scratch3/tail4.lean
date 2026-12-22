section ClauseAll

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Mixed.Normal

/-- **The general one-function clause, runnable.** -/
def allWR : LimitCodeC := fun P n => firstSome (bodyAR P n) n

theorem allWR_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {i : CutAddr}
    (h : allWR P n = some i) : denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryA_soundR tg hc

theorem allWR_solves {P : Pat} (K : AllW P) : ∃ k₀, ∀ n ≥ k₀, (allWR P n).isSome = true := by
  obtain ⟨U,p,q,e,lp,lq,eP,rc⟩ := K
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := all_namedR (p:=p) (q:=q) e k
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (wCode e))
  refine ⟨max n₁ (c+1),fun n hn => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyAR
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,wCode_spec e _ le_rfl]
  unfold tryAR
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (((nameHeadR epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
    (rootA w p q e)).run n).map fun c => (rootA w p q e,c)).isSome = true
  rw [(nameHeadR epsStep 0 _ _ _ _).stays l1 hit]
  rfl

/-- **The runnable clause is sound on every target and halts on the whole class `AllW`.** -/
theorem allWR_law : LimitLawOnC AllW allWR :=
  ⟨fun _ _ tg _ _ h => allWR_safe tg h,fun _ K => allWR_solves K⟩

theorem allWR_names {P : Pat} (K : AllW P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∃ i, allWR P n = some i ∧ denotesC epsStep i x := by
  obtain ⟨x,tg,_⟩ := allW_names K
  exact ⟨x,tg,allWR_law.names tg K⟩

/-- The one-function case over Mixed-recognized bases, with a name with cuts. -/
theorem one_function_lawR {U : Pat} {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (rc : recognized epsStep (stem ++ U) = true) :
    ∃ x, Target (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) x ∧
      ∃ k₀, ∀ n ≥ k₀, ∃ i,
        allWR (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) n = some i ∧
          denotesC epsStep i x :=
  allWR_names ⟨U,p,q,liftW e,lp,lq,by rw [den_lift],rc⟩

/-- The two runnable limit clauses. -/
def limitR : LimitCodeC := orCodeC sameGR allWR

theorem limitR_law : LimitLawOnC (fun P => SameG P ∨ AllW P) limitR := sameGR_law.or allWR_law

end ClauseAll

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_namedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tryA_soundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_safe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_solves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.one_function_lawR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.limitR_law
