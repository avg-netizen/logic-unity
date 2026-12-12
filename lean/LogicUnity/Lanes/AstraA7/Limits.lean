import LogicUnity.Lanes.AstraA7.BO

namespace LogicUnity.Lanes.AstraA7.Floor
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA6
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawTransientClosure Band
open Erase

private theorem trace {k : ℕ} {P Q : Pat} (h : Ok P) (run : moves k P=some Q) :
    Ok Q ∧ ∃ m≤k, moves m (project P)=some (project Q) := by
  induction k generalizing P with
  | zero =>
    obtain rfl := Option.some.inj run
    exact ⟨h,0,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨Z,t,rfl⟩ := (nil_or_last P).resolve_left (by intro e;have := h.v.base_len;simp [e] at this)
    rw [moves] at run
    split at run
    · rename_i ca
      obtain ⟨X,e,f⟩ := Option.bind_eq_some_iff.mp run
      have hx : Ok X := ⟨M_valid h.v e,RawStableSweep.M_stabilizes h.v e,safe_M h.v h.st h.s e⟩
      obtain ⟨hq,m,b,g⟩ := ih hx f
      refine ⟨hq,?_⟩
      by_cases mt : mark t
      · obtain ⟨_,eq,nt⟩ := strip h.v h.st h.s mt
        have px : project X=project (Z++[t]) := by
          rw [Option.some.inj (e.symm.trans eq)]
          simp [project,unchanged nt]
        rw [px] at g
        exact ⟨m,by omega,g⟩
      · refine ⟨m+1,by omega,?_⟩
        have eq : project (Z++[t])=project Z++[t] := by simp [project,unchanged mt]
        rw [eq,moves,if_pos ((same_case h.v h.s mt).trans ca),project_M h.v mt e,Option.bind_some,g]
    · contradiction

/-- Positive BO first limits, with every six-entry /2 removed. -/
theorem limits (n : ℕ) :
    let D := project (L (n+1))
    (∃ m≤3*(n+1)+4, moves m (bare (n+2))=some D) ∧ case D=.limit ∧
    (∀ r∈D, ¬mark r) ∧ ∀ α, HasRankRaw D α ↔ HasRankRaw (L (n+1)) α := by
  intro D
  obtain ⟨v,s,_,eq⟩ := pair_info (n+1)
  obtain ⟨h,t⟩ := trace ⟨v,paired_stable _,s⟩ (uniformTrace _ (Nat.succ_pos n))
  rw [eq] at t
  refine ⟨t,?_,?_,fun α=>(transfer h α).symm⟩
  · have cl := L_case n
    unfold D
    generalize L (n+1)=P at cl h ⊢
    obtain ⟨Z,u,rfl⟩ := (nil_or_last P).resolve_left (by intro e;have := h.v.base_len;simp [e] at this)
    have nt : ¬mark u := fun m=>by rw [(strip h.v h.st h.s m).1] at cl;contradiction
    rw [show project (Z++[u])=project Z++[u] by simp [project,unchanged nt],same_case h.v h.s nt,cl]
  · intro r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    by_cases a : mark u
    · rw [shrink,if_pos a];simp [mark]
    rw [unchanged a];exact a

theorem first_limit_test :
    Ranked Named.bo ↔ ∀ n : ℕ, Ranked (project (L (n+2))) := by
  constructor
  · rintro ⟨α,h⟩ n
    obtain ⟨β,_,g⟩ := firstLimit_rank_of_bo uniformTrace h (Nat.succ_pos (n+1))
    exact ⟨β,((limits (n+1)).2.2.2 _).mpr g⟩
  · intro h
    apply bo_rank_iff_ranked_firstLimits.mpr
    intro i
    obtain ⟨β,r⟩ := h i
    exact ⟨i+2,by omega,by omega,β,((limits (i+1)).2.2.2 _).mp r⟩

theorem first_open (α : Ordinal.{0}) :
    HasRankRaw (bare 3) α ↔ ∃ f : (m : ℕ) → WindowChoices (windowWidthIndex m) → Ordinal.{0},
      (∀ m c, HasRankRaw (firstLimitOwnerBoundary 1 m c) (f m c)) ∧
      α=⨆ m, ⨆ c, f m c := by
  rw [←paired_iff 2,paired_rank_iff_firstLimit uniformTrace (by decide)]
  exact first_limit_rank_iff_owner_boundaries 1

def limit2 : Pat := F ++
  [([0,1,2,3,5,6,7],3),([0,1,2,5,7,8],3),([0,1,2,3,5,7,8,9],4),
   ([5,7,8,9,10],2),([5,7,8,9,10,11],3),([0,1,2,10,11,12],3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem controls :
    moves 8 (Stages.startTape 2)=some limit2 ∧ case limit2=.limit ∧
    moves 9 (bare 3)=some (project (L 2)) ∧ case (project (L 2))=.limit := by decide

#print axioms limits
#print axioms first_limit_test
#print axioms first_open
#print axioms controls
end LogicUnity.Lanes.AstraA7.Floor
