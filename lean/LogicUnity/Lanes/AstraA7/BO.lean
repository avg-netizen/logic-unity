import LogicUnity.Lanes.AstraA7.Transfer

namespace LogicUnity.Lanes.AstraA7.Floor
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
open Erase

theorem pair_info (n : ℕ) :
    Valid (paired n) ∧ Safe (paired n) ∧
    (∀ i, i<(paired n).length → mark (read (paired n) i) → i=3) ∧
    project (paired n)=bare (n+1) := by
  induction n with
  | zero =>
    have only : ∀ i, i<(paired 0).length → mark (read (paired 0) i) → i=3 := by
      intro i hi
      change i<4 at hi
      interval_cases i <;> decide
    refine ⟨valid_iff_syntax.mpr (by decide),?_,only,?_⟩
    · intro i hi m
      obtain rfl := only i hi m
      refine ⟨⟨by decide,0,1,rfl,rfl,rfl⟩,?_⟩
      intro j lt hj
      change j<4 at hj
      omega
    · rw [(discrepancy 0).1]
      rfl
  | succ n ih =>
    obtain ⟨v,s,only,e⟩ := ih
    let y := 5+2*n
    let p := nodeRow 0 y
    let t : Row×ℕ := ([2,y,y+1,y+2],1)
    have hy : 5≤y := by unfold y;omega
    have eq : paired (n+1)=paired n++[p]++[t] := by
      simp [paired,Named.pairs,Named.pair,y,p,t,List.append_assoc]
    have len : (paired n).length+1=y := by
      rw [paired_history]
      exact (PairMoves.history_info n).1
    have vv : Valid (paired (n+1)) := by
      rw [eq,paired_history]
      exact moving_valid (paired_history n ▸ v) (PairMoves.history_info n).1
    have sp : Safe (paired n++[p]) := by
      apply snoc s (by simp [mark,p,nodeRow])
      intro i h m x hx
      have := only i h m
      simp [p,nodeRow] at hx
      unfold Away;omega
    have once {P : Pat} {r : Row×ℕ} (nm : ¬mark r)
        (old : ∀ i,i<P.length → mark (read P i) → i=3) :
        ∀ i,i<(P++[r]).length → mark (read (P++[r]) i) → i=3 := by
      intro i hi m
      simp only [List.length_append,List.length_singleton] at hi
      by_cases b : i<P.length
      · rw [read_left _ b] at m;exact old i b m
      rw [show i=P.length by omega,show read (P++[r]) P.length=r by simp [Erase.read]] at m
      contradiction
    have once' := once (r:=p) (by simp [p,nodeRow,mark]) only
    refine ⟨vv,?_⟩
    rw [eq]
    refine ⟨snoc sp (by simp [mark,t]) ?_,once (by simp [mark,t]) once',?_⟩
    · intro i h m x hx
      have := once' i h m
      simp [t] at hx
      unfold Away;omega
    · rw [show bare (n+1+1)=bare (n+1)++[p]++[t] by
        rw [(discrepancy (n+1)).1,(discrepancy n).1]
        simp [Named.pairs,Named.pair,y,p,t,List.append_assoc]]
      simp only [project,List.map_append,List.map_cons,List.map_nil] at e ⊢
      rw [e,unchanged (r:=p) (by simp [mark,p,nodeRow]),unchanged (r:=t) (by simp [mark,t])]

theorem paired_iff (n : ℕ) (α : Ordinal.{0}) :
    HasRankRaw (paired n) α ↔ HasRankRaw (bare (n+1)) α := by
  obtain ⟨v,s,_,e⟩ := pair_info n
  rw [transfer ⟨v,paired_stable n,s⟩,e]

private theorem bare_st (n : ℕ) : Stable (bare n) := by
  have roots (k : ℕ) : ∀ r∈Named.pairs 3 k, suitable r.1=true → ∃ i,r=nodeRow 0 i := by
    induction k with
    | zero => simp [Named.pairs]
    | succ k ih =>
      intro r hr su
      rw [Named.pairs,List.mem_append] at hr
      rcases hr with hr|hr
      · exact ih _ hr su
      simp [Named.pair] at hr
      rcases hr with rfl|rfl
      · exact ⟨_,rfl⟩
      · simp [suitable] at su
  intro D r hr su
  rcases List.mem_append.mp hr with old|new
  · simp [base] at old; rcases old with rfl|rfl <;> contradiction
  obtain ⟨i,rfl⟩ := roots _ _ new su
  exact triv_root _ (by simp only [bare,List.append_assoc]; rfl) i

private theorem mono {m n : ℕ} (h : m≤n) : Below (bare m) (bare n) := by
  intro α
  apply below_prefix (bare_st _) (by simp [bare,base])
  induction h with
  | refl => exact List.prefix_rfl
  | step h ih =>
    apply ih.trans
    unfold bare
    rw [Named.pairs,←List.append_assoc];exact List.prefix_append ..

private theorem lift_limit {P Q : Pat} {A : ℕ→Pat}
    (ca : case P=.limit) (e : ∀ m,E P (m+1)=some (A m))
    (each : ∀ m,Below (A m) Q) : Below P Q := by
  intro α r
  choose f le hf using fun m=>each m r
  exact ⟨_,Ordinal.iSup_le le,.lim f A ca e hf⟩

theorem floor_below : Below F Named.bo := by
  intro α
  apply lift_limit (A:=fun m=>bare (2^(m+1))) (by decide) (fun m=>spread (m+1))
  intro m β r
  obtain ⟨γ,le,g⟩ := below_E m Named.named_cases.1 (Named.E_bo (m+1)) r
  obtain ⟨δ,le',d⟩ := mono (Nat.le_succ _) ((paired_iff _ _).mp g)
  exact ⟨δ,le'.trans le,d⟩

theorem bo_below : Below Named.bo F := by
  intro α
  apply lift_limit (A:=fun m=>paired (2^(m+1))) Named.named_cases.1 (fun m=>Named.E_bo (m+1))
  intro m β r
  obtain ⟨γ,le,g⟩ := below_E (m+1) (by decide) (spread (m+1+1)) r
  have bound : 2^(m+1)+1≤(2:ℕ)^(m+1+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (m+1)
    omega
  obtain ⟨δ,le',d⟩ := mono bound g
  exact ⟨δ,le'.trans le,(paired_iff _ _).mpr d⟩

theorem floor_bo (α : Ordinal.{0}) : HasRankRaw F α ↔ HasRankRaw Named.bo α := by
  constructor
  · intro h
    obtain ⟨β,b,r⟩ := bo_below h
    obtain ⟨γ,c,u⟩ := floor_below r
    rw [hasRankRaw_unique u h] at c
    exact le_antisymm b c ▸ r
  · intro h
    obtain ⟨β,b,r⟩ := floor_below h
    obtain ⟨γ,c,u⟩ := bo_below r
    rw [hasRankRaw_unique u h] at c
    exact le_antisymm b c ▸ r

theorem bo_necessary (k : ℕ) (h : 2≤k) : Below Named.bo (Stages.startTape k) := by
  intro α
  exact Below.comp bo_below (necessary k h)

#print axioms pair_info
#print axioms paired_iff
#print axioms floor_below
#print axioms bo_below
#print axioms floor_bo
#print axioms bo_necessary
end LogicUnity.Lanes.AstraA7.Floor
