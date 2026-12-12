import LogicUnity.Lanes.AstraA7.Return

/-! The five-row limit forced by any k ≥ 2. Its fundamental children
differ from the BO children of the corresponding lengths only in row 4. -/
namespace LogicUnity.Lanes.AstraA7.Floor
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA (Named.pairs Named.pair)
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
open Stages (startTape stage block stages)

def F : Pat := startTape 1 ++ [nodeRow 3 5]
def bare (n : ℕ) := base ++ Named.pairs 3 n

private theorem step (k : ℕ) : Estep 3 (bare k) = some (bare (k+k)) := by
  have len (i k : ℕ) : (Named.pairs i k).length=2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [Named.pairs,Named.pair,ih]; omega
  have split (i a b : ℕ) :
      Named.pairs i a ++ Named.pairs (i+2*a) b=Named.pairs i (a+b) := by
    induction b with
    | zero => simp [Named.pairs]
    | succ b ih =>
      simp only [Named.pairs]
      rw [←List.append_assoc,ih,
        show i+2*a+2*b=i+2*(a+b) by omega]
      rfl
  have bound (i k : ℕ) (hi : 3≤ i) (r) (hr : r∈Named.pairs i k) :
      ∀ x∈r.1, x≤ i+2*k := by
    induction k with
    | zero => simp [Named.pairs] at hr
    | succ k ih =>
      rw [Named.pairs,List.mem_append] at hr
      rcases hr with hr|hr
      · intro x hx; have := ih hr x hx; omega
      · simp only [Named.pair,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl <;> simp [nodeRow] <;> omega
  have shift (d i k : ℕ) (hi : 3≤ i) :
      (Named.pairs i k).map (shRow 3 d)=Named.pairs (i+d) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Named.pairs,List.map_append,ih]
      congr 1
      simp [Named.pair,shRow,nodeRow,sh,show ¬i+2*k<3 by omega,show ¬i+2*k+1<3 by omega,
        show ¬i+2*k+2<3 by omega]
      omega
  have l : (bare k).length=2+2*k := by simp [bare,base,len]; omega
  unfold Estep bare
  rw [←split 3 k k,←List.append_assoc]
  apply copied_snoc rfl (by simp) (by change 2≤(bare k).length; omega)
  rw [←shift (2*k) 3 k le_rfl]
  apply optMap_eq_map
  intro r hr
  rw [show (base++Named.pairs 3 k).length+1=3+2*k by change (bare k).length+1=_;omega,
    show (base++Named.pairs 3 k).length+2=3+2*k+1 by change (bare k).length+2=_;omega,
    show base.length+1=3 from rfl,ap_shift (by decide) (bound 3 k le_rfl r hr)]
  rfl

theorem spread (m : ℕ) : E F m=some (bare (2^m)) := by
  have go (m k : ℕ) : Eiter 3 m (bare k)=some (bare (k*2^m)) := by
    induction m generalizing k with
    | zero => simp [Eiter]
    | succ m ih =>
      rw [Eiter,step,Option.bind_some,ih]
      rw [show (k+k)*2^m=k*2^(m+1) by ring]
  rw [F,E_concat]
  change Eiter 3 m (bare 1)=_
  simpa using go m 1

theorem floor_iff : Ranked F ↔ ∀ m : ℕ, Ranked (bare (2^(m+1))) := by
  have cf : case F=.limit := by decide
  constructor
  · rintro ⟨α,h⟩ m
    obtain ⟨β,_,hb⟩ := below_E m cf (spread (m+1)) h
    exact ⟨β,hb⟩
  · intro h
    unfold Ranked at h
    choose f hf using h
    exact ⟨_,HasRankRaw.lim f _ cf (fun m=>spread (m+1)) hf⟩

theorem necessary (k : ℕ) (h : 2≤k) : Below F (startTape k) := by
  have pre : startTape 2<+:startTape k := by
    obtain ⟨d,rfl⟩ : ∃ d,k=2+d := ⟨k-2,by omega⟩
    have e : Stages.pairs 2 3 4 (2+d)=Stages.pairs 2 3 4 2 ++ Stages.pairs 2 3 (4+2) d := by
      rw [Stages.pairs,Stages.pairs,Stages.pairs,←List.range'_append_1,List.map_append]
    refine ⟨Stages.pairs 2 3 (4+2) d,?_⟩
    simp [startTape,e]
  have st : Stable F := stable_of_local (by decide)
  intro α
  exact Below.comp (below_prefix st (by decide) (q:=stage 2 1) (by decide))
    (Below.comp (below_moves (stages 2 1 (by decide)).1)
      (below_prefix (stable_of_local (by decide)) (by decide) pre))

theorem all_bare {k : ℕ} (h : 2≤k) (r : Ranked (startTape k)) :
    ∀ m : ℕ, Ranked (bare (2^(m+1))) := by
  obtain ⟨_,s⟩ := r
  obtain ⟨β,_,t⟩ := necessary k h s
  exact floor_iff.mp ⟨β,t⟩

theorem discrepancy (n : ℕ) :
    bare (n+1) = startTape 1 ++ Named.pairs 5 n ∧
    paired n = Named.prefix4 ++ Named.pairs 5 n := by
  refine ⟨?_,rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bare at ih ⊢
    rw [Named.pairs,←List.append_assoc,ih]
    rw [show Named.pairs 5 (n+1) = Named.pairs 5 n ++ Named.pair (5+2*n) from rfl,
      show 3+2*(n+1)=5+2*n by omega,List.append_assoc]

#print axioms spread
#print axioms floor_iff
#print axioms necessary
#print axioms all_bare
#print axioms discrepancy
end LogicUnity.Lanes.AstraA7.Floor
