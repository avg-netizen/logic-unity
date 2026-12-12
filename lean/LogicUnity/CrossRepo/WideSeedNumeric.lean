import LogicUnity.CrossRepo.WideFourthBare
import LogicUnity.CrossRepo.WideXSup

/-! The original nested E fans contribute only their
endpoint suprema. Combine them with the numerical packet
grammar to expose the exact remaining ordinal data. -/
namespace LogicUnity.CrossRepo.WideSeedNumeric

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNextLimit WideNextFrame WideSiblingDrain WideLimitPair
open LogicUnity.CrossRepo.WideFourthEndpoints WideFourthBare WidePacketMacro
open LogicUnity.CrossRepo.WideWarmNormalize WideXEndpoints WideXDrain WideWindowX WideXSup
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace WideCompletionWord
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves

theorem sigma_sup {ι : Type} {A : ι → Type} (f : (Σ i,A i)→Ordinal.{0}) :
    (⨆ i,⨆ a : A i ,f ⟨i,a⟩)=⨆ x,f x := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun i=>Ordinal.iSup_le (fun a=>Ordinal.le_iSup f ⟨i,a⟩))
  · apply Ordinal.iSup_le
    rintro ⟨i,a⟩
    exact (Ordinal.le_iSup (fun a : A i=>f ⟨i,a⟩) a).trans
      (Ordinal.le_iSup (fun i=>⨆ a : A i,f ⟨i,a⟩) i)

theorem sibling_sup :
    ∀ (n : ℕ) (F : Frame n) (f : Choices n→Ordinal.{0}),
      (∀ x,HasRankRaw (drain n F x).pattern (f x)) →
      HasRankRaw F.pattern (⨆ x,f x)
  | 0,F,f,h => by simpa [drain] using h PUnit.unit
  | n+1,F,f,h => by
    let g : ℕ→Ordinal.{0} := fun m=>⨆ x : Choices n,f (m,x)
    have all (m : ℕ) : HasRankRaw (F.next (m+1)).pattern (g m) :=
      sibling_sup n _ (fun x=>f (m,x)) (fun x=>h (m,x))
    have h' := HasRankRaw.lim g (fun m=>(F.next (m+1)).pattern) F.is_limit
      (fun m=>F.next_E (m+1)) all
    have flat : (⨆ m,g m)=⨆ i,f i := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup f (m,x)))
      · apply Ordinal.iSup_le
        rintro ⟨m,x⟩
        exact (Ordinal.le_iSup (fun x : Choices n=>f (m,x)) x).trans (Ordinal.le_iSup g m)
    exact flat ▸ h'

theorem paired_sup (F : Frame 0) (f : (Σ l : ℕ,Choices (2^(l+1)))→Ordinal.{0})
    (h : ∀ p,HasRankRaw (drain _ (F.withCount _) p.2).pattern (f p)) :
    HasRankRaw (paired (F.older++F.window) F.owner F.childAt) (⨆ p,f p) := by
  let Q := paired (F.older++F.window) F.owner F.childAt
  have pre : (F.older++F.window).length+1=F.childAt := by
    have := F.owner_at; have := F.window_at
    simp only [List.length_append]
    omega
  have nonzero : 3≤F.childAt := F.owner_large.trans F.window_nonempty.le
  have lp : case Q=.limit := by
    obtain ⟨R,e⟩ := F.base_in_older
    have shape : Q=base++(R++F.window++[nodeRow F.owner F.childAt])++
        [nodeRow F.childAt (F.childAt+1)] := by simp [Q,WideLimitPair.paired,←e,List.append_assoc]
    rw [shape,case_node]
    exact if_neg (by omega)
  have step (m : ℕ) : E Q (m+1)=some (F.withCount (2^(m+1))).pattern :=
    first_E _ _ _ _ pre F.window_nonempty nonzero
  let g : ℕ→Ordinal.{0} := fun m=>⨆ x : Choices (2^(m+1)),f ⟨m,x⟩
  have all (m : ℕ) : HasRankRaw (F.withCount (2^(m+1))).pattern (g m) :=
    sibling_sup _ _ (fun x=>f ⟨m,x⟩) (fun x=>h ⟨m,x⟩)
  have rank := HasRankRaw.lim g _ lp step all
  exact (sigma_sup f) ▸ rank

abbrev Args := Σ m : ℕ, Σ l : ℕ, Σ _ : Choices (2^(l+1)), Σ j : ℕ, Σ _ : Choices (2^(j+1)-1),
  Σ _ : ℕ, Σ t : ℕ, Choices (2^(t+1)-1)

def endpoint : Args → Pat
  | ⟨m,l,x,j,y,z,t,w⟩ => fourthCold m l x j y z t w

noncomputable def stateAt (i : Args) : State (2^(i.1+1)-2) :=
  match i with
  | ⟨m,l,x,j,y,z,t,w⟩ => fourthState m l x j y z t w

theorem stateAt_code (i : Args) : (stateAt i).code=endpoint i := by
  rcases i with ⟨m,l,x,j,y,z,t,w⟩
  rfl

theorem seed_sup_fourth (f : Args→Ordinal.{0}) (h : ∀ i,HasRankRaw (endpoint i) (f i)) :
    HasRankRaw seed (⨆ i,f i) := by
  classical
  let R3 (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) (z : ℕ) :=
    ⨆ t,⨆ w : Choices (2^(t+1)-1),f ⟨m,l,x,j,y,z,t,w⟩
  let R2 (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :=
    ⨆ z,R3 m l x j y z
  let R1 (m l : ℕ) (x : Choices (2^(l+1))) :=
    ⨆ j,⨆ y : Choices (2^(j+1)-1),R2 m l x j y
  let R0 (m : ℕ) := ⨆ l,⨆ x : Choices (2^(l+1)),R1 m l x
  have r3 (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) (z : ℕ) :
      HasRankRaw (thirdMixed m l x j y z) (R3 m l x j y z) := by
    obtain ⟨k,C,T,_,hh,b,_,_,_,_,em⟩ := thirdMixed_spec m l x j y z
    have mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
      rw [thirdMixed,em]; rfl
    let g : (Σ t : ℕ,Choices (2^(t+1)-1))→Ordinal.{0} := fun a=>f ⟨m,l,x,j,y,z,a.1,a.2⟩
    have all (a : Σ t : ℕ,Choices (2^(t+1)-1)) :
        HasRankRaw (xDrain _ (frameOfWindow T.window hh T.older b _) a.2).pattern (g a) := by
      have hr := h ⟨m,l,x,j,y,z,a.1,a.2⟩
      change HasRankRaw (fourthCold m l x j y z a.1 a.2) (g a) at hr
      rwa [fourthCold,fourthCold_eq m l x j y z T hh b mix a.1 a.2] at hr
    rw [mix,show R3 m l x j y z=⨆ a,g a from sigma_sup g]
    exact mixed_sup T.window hh T.older b g all
  have r2 (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
      HasRankRaw (coldNext m l x j y) (R2 m l x j y) := by
    have data (z : ℕ) : ∃ B,E (coldNext m l x j y) (z+1)=some B ∧
        Replay (7*2^m+2) B (thirdMixed m l x j y z) := by
      obtain ⟨_,C,_,_,_,_,_,_,e,r,_⟩ := thirdMixed_spec m l x j y z
      exact ⟨C.pattern,e,r⟩
    choose B e run using data
    exact (limit_rank_iff_replay (coldNext_limit m l x j y) e run).mpr ⟨_,r3 m l x j y,rfl⟩
  have r1 (m l : ℕ) (x : Choices (2^(l+1))) :
      HasRankRaw (mixedNext m l x) (R1 m l x) := by
    obtain ⟨_,lim,⟨K⟩⟩ := mixedNext_spec m l x
    choose B e run using mixed_to_x K
    let g : ℕ→Ordinal.{0} := fun j=>⨆ y : Choices (2^(j+1)-1),R2 m l x j y
    have all (j : ℕ) : HasRankRaw (xFrame K (2^(j+1)-1)).pattern (g j) := by
      apply xDrain_sup
      intro y
      simpa only [coldNext_eq m l x j y K] using r2 m l x j y
    exact (limit_rank_iff_replay lim e run).mpr ⟨g,all,rfl⟩
  have r0 (m : ℕ) : HasRankRaw (nextLimit m) (R0 m) := by
    let F := nextFrame m
    let g : (Σ l : ℕ,Choices (2^(l+1)))→Ordinal.{0} := fun a=>R1 m a.1 a.2
    have all (a : Σ l : ℕ,Choices (2^(l+1))) :
        HasRankRaw (drain _ (F.withCount _) a.2).pattern (g a) :=
      (mixedNext_spec m a.1 a.2).1.rank_iff.mpr (r1 m a.1 a.2)
    have eq : nextLimit m=paired (F.older++F.window) F.owner F.childAt :=
      (Classical.choose_spec (nextLimit_frame m)).1
    rw [eq,show R0 m=⨆ a,g a from sigma_sup g]
    exact paired_sup F g all
  have rank := seed_rank_iff.mpr ⟨R0,r0,rfl⟩
  have flatten : (⨆ m,R0 m)=⨆ i,f i := by
    apply le_antisymm
    · apply Ordinal.iSup_le; intro m
      apply Ordinal.iSup_le; intro l
      apply Ordinal.iSup_le; intro x
      apply Ordinal.iSup_le; intro j
      apply Ordinal.iSup_le; intro y
      apply Ordinal.iSup_le; intro z
      apply Ordinal.iSup_le; intro t
      apply Ordinal.iSup_le; intro w
      exact Ordinal.le_iSup f ⟨m,l,x,j,y,z,t,w⟩
    · apply Ordinal.iSup_le
      rintro ⟨m,l,x,j,y,z,t,w⟩
      have a : f ⟨m,l,x,j,y,z,t,w⟩≤R3 m l x j y z :=
        (Ordinal.le_iSup (fun w=>f ⟨m,l,x,j,y,z,t,w⟩) w).trans
          (Ordinal.le_iSup (fun t=>⨆ w : Choices (2^(t+1)-1),f ⟨m,l,x,j,y,z,t,w⟩) t)
      have b : R3 m l x j y z≤R2 m l x j y := Ordinal.le_iSup (R3 m l x j y) z
      have c : R2 m l x j y≤R1 m l x :=
        (Ordinal.le_iSup (R2 m l x j) y).trans
          (Ordinal.le_iSup (fun j=>⨆ y : Choices (2^(j+1)-1),R2 m l x j y) j)
      have d : R1 m l x≤R0 m :=
        (Ordinal.le_iSup (R1 m l) x).trans
          (Ordinal.le_iSup (fun l=>⨆ x : Choices (2^(l+1)),R1 m l x) l)
      exact a.trans (b.trans (c.trans (d.trans (Ordinal.le_iSup R0 m))))
  exact flatten ▸ rank

abbrev AllLeaves := Σ i : Args,Leaves (compiled (width_even i.1)) (stateAt i)

theorem seed_rank_sup_bare {α : Ordinal.{0}} (rank : HasRankRaw seed α) :
    α=⨆ a : AllLeaves,value a.2.1 := by
  have all := seed_rank_iff_fourth_cold.mp ⟨α,rank⟩
  have Values (i : Args) : HasRankRaw (endpoint i) (value (endpoint i)) := by
    rcases i with ⟨m,l,x,j,y,z,t,w⟩
    exact value_rank (all m l x j y z t w)
  have src := seed_sup_fourth (fun i=>value (endpoint i)) Values
  rw [hasRankRaw_unique rank src]
  have flat := sigma_sup (fun a : AllLeaves=>value a.2.1)
  rw [←flat]
  congr 1
  funext i
  have h : HasRankRaw (stateAt i).code (value (endpoint i)) := by rw [stateAt_code]; exact Values i
  exact packet_rank_sup_bare (width_even i.1) (stateAt i) h

theorem seed_rank_iff_exact_bare {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ a : AllLeaves,Ranked a.2.1) ∧
      α=⨆ a : AllLeaves,value a.2.1 := by
  constructor
  · intro r
    refine ⟨?_,seed_rank_sup_bare r⟩
    have all := seed_rank_iff_bare_reachable.mp ⟨α,r⟩
    intro a
    rcases a with ⟨⟨m,l,x,j,y,z,t,w⟩,⟨P,R,path,leaf⟩⟩
    exact all m l x j y z t w R P path leaf
  · rintro ⟨all,h⟩
    have existsRank : Ranked seed := seed_rank_iff_bare_reachable.mpr (by
      intro m l x j y z t w R P path leaf
      exact all ⟨⟨m,l,x,j,y,z,t,w⟩,⟨P,R,path,leaf⟩⟩)
    obtain ⟨β,r⟩ := existsRank
    exact ((seed_rank_sup_bare r).trans h.symm) ▸ r

end LogicUnity.CrossRepo.WideSeedNumeric

#print axioms LogicUnity.CrossRepo.WideSeedNumeric.seed_sup_fourth
#print axioms LogicUnity.CrossRepo.WideSeedNumeric.seed_rank_sup_bare
#print axioms LogicUnity.CrossRepo.WideSeedNumeric.seed_rank_iff_exact_bare
