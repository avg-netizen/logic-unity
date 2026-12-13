import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptOrigins

/-! The least set of old names a completion needs to
add, before any semantic rank certification. Only the
old sides of the routed chains need agree to transport
this ledger. The newly created faces may differ. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {H K B : Pat} {Γ E : List ℕ} {L : ℕ→Prop} {f : ℕ→ℕ} {x : ℕ}

def completionOldDebt (Γ : List ℕ) (H B : Pat) : Finset ℕ :=
  (B.toFinset.filter (fun r=>suitable r.1=true)).biUnion fun r=>
    (names (H++B) r).toFinset.filter (fun x=>3≤x ∧ x≤H.length ∧ x∉Γ)

theorem completionOldDebt_mem :
    x∈completionOldDebt Γ H B ↔
      3≤x ∧ x≤H.length ∧ x∉Γ ∧ ∃ r∈B,suitable r.1=true ∧ x∈names (H++B) r := by
  simp only [completionOldDebt,Finset.mem_biUnion,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨r,⟨mr,g⟩,m,lo,hi,no⟩
    exact ⟨lo,hi,no,r,mr,g,m⟩
  · rintro ⟨lo,hi,no,r,mr,g,m⟩
    exact ⟨r,⟨mr,g⟩,m,lo,hi,no⟩

theorem completionOldDebt_add : completionOldDebt (E++Γ) H B=completionOldDebt Γ H B\E.toFinset := by
  ext x
  rw [Finset.mem_sdiff,List.mem_toFinset,completionOldDebt_mem,completionOldDebt_mem]
  simp only [List.mem_append,not_or]
  tauto

theorem paid_after_completion_iff_contains_debt
    (v : Valid (H++B)) (st : Stable H)
    (initial : TileOlderPaid Γ (H++B) (H.length+1)) :
    TileOlderPaid (E++Γ) (finish (H++B)) (H.length+1) ↔
      completionOldDebt Γ H B⊆E.toFinset := by
  have init : TileOlderPaid (E++Γ) (H++B) (H.length+1) :=
    fun t mt x mx lo hi=>List.mem_append_right _ (initial t mt x mx lo hi)
  rw [paid_tile_finish_iff v st init]
  constructor
  · intro all x mx
    obtain ⟨lo,hi,no,r,mr,g,m⟩ := completionOldDebt_mem.mp mx
    rcases List.mem_append.mp (all r mr g x m lo (by omega)) with v|v
    · exact List.mem_toFinset.mpr v
    exact (no v).elim
  · intro all r mr g x mx lo hi
    by_cases named : x∈Γ
    · exact List.mem_append_right _ named
    exact List.mem_append_left _ (List.mem_toFinset.mp
      (all (completionOldDebt_mem.mpr ⟨lo,by omega,named,r,mr,g,mx⟩)))

/-- Match only the old part of each packet, without any
requirement that the new rows complete to equal shape. -/
def OldCompletionRoutes (H K B : Pat) (f : ℕ→ℕ) : Prop :=
  ∀ r∈B,suitable r.1=true →
    (names (K++B.map (mapRow f)) (mapRow f r)).filter (fun x=>decide (x≤K.length))=
      ((names (H++B) r).filter (fun x=>decide (x≤H.length))).map f

theorem old_completion_routes_of_full
    (v : Valid (K++B.map (mapRow f))) (F : Ren H.length K.length L f)
    (cover : ∀ r∈B,suitable r.1=true → ∀ x∈names (H++B) r,L x)
    (routes : Routes (H++B) (K++B.map (mapRow f)) f B) :
    OldCompletionRoutes H K B f := by
  intro r mr yes
  have mapSuit : suitable (mapRow f r).1=suitable r.1 := by simp [mapRow,suitable]
  have m := List.mem_append_right K (List.mem_map_of_mem (f:=mapRow f) mr)
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem m
  have atR := eq ▸ v.rows j hj
  have b := gap_bounds atR (mapSuit.trans yes)
  have namesEq := (names_iff v b.1 (by omega)).mpr (routes r mr yes)
  rw [namesEq,List.filter_map]
  congr 1
  apply List.filter_congr
  intro x mx
  have eq : f x≤K.length ↔ x≤H.length := by
    constructor
    · intro h
      by_contra! late
      rw [F.shift _ late] at h
      have := F.le
      omega
    exact F.low (cover _ mr yes _ mx)
  simp only [Function.comp_apply,decide_eq_decide]
  exact eq

/-- The exact old debt is carried by a sparse renaming
even if the generated (non-old) parts of the routes
are different. This is equality of ledgers, not an
assumption of equality of receiving tapes. -/
theorem completionOldDebt_map (F : Ren H.length K.length L f)
    (saved : ∀ x∈Γ,L x)
    (oldNames : ∀ r∈B,suitable r.1=true → ∀ x∈names (H++B) r,x≤H.length → L x)
    (routes : OldCompletionRoutes H K B f) :
    completionOldDebt (Γ.map f) K (B.map (mapRow f))=
      (completionOldDebt Γ H B).image f := by
  ext y
  rw [completionOldDebt_mem,Finset.mem_image]
  constructor
  · rintro ⟨high,old,unsaved,t,mt,good,occurs⟩
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
    have awake : suitable r.1=true := by simpa only [mapRow,suitable,List.length_map] using good
    have inFilt : y∈(names (K++B.map (mapRow f)) (mapRow f r)).filter (fun x=>decide (x≤K.length)) :=
      List.mem_filter.mpr ⟨occurs,decide_eq_true_eq.mpr old⟩
    rw [routes r mr awake] at inFilt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp inFilt
    obtain ⟨contains,below⟩ := List.mem_filter.mp mx
    have lo : 3≤x := by
      by_contra! small
      rw [F.fix _ (by omega)] at high
      omega
    exact ⟨x,completionOldDebt_mem.mpr
      ⟨lo,decide_eq_true_eq.mp below,fun m=>unsaved (List.mem_map_of_mem m),r,mr,awake,contains⟩,rfl⟩
  rintro ⟨x,mx,rfl⟩
  obtain ⟨lo,old,unsaved,r,mr,good,occur⟩ := completionOldDebt_mem.mp mx
  have marked := oldNames _ mr good _ occur old
  have inFilt : f x∈((names (H++B) r).filter (fun z=>decide (z≤H.length))).map f := List.mem_map_of_mem (f:=f)
    (List.mem_filter.mpr ⟨occur,decide_eq_true_eq.mpr old⟩)
  rw [←routes r mr good] at inFilt
  have actual := (List.mem_filter.mp inFilt).1
  refine ⟨F.big marked lo,F.low marked old,?_,mapRow f r,List.mem_map_of_mem mr,?_,actual⟩
  · intro m
    obtain ⟨w,mw,h⟩ := List.mem_map.mp m
    have same : w=x := by
      rcases lt_trichotomy w x with left|eq|right
      · exact ((F.lt (saved _ mw) marked left).ne h).elim
      · exact eq
      exact ((F.lt marked (saved _ mw) right).ne' h).elim
    exact unsaved (same ▸ mw)
  simpa only [mapRow,suitable,List.length_map] using good

#print axioms paid_after_completion_iff_contains_debt
#print axioms completionOldDebt_map
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
