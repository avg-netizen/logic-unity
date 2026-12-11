import LogicUnity.Lanes.AstraA6.OwnerWindowDescent
import LogicUnity.Lanes.AstraA6.FirstLimitTrace

/-! Collapse the finite-width part of the original BO continuation
into one exact supremum over its final owner-boundary patterns. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

private abbrev O := Ordinal.{0}

def ownerWindowState (U : Pat) (a p w : ℕ) : Pat :=
  U ++ ownerWindow a p w ++ [nodeRow p (p+w+1)]

abbrev WindowChoices : ℕ → Type
  | 0 => ℕ
  | w+1 => ℕ × WindowChoices w

def nextWindowPrefix (U : Pat) (a p w m : ℕ) : Pat :=
  U ++ ownerWindows a p (w+1) (2^(m+1)-1)

def nextWindowPivot (p w m : ℕ) : ℕ := p+(w+2)*(2^(m+1)-1)

def ownerWindowBoundary (a : ℕ) : (w : ℕ) → Pat → ℕ → WindowChoices w → Pat
  | 0,U,p,m =>
    U ++ ownerWindows a p 0 (2^(m+1)-1) ++ [nodeRow (a+2) (p+(2^(m+1)-1))]
  | w+1,U,p,path =>
    ownerWindowBoundary a w (nextWindowPrefix U a p w path.1) (nextWindowPivot p w path.1) path.2

private theorem moves_rank_iff {p q : Pat} {k : ℕ} {α : O}
    (hm : moves k p = some q) : HasRankRaw p α ↔ HasRankRaw q α := by
  induction k generalizing p with
  | zero => obtain rfl := Option.some.inj hm; exact Iff.rfl
  | succ k ih =>
    simp only [moves] at hm
    split at hm
    · next hc =>
      obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp hm
      rw [←ih he]
      constructor
      · intro hp
        cases hp with
        | zero h | del h _ | succ h _ | lim _ _ h _ _ => rw [hc] at h; cases h
        | trans _ h hr => exact Option.some.inj (h.symm.trans hz) ▸ hr
      · exact HasRankRaw.trans hc hz
    · contradiction

private theorem normalized_limit_rank_iff {p : Pat} {q r : ℕ→Pat} {steps : ℕ} {α : O}
    (kind : Raw.case p = .limit) (eq : ∀ m, E p (m+1)=some (q m))
    (move : ∀ m, moves steps (q m)=some (r m)) :
    HasRankRaw p α ↔ ∃ f : ℕ→O, (∀ m, HasRankRaw (r m) (f m)) ∧ α=⨆ m, f m := by
  constructor
  · intro h
    cases h with
    | zero h | del h _ | succ h _ | trans h _ _ => rw [kind] at h; cases h
    | lim f q' _ eq' ranks =>
      refine ⟨f,fun m=>?_,rfl⟩
      have E : q' m=q m := Option.some.inj ((eq' m).symm.trans (eq m))
      exact (moves_rank_iff (move m)).mp (E ▸ ranks m)
  · rintro ⟨f,hr,rfl⟩
    exact HasRankRaw.lim f q kind eq (fun m=>(moves_rank_iff (move m)).mpr (hr m))

private theorem owner_window_state_limit {U : Pat} {a p d : ℕ}
    (ctx : OwnerWindowPrefix U a p d) (w : ℕ) :
    Raw.case (ownerWindowState U a p w)=.limit := by
  obtain ⟨xs,eq⟩ := ctx.starts
  have plen := ctx.length_eq
  have alo := ctx.anchor_in
  have p0 : p≠0 := by omega
  have parts : 0<(xs++ownerWindow a p w).length := by
    simp [eq] at alo
    simp only [List.length_append,ownerWindow_length]
    omega
  have h := shifted_successor_output_case (c:=p-2) (j:=p+w+1) parts
  change Raw.case (([([0,1,2],1)] : Pat) ++ (xs++ownerWindow a p w) ++
    [([0,1,2,p-2+2,p+w+1,p+w+1+1],3)])=.limit at h
  rw [show p-2+2=p by omega] at h
  simpa [ownerWindowState,nodeRow,eq,p0,List.append_assoc] using h

private theorem nested_window_sup {w : ℕ} (f : WindowChoices (w+1)→O) :
    (⨆ m : ℕ, ⨆ c : WindowChoices w, f (m,c)) = ⨆ p : WindowChoices (w+1), f p := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro m
    apply Ordinal.iSup_le
    intro c
    exact Ordinal.le_iSup f (m,c)
  · apply Ordinal.iSup_le
    intro p
    exact (Ordinal.le_iSup (fun c=>f (p.1,c)) p.2).trans
      (Ordinal.le_iSup (fun m : ℕ=>⨆ c : WindowChoices w,f (m,c)) p.1)

/-- Every active-window rank is exactly the supremum of the ranks at
its final owner boundaries, and conversely such a family suffices. The
boundary depth is w+1 because the active width is w+1. -/
theorem owner_window_rank_iff_boundaries {a k : ℕ} (w : ℕ) :
    ∀ {U : Pat} {p : ℕ} (ctx : OwnerWindowPrefix U a p (k+1)) {α : O},
      HasRankRaw (ownerWindowState U a p w) α ↔
      ∃ f : WindowChoices w→O,
        (∀ path, HasRankRaw (ownerWindowBoundary a w U p path) (f path)) ∧
        α=⨆ path, f path := by
  classical
  induction w with
  | zero =>
    intro U p ctx α
    exact normalized_limit_rank_iff (owner_window_state_limit ctx 0)
      (fun m=>(owner_singleton_window_boundary ctx m).1)
      (fun m=>(owner_singleton_window_boundary ctx m).2.1)
  | succ w ih =>
    intro U p ctx α
    let V := nextWindowPrefix U a p w
    let q := nextWindowPivot p w
    let J (m : ℕ) := q m+w+1
    let copied (m : ℕ) := V m ++ ownerWindow a (q m) w ++ [windowSix a (q m) (J m)]
    let norm (m : ℕ) := ownerWindowState (V m) a (q m) w
    have next (m : ℕ) : OwnerWindowPrefix (V m) a (q m) (k+1) :=
      (owner_window_positive_step ctx w m).1
    have Eeq (m : ℕ) : E (ownerWindowState U a p (w+1)) (m+1)=some (copied m) := by
      simpa only [ownerWindowState,show p+(w+1)+1=p+w+2 by omega,copied,V,q,J,
        nextWindowPrefix,nextWindowPivot] using (owner_window_positive_step ctx w m).2.1
    have move (m : ℕ) : moves (k+1) (copied m)=some (norm m) :=
      (owner_window_positive_step ctx w m).2.2.1
    rw [normalized_limit_rank_iff (owner_window_state_limit ctx (w+1)) Eeq move]
    constructor
    · rintro ⟨f,hf,eq⟩
      choose g hg ge using fun m=>(ih (next m)).mp (hf m)
      let Q (path : WindowChoices (w+1)) := g path.1 path.2
      refine ⟨Q,fun path=>hg path.1 path.2,?_⟩
      rw [eq,←nested_window_sup Q]
      apply congrArg (fun f : ℕ→O => ⨆ m, f m)
      funext m
      exact ge m
    · rintro ⟨f,hf,eq⟩
      let g (m : ℕ) := ⨆ p : WindowChoices w, f (m,p)
      refine ⟨g,fun m=>(ih (next m)).mpr ⟨fun c=>f (m,c),fun c=>hf (m,c),rfl⟩,?_⟩
      exact eq.trans (nested_window_sup f).symm

private noncomputable def chosenWindowPrefix (n m : ℕ) : Pat :=
  Classical.choose (first_limit_child_opens_window n m)

def windowWidthIndex (m : ℕ) : ℕ := 2^(m+1)-1

noncomputable def firstLimitOwnerBoundary (n m : ℕ)
    (c : WindowChoices (windowWidthIndex m)) : Pat :=
  ownerWindowBoundary ((n+1)*(n+1+4)) (windowWidthIndex m)
    (chosenWindowPrefix n m) ((n+1)*(n+1+4)+3) c

/-- Every positive first limit reduces exactly to the family of boundary
patterns reached after its first child and all the narrowing windows. -/
theorem first_limit_rank_iff_owner_boundaries (n : ℕ) {α : O} :
    HasRankRaw (L (n+1)) α ↔
      ∃ f : (m : ℕ) → WindowChoices (windowWidthIndex m) → O,
        (∀ m c, HasRankRaw (firstLimitOwnerBoundary n m c) (f m c)) ∧
        α=⨆ m, ⨆ c, f m c := by
  classical
  let a := (n+1)*(n+1+4)
  let p := a+3
  let U m := chosenWindowPrefix n m
  let q m := U m ++ ownerWindow a p (windowWidthIndex m+1)
  let z m := ownerWindowState (U m) a p (windowWidthIndex m)
  have spec (m : ℕ) := Classical.choose_spec (first_limit_child_opens_window n m)
  have C (m : ℕ) : OwnerWindowPrefix (U m) a p (n+1) := (spec m).1
  have Eeq (m : ℕ) : E (L (n+1)) (m+1)=some (q m) := (spec m).2.1
  have move (m : ℕ) : moves (n+1) (q m)=some (z m) := (spec m).2.2
  rw [normalized_limit_rank_iff (L_case n) Eeq move]
  constructor
  · rintro ⟨f,hf,eq⟩
    choose g hg he using fun m=>(owner_window_rank_iff_boundaries (windowWidthIndex m) (C m)).mp (hf m)
    refine ⟨g,hg,?_⟩
    rw [eq]
    apply congrArg (fun f : ℕ→O => ⨆ m, f m)
    funext m
    exact he m
  · rintro ⟨f,hf,eq⟩
    refine ⟨fun m=>⨆ c, f m c,fun m=>?_,eq⟩
    exact (owner_window_rank_iff_boundaries (windowWidthIndex m) (C m)).mpr ⟨f m,hf m,rfl⟩

/-- The whole BO rank is equivalent to rank existence at the exposed
owner-boundary patterns. This removes every finite countdown step,
but does not presume ranks at the remaining boundary. -/
theorem bo_rank_iff_owner_boundaries :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)),
        ∃ α, HasRankRaw (firstLimitOwnerBoundary n m c) α := by
  classical
  constructor
  · rintro ⟨α,hα⟩ n m c
    obtain ⟨β,_,hb⟩ := firstLimit_rank_of_bo uniformTrace hα (Nat.succ_pos n)
    obtain ⟨f,hf,_⟩ := (first_limit_rank_iff_owner_boundaries n).mp hb
    exact ⟨f m c,hf m c⟩
  · intro h
    choose f hf using h
    have ranks (n : ℕ) : HasRankRaw (L (n+1)) (⨆ m, ⨆ c, f n m c) :=
      (first_limit_rank_iff_owner_boundaries n).mpr ⟨f n,hf n,rfl⟩
    exact ⟨_,bo_rank_of_firstLimits (fun n=>⨆ m, ⨆ c, f n m c) ranks⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.owner_window_rank_iff_boundaries

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_owner_boundaries
