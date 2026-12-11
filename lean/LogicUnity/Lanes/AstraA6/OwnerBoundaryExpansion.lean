import LogicUnity.Lanes.AstraA6.OwnerWindowRank

/-! The next genuine fundamental step after the shrinking BO window
reaches its old owner. It duplicates the entire suffix from the old
pivot, not just the final one-row window. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def escapedBlocks (h : ℕ) (B : Pat) : ℕ→Pat
  | 0=>[]
  | k+1=>escapedBlocks h B k++B.map (mapRow (sh h (B.length*k)))

theorem escapedBlocks_length (h : ℕ) (B : Pat) (k : ℕ) :
    (escapedBlocks h B k).length=B.length*k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [escapedBlocks,ih,Nat.mul_succ]

def escapedOwnerChild (a : ℕ) (P : Pat) (m : ℕ) : Pat :=
  P.take (a+1)++escapedBlocks (a+2) (P.drop (a+1)) (2^m)

theorem E_escaped_owner {a j : ℕ} {P : Pat} (alo : a+2≤P.length)
    (hp : EndBound P) (ha : 0<a) (m : ℕ) :
    E (P++[nodeRow (a+2) j]) m=some (escapedOwnerChild a P m) := by
  let U := P.take (a+1)
  let B := P.drop (a+1)
  have eq : U++B=P := List.take_append_drop _ _
  have hu : U.length+1=a+2 := by simp [U,Nat.min_eq_left (show a+1≤P.length by omega)]
  have pos : 0<B.length := by simp only [B,List.length_drop]; omega
  have bd (r : Row × ℕ) (hr : r∈B) (x : ℕ) (hx : x∈r.1) :
      x≤a+2+B.length := by
    have H := hp r (List.mem_of_mem_drop hr) x hx
    simp only [B,List.length_drop]
    omega
  have same (k : ℕ) :
      (suffixLayout (a+2) B pos bd).blocks (a+2) k=escapedBlocks (a+2) B k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Layout.blocks,escapedBlocks,ih]
      simp only [suffixLayout,Nat.add_sub_cancel_left]
  have H := E_suffix hu (by omega : 3≤a+2) pos bd j m
  rw [eq,same] at H
  exact H

theorem escapedOwnerChild_length {a : ℕ} {P : Pat} (alo : a+2≤P.length) (m : ℕ) :
    (escapedOwnerChild a P m).length=a+1+(P.length-(a+1))*2^m := by
  simp [escapedOwnerChild,escapedBlocks_length,Nat.min_eq_left (show a+1≤P.length by omega)]

/-- Recover the numeric, stability and limit invariants at the final
old-pivot boundary, uniformly over every width and entire choice path. -/
theorem ownerWindowBoundary_shape {a k : ℕ} (w : ℕ) :
    ∀ {U : Pat} {p : ℕ}, OwnerWindowPrefix U a p (k+1) →
      ∀ c : WindowChoices w, ∃ P : Pat,
        ownerWindowBoundary a w U p c=P++[nodeRow (a+2) (P.length+1)] ∧
        a+2≤P.length ∧ EndBound P ∧ Stable P ∧ Raw.case (ownerWindowBoundary a w U p c)=.limit := by
  induction w with
  | zero=>
    intro U p ctx m
    let t := 2^(m+1)-1
    let P := U++ownerWindows a p 0 t
    have len : P.length+1=p+t := by
      have H := ctx.length_eq
      simp only [P,List.length_append,ownerWindows_length,Nat.zero_add,Nat.one_mul]
      omega
    have hIn := ctx.anchor_in
    have alo : a+2≤P.length := by
      simp only [P,List.length_append,ownerWindows_length]; omega
    have hb : EndBound P := ownerWindows_endBound ctx.endBound ctx.length_eq
      (by have := ctx.length_eq; omega) 0 t
    have hs : Stable P := stable_append_owner_windows a p 0 t ctx.stable hIn ctx.anchor
    have hL := (owner_singleton_window_boundary ctx m).2.2
    refine ⟨P,?_,alo,hb,hs,hL⟩
    change P++[nodeRow (a+2) (p+t)]=_
    rw [len]
  | succ w ih=>
    intro U p ctx c
    exact ih (owner_window_positive_step ctx w c.1).1 c.2

/-- Exact family to analyze beyond the last, narrow BO window. -/
theorem ownerWindowBoundary_expansion {a k : ℕ} (w : ℕ) {U : Pat} {p : ℕ}
    (ctx : OwnerWindowPrefix U a p (k+1)) (apos : 0<a) (c : WindowChoices w) :
    ∃ P : Pat, EndBound P ∧ Stable P ∧ a+2≤P.length ∧
      Raw.case (ownerWindowBoundary a w U p c)=.limit ∧
      ∀ m, E (ownerWindowBoundary a w U p c) m=some (escapedOwnerChild a P m) := by
  obtain ⟨P,eq,hlo,hb,hs,kind⟩ := ownerWindowBoundary_shape w ctx c
  exact ⟨P,hb,hs,hlo,kind,fun m=>eq.symm ▸ E_escaped_owner hlo hb apos m⟩

theorem firstLimitOwnerBoundary_expansion (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) :
    ∃ P : Pat, EndBound P ∧ Stable P ∧ (n+1)*(n+1+4)+2≤P.length ∧
      Raw.case (firstLimitOwnerBoundary n m c)=.limit ∧
      ∀ j, E (firstLimitOwnerBoundary n m c) j=some (escapedOwnerChild ((n+1)*(n+1+4)) P j) := by
  have p : 0<(n+1)*(n+1+4) := by positivity
  unfold firstLimitOwnerBoundary
  exact ownerWindowBoundary_expansion _ (Classical.choose_spec (first_limit_child_opens_window n m)).1 p c

noncomputable def firstLimitEscapedChild (n m : ℕ) (c : WindowChoices (windowWidthIndex m))
    (j : ℕ) : Pat :=
  escapedOwnerChild ((n+1)*(n+1+4)) (Classical.choose (firstLimitOwnerBoundary_expansion n m c)) j

theorem firstLimitOwnerBoundary_rank_iff_expanded (n m : ℕ)
    (c : WindowChoices (windowWidthIndex m)) {α : Ordinal.{0}} :
    HasRankRaw (firstLimitOwnerBoundary n m c) α ↔
      ∃ f : ℕ→Ordinal.{0},
        (∀ j, HasRankRaw (firstLimitEscapedChild n m c (j+1)) (f j)) ∧ α=⨆ j, f j := by
  have spec := Classical.choose_spec (firstLimitOwnerBoundary_expansion n m c)
  have kind := spec.2.2.2.1
  have Eeq : ∀ j, E (firstLimitOwnerBoundary n m c) j=some (firstLimitEscapedChild n m c j) :=
    spec.2.2.2.2
  constructor
  · intro h
    cases h with
    | zero z | del z _ | succ z _ | trans z _ _ => rw [kind] at z; cases z
    | lim f q _ eq ranks =>
      exact ⟨f,fun j=>Option.some.inj ((eq j).symm.trans (Eeq (j+1))) ▸ ranks j,rfl⟩
  · rintro ⟨f,ranks,rfl⟩
    exact HasRankRaw.lim f (fun j=>firstLimitEscapedChild n m c (j+1)) kind
      (fun j=>Eeq (j+1)) ranks

/-- The remaining BO question is rank existence of the explicit
expanded children; the escape boundary itself adds only a supremum. -/
theorem bo_rank_iff_expanded_owner_children :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) (j : ℕ),
        ∃ α, HasRankRaw (firstLimitEscapedChild n m c (j+1)) α := by
  rw [bo_rank_iff_owner_boundaries]
  constructor
  · intro H n m c j
    obtain ⟨α,r⟩ := H n m c
    obtain ⟨f,h,_⟩ := (firstLimitOwnerBoundary_rank_iff_expanded n m c).mp r
    exact ⟨f j,h j⟩
  · intro H n m c
    choose f hf using H n m c
    exact ⟨_,(firstLimitOwnerBoundary_rank_iff_expanded n m c).mpr ⟨f,hf,rfl⟩⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.ownerWindowBoundary_expansion

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_expanded_owner_children
