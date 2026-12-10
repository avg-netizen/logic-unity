import LogicUnity.Lanes.AstraA2.Owners

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

def rootLayout : Layout where
  floor := 3
  width := 1
  pos := by decide
  atRow a := [nodeRow 0 a]
  len _ _ := rfl
  bound j h r hr v hv := by obtain rfl := List.mem_singleton.mp hr; simp [nodeRow] at hv; omega
  move a j d ha hj := by
    simp only [List.map_cons,List.map_nil,mapRow_nodeRow (shift_sh ha) hj,(shift_sh ha).z0]

theorem root_adds : rootLayout.Adds (ω^(0 : O)) := by
  intro R α a ha hs hr
  have ht : Top5 (.child .nil .nil) := .child .nil .nil
  have e : graft (base ++ R) (.child .nil .nil) = (base ++ R) ++ rootLayout.atRow a := by
    simp [graft,enc5,size5,rootLayout,← ha]
  rw [← e]
  exact ⟨stable_graft hs ht,by simpa [t5,val5] using rank_graft hs hr ht⟩

def owners : ℕ → Layout
  | 0 => rootLayout
  | n+1 => (owners n).withOwner

theorem owners_floor : ∀ n, (owners n).floor = 3
  | 0 => rfl
  | n+1 => by simp [owners,Layout.withOwner,owners_floor n]

theorem owners_width : ∀ n, (owners n).width = 1+5*n
  | 0 => rfl
  | n+1 => by simp [owners,Layout.withOwner,owners_width n]; omega

theorem owners_rows (a : ℕ) : ∀ n, (owners n).atRow a = [nodeRow 0 a] ++ (ownerLayout a).blocks (a+1) n
  | 0 => rfl
  | n+1 => by
    change (owners n).atRow a ++ ownerBlock a (a+(owners n).width) =
      [nodeRow 0 a] ++ ((ownerLayout a).blocks (a+1) n ++ ownerBlock a (a+1+5*n))
    rw [owners_rows a n,owners_width,List.append_assoc,Nat.add_assoc]

theorem owners_adds (n : ℕ) : (owners n).Adds (ω^(siblingOrdinal*n)) := by
  induction n with
  | zero =>
    intro R α a ha hs hr
    simpa only [owners,Nat.cast_zero,mul_zero] using root_adds ha hs hr
  | succ n ih =>
    intro R α a ha hs hr
    rw [Nat.cast_succ,mul_add_one]
    exact (owners n).adds_withOwner (fun {_ _ _} => ih) (owners_floor n).le ha hs hr

/-- The leaf is a child of the owner itself (row four in the unshifted pattern). -/
def ownerLeaf (a : ℕ) := doubleBlock a ++ [nodeRow (a+1) (a+6)]

noncomputable def ownerLimit : O := ω^(siblingOrdinal*ω)

theorem ownerLimit_eq : ownerLimit = siblingOrdinal^ω := by
  have he : ω^siblingOrdinal = siblingOrdinal := sibling_least.1 0
  rw [ownerLimit,opow_mul,he]

theorem rank_ownerLeaf {R : Pat} {α : O} {a : ℕ} (ha : (base ++ R).length+1 = a)
    (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α) :
    HasRankRaw ((base ++ R) ++ ownerLeaf a) (α+ownerLimit) := by
  let P := base ++ R
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  have he : doubleBlock a = [nodeRow 0 a] ++ ownerBlock a (a+1) := by
    simp [doubleBlock,headBlock,startBlock,enc5,AstraA.markers,size5,ownerBlock,ownerHead,Outer.request]
  have child (m : ℕ) : E (P ++ ownerLeaf a) m = some (P ++ (owners (2^m)).atRow a) := by
    rw [ownerLeaf,he,owners_rows,← List.append_assoc,← List.append_assoc,← List.append_assoc P]
    exact (ownerLayout a).E_leaf (P := P ++ [nodeRow 0 a]) (a := a+1)
      (by simp; exact ha) (by change max 3 (a+1) ≤ a+1; omega) (by omega) _ _
  have sup : (⨆ m : ℕ, siblingOrdinal*((2^(m+1) : ℕ) : O)) = siblingOrdinal*ω := by
    simpa using Layout.dyadic_mul 0 siblingOrdinal
  rw [ownerLimit,← sup,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
    (isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
  apply HasRankRaw.lim _ _ _ (fun m => child (m+1)) (fun m => (owners_adds (2^(m+1)) ha hs hr).2)
  rw [ownerLeaf,← List.append_assoc,List.append_assoc base R,case_node,if_neg (by omega)]

theorem raw_ownerLeaf : HasRankRaw (base ++ ownerLeaf 3) ownerLimit := by
  simpa using rank_ownerLeaf (R := []) (α := 0) (a := 3) rfl (stable_of_local (by decide)) (.zero rfl)

def toOwnerLeaf (k : ℕ) : List Instruction :=
  [.move 1,.expand 0,.cut k,.move 1,.expand 0,.cut k,.move 1,.cut k]

theorem flat_three_lower {α : O} (h : HasRankRaw (CopyChild.flat 3) α) : ownerLimit ≤ α := by
  obtain ⟨β,hβ,hr⟩ := run_sound (ss := toOwnerLeaf 9) (q := base ++ ownerLeaf 3) (by decide) h
  rwa [hasRankRaw_unique hr raw_ownerLeaf] at hβ

theorem child_lower_power {α : O} (h : HasRankRaw copyWithChild α) : ownerLimit ≤ α := by
  have e : Below (CopyChild.flat 3) copyWithChild :=
    run_sound (ss := [.expand 1,.cut 9]) (by decide)
  obtain ⟨β,hβ,hr⟩ := e h
  exact (flat_three_lower hr).trans hβ

theorem bo_pair_lower_power {α : O} (h : HasRankRaw (Named.prefix4 ++ Named.pairs 5 1) α) :
    ownerLimit ≤ α := by
  obtain ⟨β,hβ,hr⟩ := run_sound (ss := [.move 7,.expand 1,.cut 11] ++ toOwnerLeaf 11)
    (q := Named.prefix4 ++ ownerLeaf 5) (by decide) h
  have H := rank_ownerLeaf (R := [nodeRow 0 3,Named.fourth]) (α := ω^ω) (a := 5)
    rfl (stable_of_local (by decide)) raw_fourth
  rw [hasRankRaw_unique hr H] at hβ
  exact (le_add_left le_rfl).trans hβ

theorem bo_lower_power {α : O} (h : HasRankRaw Named.bo α) : ownerLimit ≤ α := by
  obtain ⟨β,hβ,hr⟩ := below_prefix (p := Named.prefix4 ++ Named.pairs 5 1)
    (stable_of_local (by decide)) (by decide) (q := Named.bo) (by decide) h
  exact (bo_pair_lower_power hr).trans hβ

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.raw_ownerLeaf
#print axioms LogicUnity.Lanes.AstraA2.ownerLimit_eq
#print axioms LogicUnity.Lanes.AstraA2.flat_three_lower
#print axioms LogicUnity.Lanes.AstraA2.child_lower_power
#print axioms LogicUnity.Lanes.AstraA2.bo_lower_power
