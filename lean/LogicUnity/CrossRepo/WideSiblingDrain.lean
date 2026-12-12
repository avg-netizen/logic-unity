import LogicUnity.CrossRepo.WideCallerRank
import LogicUnity.Lanes.AstraA6.BlockGainSteps

/-! All positive choices in the ordinary-sibling phase consume
one remaining sibling, regardless of the number of copied blocks.
The retained caller is relocated without a change of width. -/

namespace LogicUnity.CrossRepo.WideSiblingDrain

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideLimitPair

private theorem children_shift (a j k d : ℕ) (a3 : 3≤a) (le : a≤j) :
    (children a j k).map (mapRow (sh a d))=children (a+d) (j+d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [children,children,List.map_append,ih,List.map_singleton,
      owner_child_shift _ _ _ a3 (by omega : a≤j+k)]
    rw [show j+k+d=j+d+k by omega]

structure Frame (k : ℕ) where
  older : Pat
  window : Pat
  owner : ℕ
  childAt : ℕ
  owner_at : older.length+1=owner
  window_at : owner+window.length=childAt
  window_nonempty : owner<childAt
  owner_large : 3≤owner
  bounded : ∀ r∈window,∀ x∈r.1,x≤childAt
  base_in_older : base<+:older

def Frame.pattern {k : ℕ} (F : Frame k) : Pat :=
  (F.older++F.window)++children F.owner F.childAt k

def Frame.layout {k : ℕ} (F : Frame (k+1)) : Layout :=
  suffixLayout F.owner (between F.window F.owner F.childAt k)
    (between_nonempty _ _ _ _ F.window_at F.window_nonempty)
    (between_bound _ _ _ _ F.window_at F.window_nonempty F.bounded)

def Frame.offset {k : ℕ} (F : Frame (k+1)) (m : ℕ) : ℕ :=
  (F.window.length+k)*(2^m-1)

theorem Frame.layout_width {k : ℕ} (F : Frame (k+1)) : F.layout.width=F.window.length+k := by
  simp [Frame.layout,suffixLayout,between,children_length]

def Frame.next {k : ℕ} (F : Frame (k+1)) (m : ℕ) : Frame k where
  older := F.older++F.layout.blocks F.owner (2^m-1)
  window := F.window.map (mapRow (sh F.owner (F.offset m)))
  owner := F.owner+F.offset m
  childAt := F.childAt+F.offset m
  owner_at := by
    have len := F.layout.blocks_len (a:=F.owner) (by rfl) (2^m-1)
    rw [F.layout_width] at len
    change (F.older++F.layout.blocks F.owner (2^m-1)).length+1=F.owner+F.offset m
    simp only [List.length_append,len,Frame.offset]
    have own := F.owner_at
    omega
  window_at := by simp [F.window_at,add_right_comm]
  window_nonempty := Nat.add_lt_add_right F.window_nonempty _
  owner_large := by have := F.owner_large; omega
  bounded := by
    intro r hr x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have H := F.bounded s hs y hy
    change sh F.owner (F.offset m) y≤F.childAt+F.offset m
    unfold sh
    split <;> omega
  base_in_older := F.base_in_older.trans (List.prefix_append ..)

theorem Frame.next_window {k : ℕ} (F : Frame (k+1)) (m : ℕ) :
    (F.next m).window.length=F.window.length := by simp [Frame.next]

theorem Frame.next_E {k : ℕ} (F : Frame (k+1)) (m : ℕ) :
    E F.pattern m=some (F.next m).pattern := by
  have eq := second_E F.older F.window F.owner F.childAt k m F.owner_at F.owner_large
    F.window_at F.window_nonempty F.bounded
  let t := 2^m-1
  have e : t+1=2^m := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  have last : F.layout.atRow (F.owner+F.layout.width*t) =
      (F.next m).window++children (F.next m).owner (F.next m).childAt k := by
    change (between F.window F.owner F.childAt k).map
      (mapRow (sh F.owner (F.owner+F.layout.width*t-F.owner)))=_
    rw [F.layout_width,show F.owner+(F.window.length+k)*t-F.owner=F.offset m by
      simp [Frame.offset,t]]
    simp [between,Frame.next,children_shift _ _ _ _ F.owner_large F.window_nonempty.le]
  change E F.pattern m=some (F.older++F.layout.blocks F.owner (2^m)) at eq
  rw [←e,Layout.blocks,last] at eq
  simpa only [Frame.pattern,Frame.next,List.append_assoc] using eq

theorem Frame.is_limit {k : ℕ} (F : Frame (k+1)) : case F.pattern=.limit := by
  obtain ⟨R,e⟩ := F.base_in_older
  have shape : F.pattern=base++(R++F.window++children F.owner F.childAt k)++
      [nodeRow F.owner (F.childAt+k)] := by
    simp [Frame.pattern,children,←e,List.append_assoc]
  rw [shape,case_node]
  exact if_neg (by have := F.owner_large; omega)

abbrev Choices : ℕ → Type
  | 0 => PUnit
  | k+1 => ℕ × Choices k

def drain : (k : ℕ) → Frame k → Choices k → Frame 0
  | 0,F,_ => F
  | k+1,F,x => drain k (F.next (x.1+1)) x.2

theorem drain_width : ∀ (k : ℕ) (F : Frame k) (x : Choices k),
    (drain k F x).window.length=F.window.length
  | 0,_,_ => rfl
  | k+1,F,x => (drain_width k (F.next (x.1+1)) x.2).trans (F.next_window (x.1+1))

private theorem rank_exists_kids {k : ℕ} (F : Frame (k+1)) :
    (∃ α, HasRankRaw F.pattern α) ↔
      ∀ m : ℕ, ∃ β, HasRankRaw (F.next (m+1)).pattern β := by
  constructor
  · rintro ⟨α,r⟩ m
    obtain ⟨b,_,hr⟩ := below_E m F.is_limit (F.next_E (m+1)) r
    exact ⟨b,hr⟩
  · intro h
    classical
    choose f hf using h
    exact ⟨⨆ m,f m,.lim f _ F.is_limit (fun m=>F.next_E (m+1)) hf⟩

/-- Only the zero-sibling endpoints remain as rank obligations.
The count cannot reset during this phase. -/
theorem drain_rank_iff : ∀ (k : ℕ) (F : Frame k),
    (∃ α, HasRankRaw F.pattern α) ↔
      ∀ x : Choices k, ∃ α, HasRankRaw (drain k F x).pattern α
  | 0,F => ⟨fun h _=>h,fun h=>h PUnit.unit⟩
  | k+1,F => by
    rw [rank_exists_kids F]
    constructor
    · intro h x
      exact (drain_rank_iff k (F.next (x.1+1))).mp (h x.1) x.2
    · intro h m
      exact (drain_rank_iff k (F.next (m+1))).mpr (fun x=>h (m,x))

private theorem sh_adjacent (a d e x : ℕ) :
    sh (a+d) e (sh a d x)=sh a (d+e) x := by
  by_cases lo : x<a
  · simp [sh,lo,show x<a+d by omega]
  · simp [sh,lo,show ¬x+d<a+d by omega,Nat.add_assoc]

theorem drain_owner_le : ∀ (k : ℕ) (F : Frame k) (x : Choices k),
    F.owner≤(drain k F x).owner
  | 0,_,_ => le_rfl
  | k+1,F,x => (Nat.le_add_right _ _).trans (drain_owner_le k (F.next (x.1+1)) x.2)

theorem drain_window : ∀ (k : ℕ) (F : Frame k) (x : Choices k),
    (drain k F x).window=
      F.window.map (mapRow (sh F.owner ((drain k F x).owner-F.owner)))
  | 0,F,_ => by
    simp only [drain,Nat.sub_self]
    have h : sh F.owner 0=id := by funext x; simp [sh]
    have h' : mapRow id=id := by funext r; simp [mapRow]
    rw [h,h',List.map_id]
  | k+1,F,x => by
    let G := F.next (x.1+1)
    let D := drain k G x.2
    change D.window=F.window.map (mapRow (sh F.owner (D.owner-F.owner)))
    have hG : G.owner=F.owner+F.offset (x.1+1) := rfl
    have ge : G.owner≤D.owner := drain_owner_le k G x.2
    have add : F.offset (x.1+1)+(D.owner-G.owner)=D.owner-F.owner := by omega
    rw [drain_window k G x.2]
    change (F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))).map _=_
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_apply]
    rw [hG,sh_adjacent]
    change sh F.owner (F.offset (x.1+1)+(D.owner-G.owner)) y=_
    rw [add]

def Frame.withCount {k : ℕ} (F : Frame k) (n : ℕ) : Frame n where
  older := F.older
  window := F.window
  owner := F.owner
  childAt := F.childAt
  owner_at := F.owner_at
  window_at := F.window_at
  window_nonempty := F.window_nonempty
  owner_large := F.owner_large
  bounded := F.bounded
  base_in_older := F.base_in_older

theorem paired_rank_iff_drained (F : Frame 0) :
    (∃ α, HasRankRaw (WideLimitPair.paired (F.older++F.window) F.owner F.childAt) α) ↔
      ∀ m : ℕ, ∀ opts : Choices (2^(m+1)),
        ∃ α, HasRankRaw (drain (2^(m+1)) (F.withCount (2^(m+1))) opts).pattern α := by
  let p := WideLimitPair.paired (F.older++F.window) F.owner F.childAt
  have pre : (F.older++F.window).length+1=F.childAt := by
    have := F.owner_at; have := F.window_at
    simp only [List.length_append]
    omega
  have lp : case p=.limit := by
    obtain ⟨R,e⟩ := F.base_in_older
    have shape : p=base++(R++F.window++[nodeRow F.owner F.childAt])++
        [nodeRow F.childAt (F.childAt+1)] := by simp [p,WideLimitPair.paired,←e,List.append_assoc]
    rw [shape,case_node]
    exact if_neg (by have := F.owner_large; have := F.window_nonempty; omega)
  have step (m : ℕ) : E p (m+1)=some (F.withCount (2^(m+1))).pattern :=
    first_E _ _ _ _ pre F.window_nonempty (by have := F.owner_large; have := F.window_nonempty; omega)
  constructor
  · rintro ⟨α,h⟩ m x
    obtain ⟨β,_,rank⟩ := below_E m lp (step m) h
    exact (drain_rank_iff _ _).mp ⟨β,rank⟩ x
  · intro h
    have ranks : ∀ m : ℕ, ∃ α, HasRankRaw (F.withCount (2^(m+1))).pattern α :=
      fun m=>(drain_rank_iff _ _).mpr (h m)
    classical
    choose f hf using ranks
    exact ⟨⨆ m,f m,.lim f _ lp step hf⟩

end LogicUnity.CrossRepo.WideSiblingDrain

#print axioms LogicUnity.CrossRepo.WideSiblingDrain.paired_rank_iff_drained

#print axioms LogicUnity.CrossRepo.WideSiblingDrain.Frame.next_E
#print axioms LogicUnity.CrossRepo.WideSiblingDrain.drain_rank_iff
