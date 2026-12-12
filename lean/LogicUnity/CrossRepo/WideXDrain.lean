import LogicUnity.CrossRepo.WideWarmNormalize

/-! After the mixed exit the ordinary limit can copy the
whole older window. When that window ends in translated X
rows, each E/M uses up one of them on the active copy. -/
namespace LogicUnity.CrossRepo.WideXDrain

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideWarmRibbon WideWarmExit WideMixedLimit
open LogicUnity.CrossRepo.WideNormalizationTrace WideSiblingDrain
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem xRows_entries (u v a c n : ℕ) (uv : u<v) (va : v+1<a) (ac : a<c) :
    ∀ r∈xRows u v a c n,∀ x∈r.1,x≤c+n := by
  induction n with
  | zero => simp [xRows]
  | succ n ih =>
    intro r hr x hx
    rcases List.mem_append.mp hr with h|h
    · exact (ih _ h _ hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp h
      simp [firstRow,X_head] at hx
      omega

theorem xRows_shift (u v a c n d : ℕ) (uv : u<v) (va : v+1<a) (ac : a<c) :
    (xRows u v a c n).map (mapRow (sh a d))=xRows u v (a+d) (c+d) n := by
  let f := sh a d
  have fix (x : ℕ) (h : x<a) : f x=x := by simp [f,sh,h]
  have af (x : ℕ) (h : a≤x) : f x=x+d := by simp [f,sh,not_lt.mpr h]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xRows,xRows,List.map_append,ih,List.map_singleton]
    have ex : mapRow f (firstRow u v a (c+n))=firstRow u v (a+d) (c+d+n) := by
      simp [firstRow,X_head,mapRow,fix u (by omega),fix v (by omega),fix (v+1) va,
        af a le_rfl,af (c+n) (by omega),af (c+(n+1)) (by omega),Nat.add_assoc]
      omega
    rw [ex]

structure XFrame (u v n : ℕ) where
  older : Pat
  window : Pat
  owner : ℕ
  start : ℕ
  head_lo : 3<u
  head_order : u<v
  owner_lo : v+1<owner
  owner_at : older.length+1=owner
  start_at : owner+window.length=start
  nonempty : owner<start
  bounded : ∀ r∈window,∀ x∈r.1,x≤start
  stableOlder : Stable older
  localWindow : ∀ r∈window,suitable r.1=true → Local (older++window) r
  headDepth : ℕ
  history : WideHeadHistory.History older u v headDepth
  base_in_older : base<+:older

def XFrame.prefixRows {u v n : ℕ} (F : XFrame u v n) : Pat := F.older++F.window

theorem XFrame.stablePrefix {u v n : ℕ} (F : XFrame u v n) : Stable F.prefixRows :=
  stable_append_local F.stableOlder F.localWindow

def XFrame.pattern {u v n : ℕ} (F : XFrame u v n) : Pat :=
  F.prefixRows++xRows u v F.owner F.start n++[nodeRow F.owner (F.start+n)]

theorem XFrame.is_limit {u v n : ℕ} (F : XFrame u v n) : case F.pattern=.limit := by
  obtain ⟨D,h⟩ := F.base_in_older
  have eq : F.pattern=base++(D++F.window++xRows u v F.owner F.start n)++
      [nodeRow F.owner (F.start+n)] := by simp [XFrame.pattern,XFrame.prefixRows,←h,List.append_assoc]
  rw [eq,case_node]
  simp [show F.owner≠0 by have := F.owner_lo; omega]

def XFrame.band {u v n : ℕ} (F : XFrame u v n) : Pat :=
  F.window++xRows u v F.owner F.start n

theorem XFrame.bandLength {u v n : ℕ} (F : XFrame u v n) :
    F.band.length=F.window.length+n := by simp [XFrame.band,xRows_length]

theorem XFrame.bandPositive {u v n : ℕ} (F : XFrame u v n) : 0<F.band.length := by
  have := F.nonempty
  have := F.start_at
  rw [F.bandLength]
  omega

theorem XFrame.bandBound {u v n : ℕ} (F : XFrame u v n) :
    ∀ r∈F.band,∀ x∈r.1,x≤F.owner+F.band.length := by
  intro r hr x hx
  rw [F.bandLength,←Nat.add_assoc,F.start_at]
  rcases List.mem_append.mp hr with h|h
  · exact (F.bounded _ h _ hx).trans (by omega)
  · exact xRows_entries u v F.owner F.start n F.head_order F.owner_lo F.nonempty _ h _ hx

def XFrame.layout {u v n : ℕ} (F : XFrame u v n) : Layout :=
  suffixLayout F.owner F.band F.bandPositive F.bandBound

theorem XFrame.width {u v n : ℕ} (F : XFrame u v n) :
    F.layout.width=F.window.length+n := F.bandLength

theorem XFrame.bandLocal {u v n : ℕ} (F : XFrame u v n) :
    ∀ r∈F.band,suitable r.1=true → Local (F.older++F.band) r := by
  intro r hr hs
  rcases List.mem_append.mp hr with h|h
  · simpa only [XFrame.band,XFrame.layout,List.append_assoc] using
      local_append (F.localWindow _ h hs) (xRows u v F.owner F.start n)
  · rw [xRows_even _ _ _ _ _ _ h] at hs
    cases hs

theorem XFrame.stableBlocks {u v n : ℕ} (F : XFrame u v n) :
    ∀ j, Stable (F.older++F.layout.blocks F.owner j) := by
  intro j
  induction j with
  | zero => simpa only [Layout.blocks,List.append_nil] using F.stableOlder
  | succ j ih =>
    let D := F.layout.blocks F.owner j
    have len : D.length=F.layout.width*j := F.layout.blocks_len le_rfl j
    rw [Layout.blocks,←List.append_assoc]
    apply stable_append_local ih
    intro r hr hs
    change r∈F.band.map (mapRow (sh F.owner (F.owner+F.layout.width*j-F.owner))) at hr
    rw [show F.owner+F.layout.width*j-F.owner=D.length by rw [len,Nat.add_sub_cancel_left]] at hr
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr
    have hf := local_shift (D:=D) F.owner_at (F.bandLocal s mem (by simpa [mapRow,suitable] using hs))
    change Local ((F.older++D)++F.band.map (mapRow (sh F.owner
      (F.owner+F.layout.width*j-F.owner)))) _ 
    rwa [show F.owner+F.layout.width*j-F.owner=D.length by rw [len,Nat.add_sub_cancel_left]]

def XFrame.cutCount (m : ℕ) : ℕ := 2^(m+1)-1

def XFrame.shiftBy {u v n : ℕ} (F : XFrame u v n) (m : ℕ) : ℕ :=
  F.layout.width*XFrame.cutCount m

def XFrame.next {u v n : ℕ} (F : XFrame u v (n+1)) (m : ℕ) : XFrame u v n where
  older := F.older++F.layout.blocks F.owner (XFrame.cutCount m)
  window := F.window.map (mapRow (sh F.owner (F.shiftBy m)))
  owner := F.owner+F.shiftBy m
  start := F.start+F.shiftBy m
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo.trans_le (by omega)
  owner_at := by
    have ln := F.layout.blocks_len (a:=F.owner) (by rfl) (XFrame.cutCount m)
    simp only [List.length_append,ln,XFrame.shiftBy]
    have := F.owner_at
    omega
  start_at := by simp [F.start_at,add_right_comm]
  nonempty := Nat.add_lt_add_right F.nonempty _
  bounded := by
    intro r hr x hx
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h := F.bounded old ho z hz
    unfold sh
    split_ifs <;> omega
  stableOlder := F.stableBlocks _
  localWindow := by
    intro r hr hs
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hr
    have ln : (F.layout.blocks F.owner (XFrame.cutCount m)).length=F.shiftBy m :=
      F.layout.blocks_len le_rfl _
    have h := local_shift (D:=F.layout.blocks F.owner (XFrame.cutCount m))
      F.owner_at (F.localWindow old mem (by simpa [mapRow,suitable] using hs))
    rwa [ln] at h
  headDepth := F.headDepth
  history := F.history.extend (List.prefix_append ..)
  base_in_older := F.base_in_older.trans (List.prefix_append ..)

theorem XFrame.E_then_M {u v n : ℕ} (F : XFrame u v (n+1)) (m : ℕ) :
    ∃ Q, E F.pattern (m+1)=some Q ∧ Replay (F.headDepth+1) Q (F.next m).pattern := by
  let G := F.next m
  have he : E F.pattern (m+1)=some (F.older++F.layout.blocks F.owner (2^(m+1))) := by
    simpa only [XFrame.pattern,XFrame.prefixRows,XFrame.band,XFrame.layout,List.append_assoc] using
      E_suffix F.owner_at (by have := F.owner_lo; have := F.head_order; omega)
        F.bandPositive F.bandBound (F.start+(n+1)) (m+1)
  have counts : XFrame.cutCount m+1=2^(m+1) := by
    unfold XFrame.cutCount
    have := Nat.two_pow_pos (m+1)
    omega
  have last : F.layout.atRow (F.owner+F.shiftBy m)=G.window++xRows u v G.owner G.start (n+1) := by
    change (F.window++xRows u v F.owner F.start (n+1)).map
      (mapRow (sh F.owner (F.owner+F.shiftBy m-F.owner)))=_
    rw [Nat.add_sub_cancel_left,List.map_append,
      xRows_shift u v F.owner F.start (n+1) (F.shiftBy m) F.head_order F.owner_lo F.nonempty]
    rfl
  rw [←counts,Layout.blocks,←List.append_assoc] at he
  change E F.pattern (m+1)=some (G.older++F.layout.atRow (F.owner+F.shiftBy m)) at he
  rw [last,←List.append_assoc] at he
  refine ⟨G.prefixRows++xRows u v G.owner G.start (n+1),he,?_⟩
  have older : G.older<+:G.prefixRows := List.prefix_append ..
  have hist := G.history.extend older
  exact hist.mixed_child G.owner G.start n (by have := G.owner_lo; omega)
    (G.base_in_older.trans older) G.stablePrefix

def xDrain {u v : ℕ} : (n : ℕ) → XFrame u v n → Choices n → XFrame u v 0
  | 0,F,_ => F
  | n+1,F,x => xDrain n (F.next x.1) x.2

theorem xDrain_rank_iff {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n),
    (∃ α, HasRankRaw F.pattern α) ↔
      ∀ x : Choices n, ∃ α, HasRankRaw (xDrain n F x).pattern α
  | 0,_ => ⟨fun h _=>h,fun h=>h PUnit.unit⟩
  | n+1,F => by
    classical
    choose B hd hr using F.E_then_M
    have iffRanks {α : Ordinal.{0}} : HasRankRaw F.pattern α ↔
        ∃ f : ℕ → Ordinal.{0},(∀ m,HasRankRaw (F.next m).pattern (f m)) ∧ α=⨆ m,f m :=
      limit_rank_iff_replay F.is_limit hd hr
    constructor
    · rintro ⟨α,ha⟩ x
      obtain ⟨f,hf,_⟩ := iffRanks.mp ha
      exact (xDrain_rank_iff n (F.next x.1)).mp ⟨f x.1,hf x.1⟩ x.2
    · intro h
      have byChoice (m : ℕ) : ∃ α, HasRankRaw (F.next m).pattern α :=
        (xDrain_rank_iff n (F.next m)).mpr (fun x=>h (m,x))
      choose f hf using byChoice
      exact ⟨⨆ m,f m,iffRanks.mpr ⟨f,hf,rfl⟩⟩

end LogicUnity.CrossRepo.WideXDrain

#print axioms LogicUnity.CrossRepo.WideXDrain.XFrame.E_then_M
#print axioms LogicUnity.CrossRepo.WideXDrain.xDrain_rank_iff
