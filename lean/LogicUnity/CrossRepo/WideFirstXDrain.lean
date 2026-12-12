import LogicUnity.CrossRepo.WideXDrain
import LogicUnity.CrossRepo.WideFirstHistory

/-! Finite X drain needs only first-row history. It works
after a wide port recall even when no ordinary adjacent
second companion row is promised. -/
namespace LogicUnity.CrossRepo.WideFirstXDrain

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideWarmRibbon WideWarmExit WideMixedLimit
open LogicUnity.CrossRepo.WideNormalizationTrace WideFirstHistory
open LogicUnity.CrossRepo.WideXDrain (xRows_entries xRows_shift)
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem first_mixed_child {P : Pat} {u v d : ℕ} (h : FirstHistory P u v d)
    (a c n : ℕ) (ap : 0<a) (basePre : base<+:P) (st : Stable P) :
    Replay (d+1) (P++xRows u v a c (n+1))
      (P++xRows u v a c n++[nodeRow a (c+n)]) := by
  let Q := P++xRows u v a c n
  have incl : P<+:Q := List.prefix_append ..
  have sz : Q.length≠1 := by
    have : 2≤Q.length := (basePre.trans incl).length_le
    omega
  have stQ := stable_even_suffix st (xRows_even u v a c n)
  simpa only [xRows,List.append_assoc,Q] using
    (h.extend incl).first_return a (c+n) ap sz stQ

structure FirstXFrame (u v n : ℕ) where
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
  history : FirstHistory older u v headDepth
  base_in_older : base<+:older

def FirstXFrame.prefixRows {u v n : ℕ} (F : FirstXFrame u v n) : Pat := F.older++F.window

theorem FirstXFrame.stablePrefix {u v n : ℕ} (F : FirstXFrame u v n) : Stable F.prefixRows :=
  stable_append_local F.stableOlder F.localWindow

def FirstXFrame.pattern {u v n : ℕ} (F : FirstXFrame u v n) : Pat :=
  F.prefixRows++xRows u v F.owner F.start n++[nodeRow F.owner (F.start+n)]

theorem FirstXFrame.is_limit {u v n : ℕ} (F : FirstXFrame u v n) : case F.pattern=.limit := by
  obtain ⟨D,h⟩ := F.base_in_older
  have eq : F.pattern=base++(D++F.window++xRows u v F.owner F.start n)++
      [nodeRow F.owner (F.start+n)] := by simp [FirstXFrame.pattern,FirstXFrame.prefixRows,←h,List.append_assoc]
  rw [eq,case_node]
  simp [show F.owner≠0 by have := F.owner_lo; omega]

def FirstXFrame.band {u v n : ℕ} (F : FirstXFrame u v n) : Pat :=
  F.window++xRows u v F.owner F.start n

theorem FirstXFrame.bandLength {u v n : ℕ} (F : FirstXFrame u v n) :
    F.band.length=F.window.length+n := by simp [FirstXFrame.band,xRows_length]

theorem FirstXFrame.bandPositive {u v n : ℕ} (F : FirstXFrame u v n) : 0<F.band.length := by
  have := F.nonempty
  have := F.start_at
  rw [F.bandLength]
  omega

theorem FirstXFrame.bandBound {u v n : ℕ} (F : FirstXFrame u v n) :
    ∀ r∈F.band,∀ x∈r.1,x≤F.owner+F.band.length := by
  intro r hr x hx
  rw [F.bandLength,←Nat.add_assoc,F.start_at]
  rcases List.mem_append.mp hr with h|h
  · exact (F.bounded _ h _ hx).trans (by omega)
  · exact xRows_entries u v F.owner F.start n F.head_order F.owner_lo F.nonempty _ h _ hx

def FirstXFrame.layout {u v n : ℕ} (F : FirstXFrame u v n) : Layout :=
  suffixLayout F.owner F.band F.bandPositive F.bandBound

theorem FirstXFrame.width {u v n : ℕ} (F : FirstXFrame u v n) :
    F.layout.width=F.window.length+n := F.bandLength

theorem FirstXFrame.bandLocal {u v n : ℕ} (F : FirstXFrame u v n) :
    ∀ r∈F.band,suitable r.1=true → Local (F.older++F.band) r := by
  intro r hr hs
  rcases List.mem_append.mp hr with h|h
  · simpa only [FirstXFrame.band,FirstXFrame.layout,List.append_assoc] using
      local_append (F.localWindow _ h hs) (xRows u v F.owner F.start n)
  · rw [xRows_even _ _ _ _ _ _ h] at hs
    cases hs

theorem FirstXFrame.stableBlocks {u v n : ℕ} (F : FirstXFrame u v n) :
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

def FirstXFrame.cutCount (m : ℕ) : ℕ := 2^(m+1)-1

def FirstXFrame.shiftBy {u v n : ℕ} (F : FirstXFrame u v n) (m : ℕ) : ℕ :=
  F.layout.width*FirstXFrame.cutCount m

def FirstXFrame.next {u v n : ℕ} (F : FirstXFrame u v (n+1)) (m : ℕ) : FirstXFrame u v n where
  older := F.older++F.layout.blocks F.owner (FirstXFrame.cutCount m)
  window := F.window.map (mapRow (sh F.owner (F.shiftBy m)))
  owner := F.owner+F.shiftBy m
  start := F.start+F.shiftBy m
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo.trans_le (by omega)
  owner_at := by
    have ln := F.layout.blocks_len (a:=F.owner) (by rfl) (FirstXFrame.cutCount m)
    simp only [List.length_append,ln,FirstXFrame.shiftBy]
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
    have ln : (F.layout.blocks F.owner (FirstXFrame.cutCount m)).length=F.shiftBy m :=
      F.layout.blocks_len le_rfl _
    have h := local_shift (D:=F.layout.blocks F.owner (FirstXFrame.cutCount m))
      F.owner_at (F.localWindow old mem (by simpa [mapRow,suitable] using hs))
    rwa [ln] at h
  headDepth := F.headDepth
  history := F.history.extend (List.prefix_append ..)
  base_in_older := F.base_in_older.trans (List.prefix_append ..)

theorem FirstXFrame.E_then_M {u v n : ℕ} (F : FirstXFrame u v (n+1)) (m : ℕ) :
    ∃ Q, E F.pattern (m+1)=some Q ∧ Replay (F.headDepth+1) Q (F.next m).pattern := by
  let G := F.next m
  have he : E F.pattern (m+1)=some (F.older++F.layout.blocks F.owner (2^(m+1))) := by
    simpa only [FirstXFrame.pattern,FirstXFrame.prefixRows,FirstXFrame.band,FirstXFrame.layout,List.append_assoc] using
      E_suffix F.owner_at (by have := F.owner_lo; have := F.head_order; omega)
        F.bandPositive F.bandBound (F.start+(n+1)) (m+1)
  have counts : FirstXFrame.cutCount m+1=2^(m+1) := by
    unfold FirstXFrame.cutCount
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
  exact first_mixed_child hist G.owner G.start n (by have := G.owner_lo; omega)
    (G.base_in_older.trans older) G.stablePrefix

def xDrain {u v : ℕ} : (n : ℕ) → FirstXFrame u v n → Choices n → FirstXFrame u v 0
  | 0,F,_ => F
  | n+1,F,x => xDrain n (F.next x.1) x.2

theorem xDrain_rank_iff {u v : ℕ} :
    ∀ (n : ℕ) (F : FirstXFrame u v n),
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

end LogicUnity.CrossRepo.WideFirstXDrain

#print axioms LogicUnity.CrossRepo.WideFirstXDrain.FirstXFrame.E_then_M
#print axioms LogicUnity.CrossRepo.WideFirstXDrain.xDrain_rank_iff
