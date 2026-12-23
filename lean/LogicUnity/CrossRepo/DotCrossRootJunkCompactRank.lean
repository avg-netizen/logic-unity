import LogicUnity.CrossRepo.DotCrossRootJunkRank
import LogicUnity.CrossRepo.DotCrossRootJunkCompactBlocks
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawNodeProjection RawCallOrder RawMacroLeaves
open _root_.LogicUnity.CrossRepo.DotCrossRootJunkCompactCore hiding blocks
open scoped Ordinal

local notation "CB" => DotCrossRootJunkCompactCore.blocks

theorem blocks_same (a : ℕ) (B : Word) (k : ℕ) : CB a B k=blocks a B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DotCrossRootJunkCompactCore.blocks,ih]
    rfl

theorem allowed_bound {w : Word} (A : Allowed w) : Bound w := by
  intro p M P
  obtain ⟨j,H,rfl⟩:=List.getElem_of_mem M
  rcases A j H with Z|J|L <;> omega

theorem allowed_take {w : Word} (A : Allowed w) (n : ℕ) : Allowed (w.take n) := by
  intro j h
  have H : j<w.length := by rw [List.length_take] at h;omega
  simpa only [List.getElem_take] using A j H

theorem safe_open {w : Word} (A : Allowed w) (S : Safe w) {p : ℕ} (P : 3≤p) (Q : p<w.length+3) (m : ℕ) :
    Safe (openAt w p m) := by
  let H := w.take (p-3)
  let B := w.drop (p-3)
  have E : H++B=w := List.take_append_drop ..
  have L : H.length+3=p := by simp [H,List.length_take,Nat.min_eq_left (by omega : p-3≤w.length)];omega
  have h:=safe_blocks H B (E ▸ S) (allowed_bound (allowed_take A _)) (2^(m+1))
  rw [blocks_same,L] at h
  exact h

theorem compact_open {w : Word} (A : Allowed w) (S : Safe w) {p : ℕ} (P : 3≤p) (Q : p<w.length+3) (m : ℕ) :
    compact (openAt w p m)=openAt (compact w) (ren w p) m := by
  let H := w.take (p-3)
  let B := w.drop (p-3)
  have E : H++B=w := List.take_append_drop ..
  have L : H.length+3=p := by simp [H,List.length_take,Nat.min_eq_left (by omega : p-3≤w.length)];omega
  have D := allowed_bound (allowed_take A (p-3))
  have C := compact_blocks H B (E ▸ S) D (2^(m+1))
  rw [blocks_same,blocks_same,L,E] at C
  have B0 : compact w=compact H++(clean B).map (ren w) := by
    rw [←E,compact_append H B D]
  have R : ren w p=lc H+3 := by rw [ren,if_neg (by omega)];symm;exact Nat.add_comm _ _
  have r : ren w p-3=(compact H).length := by rw [R,compact_length];omega
  have t : (compact w).take (ren w p-3)=compact H := by rw [r,B0,List.take_left]
  have d : (compact w).drop (ren w p-3)=(clean B).map (ren w) := by rw [r,B0,List.drop_left]
  simp only [openAt]
  rw [t,d,R]
  exact C

theorem compact_no_junk (w : Word) : ∀ p∈compact w,p≠1 := by
  intro p hp
  obtain ⟨q,M,rfl⟩:=List.mem_map.mp hp
  have Q : q≠1 := by simpa [clean] using (List.mem_filter.mp M).2
  unfold ren
  split <;> omega

theorem rank_compact {w : Word} {a : O} (R : RankW w a) : Allowed w → Safe w → RankW (compact w) a := by
  induction R with
  | empty => exact fun _ _=>.empty
  | @junk w a r IH =>
    intro A S
    have Aw := allowed_prefix A
    rw [compact_snoc w 1 (allowed_bound Aw) (by omega),if_pos rfl,List.append_nil]
    exact IH Aw (safe_snoc_prefix w 1 S (allowed_bound Aw))
  | @root w a r IH =>
    intro A S
    have Aw := allowed_prefix A
    rw [compact_snoc w 0 (allowed_bound Aw) (by omega),if_neg (by decide),ren,if_pos (by decide)]
    exact .root (IH Aw (safe_snoc_prefix w 0 S (allowed_bound Aw)))
  | @lim w p P Q f r IH =>
    intro A S
    have Aw := allowed_prefix A
    have Sw := safe_snoc_prefix w p S (allowed_bound Aw)
    have lo : 3≤ren w p := by rw [ren,if_neg (by omega)];omega
    have hi : ren w p<(compact w).length+3 := by rw [compact_length];exact safe_last_lt w p P Q S
    rw [compact_snoc w p (allowed_bound Aw) (by omega),if_neg (by omega)]
    refine .lim lo hi f fun m=>?_
    rw [←compact_open Aw Sw P Q m]
    have E : step (w++[p]) m=some (openAt w p m) := by rw [step_snoc,if_neg (by omega)]
    exact IH m (move_valid A E) (safe_open Aw Sw P Q m)

/-- The compacted word is still legal, regardless of the number
of erased rows. Each surviving pointer has a strictly earlier live target. -/
theorem compact_allowed {w : Word} (A : Allowed w) (S : Safe w) : Allowed (compact w) := by
  induction w using List.reverseRecOn with
  | nil => intro j h;cases h
  | append_singleton w p IH =>
    have Aw := allowed_prefix A
    have Sw := safe_snoc_prefix w p S (allowed_bound Aw)
    have H := IH Aw Sw
    have R := A w.length (by simp)
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at R
    have P : p≤w.length+3 := by rcases R with Z|J|Q <;> omega
    rw [compact_snoc w p (allowed_bound Aw) P]
    by_cases J : p=1
    · simpa [J] using H
    rw [if_neg J]
    intro j h
    by_cases L : j<(compact w).length
    · rw [List.getElem_append_left L]
      exact H j L
    · have E : j=(compact w).length := by simp at h;omega
      subst j
      simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      rcases R with rfl|rfl|⟨P,Q⟩
      · exact .inl rfl
      · contradiction
      · right;right
        exact ⟨by rw [ren,if_neg (by omega)];omega,by rw [compact_length];exact safe_last_lt w p P Q S⟩

theorem rows_pure (w : Word) (n : ℕ) (N : ∀ p∈w,p≠1) : rows n w=RawPointerWords.nodes n w := by
  induction w generalizing n with
  | nil => rfl
  | cons p w IH =>
    simp only [rows,RawPointerWords.nodes,tag,if_neg (N p (by simp)),IH _ (fun q M=>N q (by simp [M]))]

theorem compact_pure {w : Word} (A : Allowed w) (S : Safe w) : Pure (tape (compact w)) := by
  have C := compact_allowed A S
  have D : RawPointerWords.Allowed (compact w) := by
    intro j h
    rcases C j h with Z|J|L
    · exact .inl Z
    · exact (compact_no_junk w _ (List.getElem_mem h) J).elim
    · exact .inr L
  rw [tape,rows_pure (compact w) 3 (compact_no_junk w)]
  exact RawPointerWords.encode_pure D

/-- Exact rank-preserving, computable normalization on the entire
live-target colored pointer class. No forest nesting condition. -/
theorem normalize_iff {w : Word} (A : Allowed w) (S : Safe w) (a : O) :
    HasRankRaw (tape w) a↔HasRankRaw (tape (compact w)) a := by
  constructor
  · intro R
    exact rank_sound (rank_compact ((rank_iff A).mp R) A S) (compact_allowed A S)
  · intro R
    obtain ⟨b,h⟩:=rank_exists w A
    have H := rank_sound (rank_compact h A S) (compact_allowed A S)
    exact (hasRankRaw_unique H R) ▸ rank_sound h A

#print axioms rank_compact
#print axioms compact_pure
#print axioms normalize_iff
end LogicUnity.CrossRepo.DotCrossRootJunkWord
