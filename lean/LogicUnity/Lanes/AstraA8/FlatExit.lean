import LogicUnity.Lanes.AstraA8.Flat

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
open RawPairWords (Word L names ren att blocks Clear)
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}

theorem localWord.sub (s : localWord h b w) (p : v⊆w) : localWord h b v :=
  fun _ m=>s _ (p m)

theorem localWord.join (s : localWord h b w) (t : localWord h b v) : localWord h b (w++v) :=
  fun _ m=>(List.mem_append.mp m).elim (s _) (t _)

theorem localWord.move (s : localWord h b w) {f : ℕ→ℕ}
    (u : ∀ x,x=h ∨ b≤x → f x=h ∨ b≤f x) : localWord h b (w.map (ren f)) := by
  intro y m
  obtain ⟨l,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨ne,e⟩ := s _ a
  have z : names (ren f l)=(names l).map f := by cases l <;> rfl
  refine ⟨by cases l <;> simp_all [ren],?_⟩
  rw [z]
  intro x mx
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mx
  exact u _ (e t mt)

theorem localWord.turn (s : localWord h b w) (bp : b≤p) (m) :
    localWord h b (Flat.turn b p w m) := by
  apply (s.sub (List.take_subset ..)).join
  generalize 2^(m+1)=n
  induction n with
  | zero => simp [localWord,blocks]
  | succ n ih =>
    apply ih.join
    apply (s.sub (List.drop_subset ..)).move
    intro x l
    unfold sh;split <;> omega

theorem localWord.pair (s : localWord h b w) (bp : b≤p) (q) :
    localWord h b (faceTurn b q p w) := by
  unfold faceTurn
  dsimp only
  split
  · apply s.join
    apply (s.sub (List.drop_subset ..)).move
    intro x l
    unfold att;split_ifs <;> omega
  exact s

theorem Stage.more (f : Stage U h b (w++[l])) (ne : l≠.ptr h)
    (pre : w<+:v) (loc : localWord h b v)
    (a : Valid (showWord U b v) ∧ Stable (showWord U b v)) : Stage U h b v := by
  refine ⟨f.lo,f.lt,f.addr,loc,?_,a.1,a.2⟩
  have first := f.first
  have nw : w≠[] := by
    rintro rfl
    simp at first
    exact ne first.symm
  exact (List.prefix_of_prefix_length_le first (List.prefix_append ..)
    (List.length_pos_of_ne_nil nw)).trans pre

theorem Stage.advance (f : Stage U h b (w++[l])) (ne : l≠.ptr h) :
    ∃ next : ℕ→Word, Branch (showWord U b (w++[l])) (fun m=>showWord U b (next m)) ∧
      ∀ m, Stage U h b (next m) ∧ RawPairWords.StepR (padded b (next m)) (padded b (w++[l])) := by
  have ht := f.lt
  have lo := f.lo
  have a := f.localRows l (List.mem_append_right _ (List.mem_singleton_self _))
  have s := f.localRows.sub (List.subset_append_left ..)
  have d (p : ℕ) (bp : b≤p) : p-3-(List.replicate (b-3) L.root).length=p-b := by simp;omega
  cases l with
  | root => exact (a.1 rfl).elim
  | ptr p =>
    have bp := (a.2 p (by simp [names])).resolve_left (fun e=>ne (by rw [e]))
    have br := Flat.limit f bp
    refine ⟨_,br,fun m=>⟨f.more ne ?_ (s.turn bp m) (br.post f.valid f.stable m),⟨m,?_⟩⟩⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+1)≠0 by positivity)
      obtain ⟨T,e⟩ := RawPairWords.blocks_head p (w.drop (p-b)) k
      rw [Flat.turn,hk,e,←List.append_assoc,List.take_append_drop]
      exact List.prefix_append ..
    rw [padded,←List.append_assoc,RawPairWords.step_ptr,List.take_append,
      List.take_of_length_le (by simp;omega),List.drop_append,List.drop_of_length_le (by simp;omega),
      List.nil_append,d p bp,List.append_assoc]
    rfl
  | pair q p =>
    have bp : b≤p := by
      have v := f.valid
      rw [Flat.snoc] at v
      have inc := (rowAt_last v).increasing
      simp [emit,face,Increasing,List.pairwise_cons] at inc
      have := a.2 q (by simp [names])
      have := a.2 p (by simp [names])
      omega
    have br := Flat.pair f bp
    refine ⟨_,br,fun m=>⟨f.more ne ?_ (s.pair bp q) (br.post f.valid f.stable m),⟨0,?_⟩⟩⟩
    · unfold faceTurn;dsimp only;split <;> simp
    rw [padded,←List.append_assoc,RawPairWords.step_pair,if_pos rfl,List.drop_append,
      List.drop_of_length_le (by simp;omega),List.nil_append,d p bp]
    simp only [padded,faceTurn]
    split <;> simp [List.append_assoc]

def ExitAt (U : Pat) (h b : ℕ) (P : Pat) (v : Word) :=
  Stage U h b (v++[.ptr h]) ∧ Calls (showWord U b (v++[.ptr h])) P

/-- At the first read across the saved history the limit must name h. -/
theorem exit (f : Stage U h b w) (a : Acc RawPairWords.StepR (padded b w))
    (n : ¬Ranked (showWord U b w)) :
    ∃ v, ExitAt U h b (showWord U b w) v ∧ ¬Ranked (showWord U b (v++[.ptr h])) := by
  generalize e : padded b w=X at a
  induction a generalizing w with
  | intro X _ ih =>
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · have := f.first;simp at this
    by_cases eq : l=.ptr h
    · subst l;exact ⟨w,⟨f,.refl⟩,n⟩
    obtain ⟨next,br,g⟩ := f.advance eq
    have bad := mt br.iff_rank.mpr n
    push Not at bad
    obtain ⟨m,no⟩ := bad
    obtain ⟨v,⟨s,r⟩,fail⟩ := ih _ (e ▸ (g m).2) (g m).1 no rfl
    exact ⟨v,⟨s,r.trans (br.call m).to_reflTransGen⟩,fail⟩

#print axioms Stage.advance
#print axioms exit
end Flat
end LogicUnity.Lanes.AstraA8.Joint
