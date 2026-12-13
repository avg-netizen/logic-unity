import LogicUnity.Lanes.AstraA8.HistoryRewindPlanner

/-! A previously paid future cut can be used as a splice point in a
new rank test. The one exact compatibility test is whether the newly
saved name fences an older, still-unsaved name on the reused tail. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Accept : Pat→Prop} {Γ : List ℕ} {W D : Pat} {a i p x : ℕ}

theorem Real.open_source_does_not_cross_save (real : Real Γ W)
    {r : R} (mr : r∈W.drop (p-1)) (lo : 3≤x) (mem : x∈r.1) (no : x∉Γ)
    (ma : a∈Γ) (xa : x<a) (ap : a≤p) : x≠src r := by
  intro eq
  have prior : r∈W.drop (a-1) := List.drop_subset_drop_left W (by omega) mr
  have dep : x∈deps W [] a := dep_mem.mpr ⟨⟨r,prior,mem⟩,lo,xa,by simp⟩
  exact no (List.mem_toFinset.mp (real.clearClosed a (List.mem_toFinset.mpr ma)
    (forcedAt_iff.mpr ⟨dep,.inl ⟨r,prior,mem,eq.symm⟩⟩)))

/-- A single queried missing name can cross at most one original save.
This holds at any width: two cuts would already fence it in the
certificate of the upper one. -/
theorem Real.open_name_crosses_at_most_one (real : Real Γ W)
    {r : R} (mr : r∈W.drop (p-1)) (lo : 3≤x) (mem : x∈r.1) (no : x∉Γ) :
    (Γ.toFinset.filter (fun k=>x<k ∧ k≤p)).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ma,xa,ap⟩ := Finset.mem_filter.mp ha
  obtain ⟨mb,xb,bp⟩ := Finset.mem_filter.mp hb
  have block (u v : ℕ) (m : u∈Γ.toFinset) (below : x<u)
      (m' : v∈Γ.toFinset) (up : u<v) (vp : v≤p) : False := by
    have r' : r∈W.drop (v-1) := List.drop_subset_drop_left W (by omega) mr
    have dep : x∈deps W [] v := dep_mem.mpr ⟨⟨r,r',mem⟩,lo,below.trans up,by simp⟩
    exact no (List.mem_toFinset.mp (real.clearClosed v m'
      (forcedAt_iff.mpr ⟨dep,.inr (.inr ⟨u,m,below.le,up⟩)⟩)))
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (block a b ma xa mb ab bp).elim
  · exact ab
  exact (block b a mb xb ma ab ap).elim

theorem forced_new_crosses_at_most_one {F : Finset ℕ} (old : Real Γ W)
    (forced : x∈forcedAt W [] F p) (new : x∉Γ) :
    (Γ.toFinset.filter (fun k=>x<k ∧ k≤p)).card≤1 := by
  obtain ⟨⟨r,mr,mem⟩,lo,_,_⟩ := dep_mem.mp (forcedAt_iff.mp forced).1
  exact old.open_name_crosses_at_most_one mr lo mem new

/-- Extra newest saves restrict the receiver worlds, so the old rank
test remains valid when its Clear assertion is re-established. -/
theorem block_add_newest {E : List ℕ} (b : Worlds.Block Accept Γ i D)
    (c : Clear (E++Γ) i D) : Worlds.Block Accept (E++Γ) i D := by
  refine ⟨c,?_⟩
  intro V pre f move K cut world syn
  rw [List.map_append] at world
  have drop {E' : List ℕ} (u : Worlds.Real Accept (E'++Γ.map f) K) :
      Worlds.Real Accept (Γ.map f) K := by
    induction E' with
    | nil => exact u
    | cons k E' ih => exact ih u.tail
  refine b.2 V pre f ?_ K cut (drop world) syn
  refine ⟨move.positive,move.nonshrinking,move.fix,move.tail,?_⟩
  have incl {y : ℕ} (n : Names Γ i V y) : Names (E++Γ) i V y := by
    rcases n with low|s|high|m
    · exact .inl low
    · exact .inr (.inl (List.mem_append_right _ s))
    · exact .inr (.inr (.inl high))
    exact .inr (.inr (.inr m))
  exact fun {_ _} ma mb l=>move.lt (incl ma) (incl mb) l

def NewlyFenced (Γ : List ℕ) (i a : ℕ) (D : Pat) : Prop :=
  ∃ r∈D,∃ x∈r.1,3≤x ∧ Nat.lt x i ∧ Nat.lt x a ∧ x∉Γ

/-- Old Clear has already excluded external source defects. Adding an
older save can fail exactly on a previously free nonsource below it. -/
theorem clear_expanded_tail_iff (before : i<a) (old : Clear Γ a D) :
    Clear (i::Γ) a D ↔ ¬NewlyFenced Γ i a D := by
  constructor
  · rintro paid ⟨r,mr,x,mx,lo,xi,xa,no⟩
    change x < i at xi
    change x < a at xa
    rcases paid r mr x mx with h|h|h|h
    · omega
    · exact no ((List.mem_cons.mp h).resolve_left (by omega))
    · omega
    exact (h.1 i (List.mem_cons_self ..)).not_ge xi.le
  intro no r mr x mx
  rcases old r mr x mx with small|saved|inside|free
  · exact .inl small
  · exact .inr (.inl (List.mem_cons_of_mem _ saved))
  · exact .inr (.inr (.inl inside))
  rcases lt_trichotomy x i with lo|rfl|hi
  · by_cases sm : x≤2
    · exact .inl sm
    have notOld : x∉Γ := fun h=>Nat.lt_irrefl x (free.1 _ h)
    by_cases inside : a≤x
    · exact .inr (.inr (.inl inside))
    exact (no ⟨r,mr,x,mx,by omega,lo,lo.trans before,notOld⟩).elim
  · exact .inr (.inl (List.mem_cons_self ..))
  refine .inr (.inr (.inr ⟨?_,free.2⟩))
  intro y my
  exact (List.mem_cons.mp my).elim (fun e=>e.symm ▸ hi) (free.1 y)

/-- Cut a new suffix at a later paid address. When no newly fenced
name occurs after that address, all unrestricted receiving-world
rank tests reduce exactly to the slice before the paid cut. -/
theorem block_splice_at_saved (policy : Worlds.PrefixClass Accept)
    (positive : 0 < i) (lt : i<a) (old : Worlds.Block Accept Γ a (W.drop (a-1)))
    (ok : ¬NewlyFenced Γ i a (W.drop (a-1))) :
    Worlds.Block Accept Γ i (W.drop (i-1)) ↔
      Worlds.Block Accept Γ i ((W.drop (i-1)).take (a-i)) := by
  have later : Worlds.Block Accept (i::Γ) a (W.drop (a-1)) := by
    exact block_add_newest (E:=[i]) old ((clear_expanded_tail_iff lt old.1).mpr ok)
  constructor
  · exact fun b=>b.pre (List.take_prefix ..)
  intro b
  by_cases fits : a≤W.length+1
  · have dlen : ((W.drop (i-1)).take (a-i)).length=a-i := by
      rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
    have split : (W.drop (i-1)).take (a-i)++W.drop (a-1)=W.drop (i-1) := by
      conv_rhs => rw [←List.take_append_drop (a-i) (W.drop (i-1))]
      rw [List.drop_drop,show i-1+(a-i)=a-1 by omega]
    have bnd : i+((W.drop (i-1)).take (a-i)).length=a := by omega
    rw [←split]
    exact Worlds.Block.join policy (Worlds.persistent policy _) b (by omega) later bnd
  have e : (W.drop (i-1)).take (a-i)=W.drop (i-1) := by
    apply List.take_of_length_le
    rw [List.length_drop]
    omega
  exact e ▸ b

#print axioms Real.open_name_crosses_at_most_one
#print axioms clear_expanded_tail_iff
#print axioms block_splice_at_saved
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
