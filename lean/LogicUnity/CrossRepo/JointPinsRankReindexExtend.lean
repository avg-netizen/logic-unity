import LogicUnity.CrossRepo.JointPinsRankReindexLocal

/-!
# Elementary maps for arbitrary infinite reindexings

Choose any finite word long enough on the source. The preceding
local theorem ensures that this works on every bounded rank, so
the resulting map preserves every finite test.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

theorem cover (x : Space o) : ∃ n, objMem x (V (κ n)) := by
  obtain ⟨n,h⟩ := orbit_cofinal z ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩
  exact ⟨n,rank_lt.mpr h⟩

noncomputable def word (h : StrictMono f) (n : ℕ) := (approximate h n).choose
theorem match_word (h : StrictMono f) (q : i ≤ n) : route (word h n) i = f i :=
  (approximate h n).choose_spec i q

noncomputable def extend (h : StrictMono f) (x : Space o) :=
  onRank z (word h (cover z x).choose) x

theorem extend_at (h : StrictMono f) (t : ∀ i < n, route l i = f i)
    {x : Space o} (m : objMem x (V (κ n))) : extend z h x = onRank z l x := by
  let k := (cover z x).choose
  have p : objMem x (V (κ (min k n))) := by
    rcases min_choice k n with e|e
    · rw [e]; exact (cover z x).choose_spec
    rw [e]
    exact m
  apply local_word z _ p
  intro j w
  exact (match_word h (lt_min_iff.mp w).1.le).trans (t _ (lt_min_iff.mp w).2).symm

theorem extend_point (h : StrictMono f) (i : ℕ) :
    extend z h (V (κ i)) = V (κ (f i)) := by
  have w := level_lt.mpr (kappa_lt_succ A z i)
  rw [extend_at z h (l:=word h (i+1)) (fun j p => match_word h p.le) w,
    onRank_point,match_word h (Nat.le_succ i)]

theorem extend_strong (h : StrictMono f) : Strong (extend z h) := by
  intro I _ R t v
  choose m w using fun i => cover z (v i)
  obtain ⟨n,p⟩ := (Set.finite_range m).bddAbove
  have e : extend z h ∘ v = onRank z (word h n) ∘ v := by
    funext i
    exact extend_at z h (n:=n) (fun _ k => match_word h k.le)
      ((horizon ho).increasing ((kappa_strictMono A z).monotone (p ⟨i,rfl⟩)) (w i))
  rw [e]
  exact strong z _ t v

noncomputable def elementary (h : StrictMono f) : RankEmbedding o :=
  Strong.embedding (extend_strong z h)

theorem on_levels (h : StrictMono f) (i : ℕ) :
    elementary z h (V (κ i)) = V (κ (f i)) := extend_point z h i

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.match_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.extend_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.extend_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.extend_strong
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.on_levels
