import LogicUnity.CrossRepo.JointPinsRankProfilesCuts

/-!
# Gluing compatible bounded maps

Only preservation on the bounded source tuples is used. The assembled
map preserves all finite tests, since a tuple fits in a single cut.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Profiles
open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
variable {u v : Self ho} {n m : ℕ}

def Good (z : (universeAlgebra ho).A) (n : ℕ) (f : Space o → Space o) :=
  ∀ {I : Type} [Finite I] {t : (I → Space o) → Prop}, Visible t →
    ∀ x, (∀ i, (x i).val.rank ≤ (kappa A z n).val) → (t x ↔ t (f ∘ x))

def Coherent (z : (universeAlgebra ho).A) (r : ℕ → Space o → Space o) :=
  ∀ n m, n ≤ m → ∀ x : Space o, x.val.rank ≤ (kappa A z n).val → r n x = r m x

theorem glue (r : ℕ → Space o → Space o) (c : Coherent z r) (t : ∀ n, Good z n (r n)) :
    ∃ f : Space o → Space o, Strong f ∧
      ∀ n (x : Space o), x.val.rank ≤ (κ n).val → f x = r n x := by
  choose k h using Reindex.cover z
  let f := fun x => r (k x) x
  have a (n) (x : Space o) (p : x.val.rank ≤ (κ n).val) : f x = r n x := by
    rcases le_total (k x) n with l|l
    · exact c _ _ l x (rank_lt.mp (h x)).le
    exact (c _ _ l x p).symm
  refine ⟨f,?_,a⟩
  intro I _ R u v
  obtain ⟨j,b⟩ := (Set.finite_range (k ∘ v)).bddAbove
  have y (i) : (v i).val.rank ≤ (κ j).val :=
    (rank_lt.mp (h (v i))).le.trans ((kappa_strictMono A z).monotone (b ⟨i,rfl⟩))
  rw [show f ∘ v = r j ∘ v from funext (fun i => a j (v i) (y i))]
  exact t j u v y

theorem glue_actual (r : ℕ → Self ho) (l : ∀ n m, n ≤ m → trace z (r n) n = trace z (r m) n)
    (p : ∃ n, trace z (r n) n Set.univ (κ n)) :
    ∃ u : Self ho, ∀ n, trace z u n = trace z (r n) n := by
  have a : Coherent z (fun n => (r n).val.val) :=
    fun n m t => (exact_row z _ _ n).mp (l n m t)
  have b (n) : Good z n (r n).val.val := fun t x _ => (r n).prop t x
  obtain ⟨f,g,e⟩ := glue z _ a b
  obtain ⟨n,w⟩ := p
  have t : κ n < (A).act (r n) (κ n) := (single_univ _ _ _).mp w
  have y : f (levels o (κ n)) ≠ levels o (κ n) := by
    rw [e n _ (subset_vonNeumann.mp (show (levels o (κ n)).val ⊆ V_ (κ n).val from
      (fun _ v => v))),←show levels o ((A).act (r n) (κ n)) =
        (r n).val.val (levels o (κ n)) from point_index (r n).val (κ n)]
    exact (levels o).injective.ne t.ne'
  let u : Ar := ⟨⟨f,Strong.logical ho g,⟨κ n,y⟩⟩,g⟩
  exact ⟨u,fun m => (exact_row z _ _ m).mpr (e m)⟩

end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.glue
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.glue_actual
