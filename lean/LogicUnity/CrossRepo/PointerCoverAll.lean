import LogicUnity.CrossRepo.PointerCoverTerms
import LogicUnity.CrossRepo.PointerCoverEvaluate

/-!
# A rank-monotone decidable well-quasi-order on all pure Qi patterns
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script

def weight (b : Bool) : K := if b then 1 else 0

def tree : Script → Term Bool
  | .nil => .atom false
  | .say _ => .atom true
  | .seq s t => .pair 0 (tree s) (tree t)
  | .loop s a => if s.live then .pair 1 (tree s) (tree a) else .atom false

theorem tree_val (t : Script) : (tree t).value weight = t.size := by
  induction t with
  | nil | say => rfl
  | seq s t h k =>
    rw [tree,Term.value,h,k];rfl
  | loop s a h k =>
    rw [tree]
    cases p : live s with
    | false => rw [Script.size,(dead _).mp p,zero_mul];rfl
    | true =>
      simp only [if_true,Term.value,h,k,Term.op,one_ne_zero,if_false,Script.size]
      rw [max_eq_right (by simpa using Order.succ_le_iff.mpr (pos p))]

def form (w : Word) := tree (code w)
def Cover (w z : Word) := Term.Emb Eq (form w) (form z)
def test (w z : Word) := Term.test (· == ·) (form w) (form z)

theorem test_iff : test w z = true ↔ Cover w z :=
  Term.test_iff (fun _ _ => beq_iff_eq)

theorem Cover.refl (w : Word) : Cover w w := Term.Emb.refl (fun _ => rfl) _
theorem Cover.trans (h : Cover w z) (k : Cover z s) : Cover w s :=
  Term.Emb.trans (fun _ _ _ => Eq.trans) h k

theorem cover_wqo : WellQuasiOrdered Cover := by
  have w : WellQuasiOrdered (@Eq Bool) := by
    intro f
    exact Set.finite_univ.partiallyWellOrderedOn.exists_lt (f:=f) (fun _ => Set.mem_univ _)
  exact fun x => Term.emb_wqo w (fun _ => rfl) (fun _ _ _ => Eq.trans) (fun i => form (x i))

theorem value (v : Allowed w) (h : HasRankRaw (encode w) α) : (form w).value weight = α :=
  (tree_val _).trans (exact_size v h)

theorem Cover.mono (c : Cover w z) (v : Allowed w) (u : Allowed z)
    (h : HasRankRaw (encode w) α) (k : HasRankRaw (encode z) β) : α ≤ β := by
  rw [←value v h,←value u k]
  exact Term.Emb.value_le (fun _ _ e => (congrArg weight e).le) c

def Rows (P Q : Pat) := Cover (decode P) (decode Q)
theorem rows_wqo : WellQuasiOrdered Rows := fun f => cover_wqo (fun i => decode (f i))
theorem Rows.mono (c : Rows P Q) (v : Valid P) (u : Valid Q) (p : Pure P) (q : Pure Q)
    (h : HasRankRaw P α) (k : HasRankRaw Q β) : α ≤ β := by
  have e := encode_decode v p
  have d := encode_decode u q
  exact Cover.mono c (encode_valid_iff.mp (e.symm ▸ v)) (encode_valid_iff.mp (d.symm ▸ u))
    (e.symm ▸ h) (d.symm ▸ k)

#print axioms tree_val
#print axioms test_iff
#print axioms cover_wqo
#print axioms Cover.mono
#print axioms rows_wqo
#print axioms Rows.mono

end
end LogicUnity.CrossRepo.PointerCover.Stack
