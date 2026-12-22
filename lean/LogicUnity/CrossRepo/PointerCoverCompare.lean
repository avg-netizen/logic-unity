import LogicUnity.CrossRepo.PointerCoverAll
import Mathlib.SetTheory.Ordinal.Notation

/-!
# Executable Cantor normal forms and exact comparison of arbitrary pure ranks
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

/-- Since the exponent may be zero, build ω^a directly. -/
def pow (a : NONote) : NONote := NONote.oadd a 1 0 ONote.NFBelow.zero

theorem repr_pow (a : NONote) : (pow a).repr = ω^a.repr := by
  change ONote.repr (.oadd a.val 1 0) = _
  simp [NONote.repr]

def cnf : Script → NONote
  | .nil => 0
  | .say _ => NONote.ofNat 1
  | .seq s t => cnf s + cnf t
  | .loop s a => cnf s * pow (cnf a)

theorem cnf_exact (s : Script) : (cnf s).repr = s.size := by
  induction s with
  | nil => rfl
  | say p =>
    change ONote.repr (ONote.ofNat 1) = 1
    simp
  | seq s t h k => rw [cnf,NONote.repr_add,h,k];rfl
  | loop s a h k => rw [cnf,NONote.repr_mul,repr_pow,h,k];rfl

def note (w : Word) : NONote := cnf (code w)
def score (P : Pat) : NONote := note (decode P)
def below (w z : Word) : Bool := decide (note w < note z)

theorem note_exact (v : Allowed w) : HasRankRaw (encode w) (note w).repr := by
  rw [note,cnf_exact]
  exact rank_code v

theorem note_eq (v : Allowed w) (h : HasRankRaw (encode w) α) : (note w).repr = α :=
  hasRankRaw_unique (note_exact v) h

theorem score_exact (v : Valid P) (p : Pure P) : HasRankRaw P (score P).repr := by
  have e := encode_decode v p
  have k := note_exact (encode_valid_iff.mp (e.symm ▸ v))
  rw [e] at k
  exact k

theorem below_iff (v : Allowed w) (u : Allowed z)
    (h : HasRankRaw (encode w) α) (k : HasRankRaw (encode z) β) :
    below w z = true ↔ α < β := by
  rw [below,decide_eq_true_eq]
  change (note w).repr < (note z).repr ↔ _
  rw [note_eq v h,note_eq u k]

theorem score_lt (v : Valid P) (u : Valid Q) (p : Pure P) (q : Pure Q)
    (h : HasRankRaw P α) (k : HasRankRaw Q β) :
    score P < score Q ↔ α < β := by
  change (score P).repr < (score Q).repr ↔ _
  rw [hasRankRaw_unique (score_exact v p) h,hasRankRaw_unique (score_exact u q) k]

#print axioms cnf_exact
#print axioms note_exact
#print axioms score_exact
#print axioms below_iff
#print axioms score_lt

end
end LogicUnity.CrossRepo.PointerCover.Stack
