import LogicUnity.CrossRepo.DotRankTransientMoveCopy
import LogicUnity.CrossRepo.DotRankTransientMoveRows
import LogicUnity.CrossRepo.BOPathProductRows

namespace LogicUnity.CrossRepo.DotRankTransientMoveBlock

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawCallOrder
open LogicUnity.CrossRepo.BOPath BOPath.Above.Product
open LogicUnity.CrossRepo.DotRankTransientMoveCopy DotRankTransientMoveRows
open U3

/-- Appending a legal relocated term cannot create a completion request,
not even after a further suffix is appended. -/
theorem moved_stable {x : U3} (H : Top x) (R : Pat) (q : ℕ)
    (Q : q < (base++R).length+1) (S : Stable (base++R)) :
    Stable (moved (base++R) q x) := by
  intro D r hit suit
  rw [moved,List.mem_append] at hit
  rcases hit with hit | hit
  · simpa only [moved,List.append_assoc] using
      S (enc3 x q 0 0 ((base++R).length+1)++D) r hit suit
  simpa only [moved,List.append_assoc] using
    (triv_enc3 x).1 H.ok R D q 0 ((base++R).length+1) rfl Q r hit suit

def suffix (V : Pat) (q : ℕ) (x : U3) : Pat :=
  enc3 x q 0 0 ((stem++V).length+1)

theorem moved_shape {V : Pat} {q : ℕ} {x : U3} (H : Top x) (Q : 3 ≤ q)
    (I : q < (stem++V).length+1) :
    Linked (suffix V q x) :=
  (laid_top H Q I).linked

/-- The actual transient step preserves Block in both directions and at
the identical rank. This is over an arbitrary old block, not just the
epsilon seed. There is no one-step loss of the deletion-free property. -/
theorem block_moved_iff {x : U3} (H : Top x) (Hs : steps3 x ≠ 0)
    {V : Pat} {b α : Ordinal.{0}} (B : Block V b)
    {q : ℕ} (Q : 3 ≤ q) (I : q < (stem++V).length+1) :
    Block (V++suffix V q x) α ↔ Block (V++suffix V q (M3 x)) α := by
  let P := stem++V
  obtain ⟨R,Pbase₀⟩ := B.root.valid.starts
  have Pbase : P = base++R := by first | exact Pbase₀ | exact Pbase₀.symm
  have Ip : q < P.length+1 := I
  have Len : 2 ≤ P.length := by rw [Pbase]; simp [base]
  have Case := case_moved H Hs P q Len
  have M : M (moved P q x) = some (moved P q (M3 x)) := by
    have S : Stable P := B.root.stable
    rw [Pbase] at Ip S ⊢
    exact M_moved H Hs _ q Ip S
  have Eq (y : U3) : stem++(V++suffix V q y) = moved P q y := by
    simp [P,moved,suffix,List.append_assoc]
  constructor
  · intro X
    have R : Root (moved P q x) := Eq x ▸ X.root
    have Step : rawStep (moved P q x) 0 = some (moved P q (M3 x)) := by
      simp [rawStep,Case,M]
    have R' := R.child Step
    obtain ⟨β,J⟩ := R'.ranked
    have K : HasRankRaw (moved P q x) α := Eq x ▸ X.rank
    have V : α = β := hasRankRaw_unique K (.trans Case M J)
    exact ⟨Linked.cat.mpr ⟨B.linked,moved_shape (top_M3 H) Q I⟩,
      (Eq (M3 x)).symm ▸ R',(Eq (M3 x)).symm ▸ (V.symm ▸ J)⟩
  · intro X
    have R : Root (moved P q (M3 x)) := Eq (M3 x) ▸ X.root
    have C : HasRankRaw (moved P q x) α := .trans Case M (Eq (M3 x) ▸ X.rank)
    have V : Valid (moved P q x) :=
      Laid.valid_append B.root.valid (laid_top H Q I)
    have S : Stable (moved P q x) := by
      have U : Stable P := B.root.stable
      rw [Pbase] at Ip U ⊢
      exact moved_stable H _ q Ip U
    have Y : Root (moved P q x) := ⟨V,S,noDel_move Case M R.free,α,C⟩
    exact ⟨Linked.cat.mpr ⟨B.linked,moved_shape H Q I⟩,(Eq x).symm ▸ Y,(Eq x).symm ▸ C⟩

#print axioms moved_stable
#print axioms block_moved_iff
end LogicUnity.CrossRepo.DotRankTransientMoveBlock
