import LogicUnity.CrossRepo.CodexForwardCell
import LogicUnity.CrossRepo.DotWitnessForkRecordResidual

/-!
# The relative-record alternative collapses on dyadic intervals

At an aligned dyadic square, any relative live word reaching the
middle from below gives a second positive source. For a raised frame
Dot's earlier-live predicate is thus exactly a single midpoint cell.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Returns Scale pow_le pow_lt Triple triple_iff returns_tower returns_pow)
open DotWitnessForkRecord (EarlierLive AlternativeSource RelativeLive earlier_iff_alt_or_relative)

variable {p k J : ℕ}

theorem relative_to_alt (dv : 2^k ∣ p) (jb : J < 2^(p+2^k))
    (rel : RelativeLive p (2^k) J) : AlternativeSource p (2^k) := by
  obtain ⟨h,fix,e,t⟩ := rel
  let N := 2^(p+2^k+2^k)+1
  have br := pow_lt (Nat.lt_add_of_pos_right (n:=p+2^k) (Nat.two_pow_pos k))
  have low : 2^p < sigN N h := by
    by_contra! l
    have an := (pow_lt (Nat.lt_add_of_pos_right (n:=p) (Nat.two_pow_pos k))).trans
      (br.trans (Nat.lt_succ_self _))
    exact (AppFiniteSourceSupply.moves_active l an).ne' fix
  have hi : sigN N h < 2^(p+2^k) := by
    by_contra! gt
    exact jb.ne ((actN_fix (jb.trans_le gt)).symm.trans e)
  have ex : ExactCut (2^(p+2^k)) (2^(p+2^k+2^k)) :=
    exact_square (Scale.divides dv).returns
  exact ex.inner (Nat.two_pow_pos _) dv br (Nat.lt_succ_self _) low hi t

theorem alt_iff_mid (dv : 2^(k+1) ∣ p) :
    AlternativeSource p (2^(k+1)) ↔
      Triple (2^(p+2^k)) (2^(p+2^(k+1))) (2^(p+2^(k+1)+2^(k+1))) := by
  have ex : ExactCut (2^(p+2^(k+1))) (2^(p+2^(k+1)+2^(k+1))) :=
    exact_square (Scale.divides dv).returns
  constructor
  · rintro ⟨c,bc,cr,t⟩
    exact ex.mid (Nat.two_pow_pos _) dv
      (pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))) bc cr t
  exact fun t => ⟨_,pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)),
    pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self _)) _),t⟩

theorem earlier_iff_alt (r : Frame p (2^(k+1))) :
    EarlierLive (2^(p+2^(k+1))) (2^(p+2^(k+1)+2^(k+1))) (2^p) ↔
      AlternativeSource p (2^(k+1)) := by
  have dv := r.divides
  have a : Returns (2^p) 1 := by
    obtain ⟨m,e⟩ := r.base
    rw [e]
    exact returns_tower m
  have aj : 2^p < 2^(p+2^k) := pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  have jb : 2^(p+2^k) < 2^(p+2^(k+1)) := pow_lt (Nat.add_lt_add_left
    (pow_lt (Nat.lt_succ_self _)) _)
  have tail : Returns (2^(p+2^(k+1))) (2^(p+2^k)) := by
    have half : 2^k ∣ p := (pow_dvd_pow 2 (Nat.le_succ k)).trans dv
    rw [show p+2^(k+1)=p+2^k+2^k by rw [pow_succ];omega]
    exact (Scale.divides (dvd_add half (dvd_refl _))).returns
  have room := r.wide
  have b := r.room
  rw [earlier_iff_alt_or_relative (by omega) b (by omega)
    a (returns_pow p) r.source aj jb (Scale.divides dv).jump tail]
  exact ⟨fun h => h.elim id (relative_to_alt dv jb), Or.inl⟩

theorem earlier_iff_cell (r : Frame p (2^(k+1))) :
    EarlierLive (2^(p+2^(k+1))) (2^(p+2^(k+1)+2^(k+1))) (2^p) ↔
      JumpCell (2^(p+2^k)) (2^(p+2^(k+1))) (2^(p+2^(k+1)+2^(k+1))) := by
  rw [earlier_iff_alt r,alt_iff_mid r.divides]
  exact triple_iff_jump_cell r.source (Nat.two_pow_pos _)
    (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self _)) _))

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.relative_to_alt
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.earlier_iff_cell
