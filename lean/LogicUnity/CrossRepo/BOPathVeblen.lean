import LogicUnity.CrossRepo.BOPathBounds

/-!
# The full relative Wilken bound is closed under binary Veblen

Earlier rows of the collapse lie below each admissible target on a later
row for every argument smaller than that target. Hence that target is
a common fixed point. Row by row this gives the binary Veblen bound.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open Wilken2021 HeightThetaGammaZero
namespace Bounds

variable {τ : O}

theorem bound (t : IsE1 τ) (p : 0 < x) (h : x < infOp τ) (l : y < infOp τ) :
    veblen x y ≤ B τ x y := by
  induction x using Ordinal.lt_wf.induction generalizing y with
  | h x ih =>
    induction y using Ordinal.lt_wf.induction with
    | h y jh =>
      have ep := eps t p h l
      have lim := isSuccLimit_of_eps ep
      have c : ∀ a < x, ∀ b < B τ x y, veblen a b < B τ x y := by
        intro a r b u
        rcases eq_or_lt_of_le (zero_le : (0:O) ≤ a) with e|ap
        · subst a
          rw [veblen_zero_apply]
          exact ((isNormal_opow one_lt_omega0).strictMono u).trans_eq ep
        exact (ih a r ap (r.trans h) (u.trans (small t h l))).trans_lt (next t h l r u)
      rcases Ordinal.zero_or_succ_or_isSuccLimit y with rfl | ⟨z,rfl⟩ | yl
      · exact veblen_zero_le_of_closed p lim.bot_lt c
      · have q := Order.lt_succ z
        rw [Order.succ_eq_add_one] at *
        exact veblen_add_one_le_of_closed p lim
          ((jh z q (q.trans l)).trans_lt (right t h l q)) c
      · exact (Order.isNormal_iff.mp (isNormal_veblen x)).2 y yl _ fun z q =>
          (jh z q (q.trans l)).trans ((right t h l q).le)

theorem closed (t : IsE1 τ) (h : x < infOp τ) (l : y < infOp τ) :
    veblen x y < infOp τ := by
  rcases eq_or_lt_of_le (zero_le : (0:O) ≤ x) with e|p
  · subst x
    rw [veblen_zero_apply]
    exact opow_lt_oneInf (baseLadder t) l
  exact (bound t p h l).trans_lt (small t h l)

end Bounds

theorem veblen_lt (h : x < coreBound) (l : y < coreBound) :
    veblen x y < coreBound := by
  have eq := HeightWilkenTrace.C_eq_W.trans infOp_one.symm
  rw [eq] at h l ⊢
  exact Bounds.closed (.inl rfl) h l


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.bound
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.closed
#print axioms LogicUnity.CrossRepo.BOPath.Notation.veblen_lt
