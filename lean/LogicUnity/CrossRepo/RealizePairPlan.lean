import LogicUnity.CrossRepo.AlgebraGappedShift

/-!
# The slot data for the first two application squares

The comparison follows the orbit of J. The equations force the
critical point of R and a lower bound on all subsequent spacings.
-/

namespace LogicUnity.CrossRepo.RealizePair

variable {p j k r : ℕ → ℕ}

structure Plan (p j k r : ℕ → ℕ) : Prop where
  mono : StrictMono p
  strictJ : StrictMono j
  strictK : StrictMono k
  strictR : StrictMono r
  next : ∀ n, j (p n) = p (n+1)
  fixJ : ∀ i < p 0, j i = i
  fixK : ∀ i < p 1, k i = i
  kj : ∀ i, k (j i) = j (j i)
  rk : ∀ i, r (k i) = k (j i)

open AlgebraBetweenSeedObstruction

/-- The two conditions on the consecutive spacings. -/
def delta (p : ℕ → ℕ) (n : ℕ) := p (n+1) - p n

structure Spacing (p : ℕ → ℕ) : Prop where
  mono : StrictMono p
  growth : Monotone (delta p)
  room : p 2 - p 0 ≤ delta p 2

theorem stretch {f : ℕ → ℕ} (a : StrictMono f) {x y : ℕ} (e : x ≤ y) :
    y - x ≤ f y - f x := by
  induction y, e using Nat.le_induction with
  | base => simp
  | succ y l ih =>
    have e : f y < f (y+1) := a (Nat.lt_succ_self y)
    have d := a.monotone l
    omega

namespace Plan
variable (h : Plan p j k r)
include h

theorem highJ : p 0 < j (p 0) := (h.mono (show 0 < 1 by decide)).trans_eq (h.next 0).symm

theorem k_zero : k (p 0) = p 0 := h.fixK _ (h.mono (show 0 < 1 by decide))

theorem k_succ (n : ℕ) : k (p (n+1)) = p (n+2) := by
  rw [←h.next n,h.kj,h.next,h.next]

theorem highK : p 1 < k (p 1) := (h.mono (show 1 < 2 by decide)).trans_eq (h.k_succ 0).symm

theorem k_old (n : ℕ) : k (p n) = p (kShift n) := by
  cases n with
  | zero => exact h.k_zero
  | succ n => exact h.k_succ n

theorem r_zero : r (p 0) = p 2 := by
  have b := h.rk (p 0)
  rw [h.k_zero,h.next,h.k_succ] at b
  exact b

theorem r_succ (n : ℕ) : r (p (n+2)) = p (n+3) := by
  rw [←h.k_succ n,h.rk,h.next,h.k_succ]

theorem highR : p 0 < r (p 0) := (h.mono (show 0 < 2 by decide)).trans_eq h.r_zero.symm

theorem fixR (i) (l : i < p 0) : r i = i := by
  have e := h.rk i
  rw [h.fixJ _ l,h.fixK _ (l.trans (h.mono (show 0 < 1 by decide)))] at e
  exact e

theorem gap : p 2 < r (p 1) ∧ r (p 1) < p 3 :=
  ⟨h.r_zero.symm.trans_lt (h.strictR (h.mono (show 0 < 1 by decide))),
    (h.strictR (h.mono (show 1 < 2 by decide))).trans_eq (h.r_succ 0)⟩

theorem outside : r (p 1) ∉ Set.range p := by
  rintro ⟨i,e⟩
  have a := h.mono.lt_iff_lt.mp (h.gap.1.trans_eq e.symm)
  have b := h.mono.lt_iff_lt.mp (e.trans_lt h.gap.2)
  omega

theorem spacing : Spacing p := by
  refine ⟨h.mono,monotone_nat_of_le_succ fun n => ?_,?_⟩
  · have a := stretch h.strictJ (h.mono (Nat.lt_succ_self n)).le
    rw [h.next,h.next] at a
    exact a
  · have a := stretch h.strictR (h.mono (show 0 < 2 by decide)).le
    rw [h.r_zero,h.r_succ 0] at a
    exact a

end Plan

open AlgebraGappedShift

def pGap (i : ℕ) := phiJ^[i] 0

theorem gapped : Plan pGap phiJ phiK phiR where
  mono := strictMono_nat_of_lt_succ fun n => phiJ_strictMono.iterate n (by decide : 0 < phiJ 0)
  strictJ := phiJ_strictMono
  strictK := phiK_strictMono
  strictR := phiR_strictMono
  next n := (Function.iterate_succ_apply' phiJ n 0).symm
  fixJ i h := (Nat.not_lt_zero _ h).elim
  fixK i h := by
    have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [e]; rfl
  kj := congrFun phi_k_j
  rk := congrFun phi_r_k

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Plan.gap
#print axioms LogicUnity.CrossRepo.RealizePair.Plan.outside
#print axioms LogicUnity.CrossRepo.RealizePair.Plan.spacing
#print axioms LogicUnity.CrossRepo.RealizePair.gapped
