import LogicUnity.CrossRepo.RealizeElementaryBack
import LogicUnity.CrossRepo.AlgebraGappedShift

/-!
# The old iterate inside an extension admitting application

The comparison preserves the original up and k maps on every old
point. Elementarity refers to order and image facts. We show exactly
why one cannot add both maps to that language.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {P : IterUlt U → Y} {J K R : Y → Y}

local notation "s" => seed (M:=U)
def atSeed (p : IterUlt U → Y) (i : ℕ) := p (s i)
local notation "t" => atSeed P

structure Extension (P : IterUlt U → Y) (J K R : Y → Y) : Prop where
  incl : Elementary P
  cofinal : ∀ y, ∃ x, y < P x
  jEl : Elementary J
  kEl : Elementary K
  rEl : Elementary R
  jMove : MoverI J (P (s 0))
  kMove : MoverI K (P (s 1))
  rMove : MoverI R (P (s 0))
  oldJ : ∀ x, J (P x) = P (up U x)
  oldK : ∀ x, K (P x) = P (kMap U x)
  kj : ∀ x, K (J x) = J (J x)
  rk : ∀ x, R (K x) = K (J x)

def Bounds (j k : Y → Y) (a b : Y) := ∀ y < b, ∃ x < a, y < k (j x)
omit [WellFoundedLT Ω] in
theorem old_bounds (U : NormalMeasure Ω) :
    Bounds (up U) (kMap U) (seed (M:=U) 1) (seed (M:=U) 3) := by
  intro y hy
  obtain ⟨x,hx,_,l,_⟩ := finite_obstruction_between_seeds U hy
  exact ⟨x,hx,l⟩

namespace Extension
variable (h : Extension P J K R)
include h

theorem axis : StrictMono (atSeed P) := h.incl.mono.comp (seed_strictMono U)

theorem j_seed (n : ℕ) : J (t n) = t (n+1) := by
  rw [atSeed,h.oldJ,up,shift_seed]
  rfl

theorem k_zero : K (t 0) = t 0 := by rw [atSeed,h.oldK,kMap_seed_zero]

theorem k_seed (n : ℕ) : K (t (n+1)) = t (n+2) := by
  rw [atSeed,h.oldK,kMap_seed_succ]
  rfl

theorem r_zero : R (t 0) = t 2 := by
  exact (congrArg R h.k_zero.symm).trans
    ((h.rk _).trans ((congrArg K (h.j_seed 0)).trans (h.k_seed 0)))

theorem r_seed (n : ℕ) : R (t (n+2)) = t (n+3) := by
  exact (congrArg R (h.k_seed n).symm).trans
    ((h.rk _).trans ((congrArg K (h.j_seed (n+1))).trans (h.k_seed (n+1))))

theorem gap : t 2 < R (t 1) ∧ R (t 1) < t 3 := by
  have a := h.rEl.mono (h.axis (show 0 < 1 by decide))
  have b := h.rEl.mono (h.axis (show 1 < 2 by decide))
  rw [h.r_zero] at a
  rw [h.r_seed 0] at b
  exact ⟨a,b⟩

theorem no_bounds : ¬Bounds J K (t 1) (t 3) := by
  intro w
  obtain ⟨x,hx,d⟩ := w _ h.gap.2
  rw [←h.rk,h.kMove.fix x hx] at d
  exact (h.rEl.mono hx).not_gt d

/-- The image of every old point below seed 3 lies below the new gap. -/
theorem cut {x : IterUlt U} (hx : x < s 3) : P x < R (t 1) := by
  obtain ⟨b,hb,fix,l,_⟩ := finite_obstruction_between_seeds U hx
  have a := h.incl.mono l
  rw [←h.oldK,←h.oldJ,←h.rk,h.oldK,fix] at a
  exact a.trans (h.rEl.mono (h.incl.mono hb))

theorem same_cut {y : Y} (a : R (t 1) ≤ y) (b : y < t 3) (x : IterUlt U) :
    P x < y ↔ x < s 3 :=
  ⟨fun p => h.incl.mono.lt_iff_lt.mp (p.trans b), fun e => (h.cut e).trans_le a⟩

theorem fresh {y : Y} (a : R (t 1) ≤ y) (b : y < t 3) : y ∉ Set.range P := by
  rintro ⟨x,rfl⟩
  exact lt_irrefl _ ((h.same_cut a b x).mpr (h.incl.mono.lt_iff_lt.mp b))

theorem disjoint {x : Y} (a : t 1 ≤ x) (b : x < t 2) : R x ∉ Set.range P := by
  apply h.fresh (h.rEl.mono.monotone a)
  exact (h.rEl.mono b).trans_eq (h.r_seed 0)

theorem proper : ¬Function.Surjective P :=
  fun v => h.fresh le_rfl h.gap.2 (v _)

theorem old_square (x : IterUlt U) : R (P (kMap U x)) = P (kMap U (up U x)) := by
  rw [←h.oldK,h.rk,h.oldJ,h.oldK]

theorem triple : Fact [t 2,R (t 1),t 3] 1 := by
  have a : Fact [s 0,s 1,s 2] 1 :=
    seed_fact (M:=U) (L:=[0,1,2]) (by decide) (by decide) (by decide)
  have b : Fact [t 0,t 1,t 2] 1 := (h.incl.facts _ _).mpr a
  have c := (h.rEl.facts _ _).mpr b
  simp only [List.map_cons,List.map_nil,h.r_zero,h.r_seed 0] at c
  exact c

end Extension

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.old_bounds
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.r_seed
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.gap
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.no_bounds
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.cut
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.same_cut
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.fresh
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.disjoint
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.proper
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.old_square
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.triple
