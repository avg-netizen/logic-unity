import LogicUnity.CrossRepo.RealizeCompletionTowerTest
import LogicUnity.CrossRepo.RealizeCompletionConverse

/-!
# A reply can force a nonminimal prefix to survive on the new front

The suffix already forces the old roof and all later entries in
a comparison from below. Fix the earlier entries only under the
additional hypothesis of a reply no larger than the given one.
This suffices to put the original chart on the projected front.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise
open AppDyadicCritical (Leveled)
open RoadmapFront (MinimalChart front exact_front)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {xs ys zs us vs : List ℕ} {p k n : ℕ} {H : Leveled}

namespace Force

theorem powers_fixed (a : Admitted P xs) (z : read xs 0 = 0) (e : last xs = 2^p)
    (b : Admitted (doubled P n) ys) (l : ys ⊑ powers xs p n)
    (g : read ys (P.length+1) = last xs)
    (u : ∀ i ≤ P.length, read ys i = read xs i) : ys = powers xs p n := by
  induction n generalizing ys with
  | zero =>
    change Admitted P ys at b
    apply ext_read l.length_eq
    intro i v
    rw [b.length] at v
    rcases (show i ≤ P.length+1 by omega).eq_or_lt with rfl|t
    · exact g.trans (read_last a).symm
    exact u _ (by omega)
  | succ n ih =>
    obtain ⟨zs,y,rfl,c,t,j⟩ := attach_cases (doubled_valid a.valid n) (Nat.zero_le _) b
    rw [powers] at l ⊢
    obtain ⟨d,v⟩ := snoc_down l
    rw [read_attach (by rw [c.length,doubled_length];omega : P.length+1 < zs.length)] at g
    have r (i) (h : i ≤ P.length) : read zs i = read xs i := by
      have m := u i h
      rwa [read_attach (by rw [c.length,doubled_length];omega : i < zs.length)] at m
    obtain rfl := ih c d g r
    have m := first_multiplier _ _ _ c t j
    have i := read_prefix (powers_prefix xs p n) (by rw [a.length];omega : 0 < xs.length)
    rw [←i,z,powers_last e,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm,←pow_succ] at m
    rw [le_antisymm v m]

theorem chart_fixed (a : Admitted P xs) (z : read xs 0 = 0)
    (e : last xs = start n) (l : 0 < n) (b : Admitted (suffix P n) ys)
    (w : ys ⊑ chart xs n) (u : ∀ i ≤ P.length, read ys i = read xs i) :
    ys = chart xs n := by
  obtain ⟨vs,y,rfl,g,t,h⟩ := attach_cases (doubled_valid a.valid _) (fits P n) b
  obtain ⟨r,d⟩ := snoc_down (xs:=powers xs (exponent n) (2^n)) w
  have size := Nat.two_pow_pos n
  have j (i) (l : i ≤ P.length) : read vs i = read xs i := by
    have m := u i l
    rwa [read_attach (by rw [g.length,doubled_length];omega : i < vs.length)] at m
  have v := (pointwise_iff r.length_eq).mp r (P.length+1)
    (by rw [g.length,doubled_length];omega)
  rw [←read_prefix (powers_prefix xs _ _) (by rw [a.length];omega :
    P.length+1 < xs.length),read_last a,e] at v
  obtain ⟨c,rfl⟩ := exact_entry g a.valid ((j 0 (Nat.zero_le _)).trans z) v t h d l
  rw [powers_fixed a z (e.trans (start_eq n)) g r (c.trans e.symm) j]
  rfl

end Force

variable {s : Step P k}

def Step.Locks (s : Step P k) (H : Leveled) (xs us : List ℕ) : Prop :=
  s.Feasible H xs us ∧ ∀ ys, Admitted P ys → ys ⊑ xs →
    ∀ vs, s.Feasible H ys vs → vs ⊑ us → ∀ i ≤ P.length, read ys i = read xs i

theorem Step.Locks.seen (d : s.Locks H xs us) (a : Admitted P xs)
    (z : read xs 0 = 0) (e : last xs = Force.start n) (l : 0 < n) :
    Seen H (Force.suffix P n) k (Force.chart xs n) := by
  have v := Force.original P n
  have w := s.on_extension v (Force.valid a.valid n)
  have t := Force.chart_prefix xs n
  have r := (s.prefix_tests (H:=H) a v t w).2.2
  refine (w.seen_iff H).mpr ⟨Force.chart_ok a z e,us,(r us).mpr d.1,?_⟩
  intro ys b m ne vs f g
  have c := take_admitted b a.valid v
  have j := List.take_prefix (P.length+2) ys
  have x := ((s.prefix_tests (H:=H) c v j w).2.2 vs).mp f
  have p : ys.take (P.length+2) ⊑ xs := by
    apply (pointwise_iff (c.length.trans a.length.symm)).mpr
    intro i h
    have i' : i < xs.length := h.trans_eq (c.length.trans a.length.symm)
    rw [read_prefix j h,read_prefix t i']
    exact (pointwise_iff m.length_eq).mp m _ (h.trans_le j.length_le)
  apply ne
  apply Force.chart_fixed a z e l b m
  intro i u
  exact (read_prefix j (by rw [c.length];omega : i < (ys.take (P.length+2)).length)).symm.trans
    (d.2 _ c p _ x g i u)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.chart_fixed
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Locks.seen
