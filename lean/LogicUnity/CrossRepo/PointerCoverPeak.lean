import LogicUnity.CrossRepo.PointerCoverRooted

/-!
# Exact separation of the effective levels of mixed tapes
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
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)
variable {S : ℕ → Pat}

namespace Four

theorem peak (g : Jumps T F) (t : Four) (s : t.Safe) (h : n < t.grade) :
    ∃ z, coreBound < z ∧ stage F n z = z ∧ z ≤ t.val F := by
  induction t generalizing n T F with
  | atom => simp [grade] at h
  | branch i a b c p q r =>
    obtain ⟨u,v,w,l⟩ := s
    have d := parts g i a b c
    rw [grade,lt_max_iff,lt_max_iff,lt_max_iff] at h
    rcases h with (((h|h)|h)|h)
    · obtain ⟨z,x,y,e⟩ := p g u h
      exact ⟨z,x,y,e.trans d.1⟩
    · obtain ⟨z,x,y,e⟩ := q g v h
      exact ⟨z,x,y,e.trans d.2.1⟩
    · by_cases f : i = 3
      · rw [if_pos f] at h
        split_ifs at h
        · omega
        rw [val,if_pos f,act,if_pos f]
        cases n with
        | zero =>
          obtain ⟨z,x,y,e⟩ := r g.large w (show 0 < c.grade by omega)
          have m := (large_mem g.normal g.eps).mp (show z ∈ Set.range (largeOn F) from ⟨z,y⟩)
          exact ⟨z,x,m.1,e.trans (le_max_right ..)⟩
        | succ n =>
          rw [show stage F (n+1) = stage (largeOn F) n from Function.iterate_succ_apply _ _ _]
          obtain ⟨z,x,y,e⟩ := r g.large w (show n < c.grade by omega)
          exact ⟨z,x,y,e.trans (le_max_right ..)⟩
      rw [if_neg f] at h
      obtain ⟨z,x,y,e⟩ := r g w h
      exact ⟨z,x,y,e.trans d.2.2⟩
    split_ifs at h with e
    · subst i
      have hn : n = 0 := by omega
      subst n
      change ∃ z, coreBound < z ∧ F z = z ∧
        z ≤ sectionAfter F (a.val F) (max 1 (b.val F)) (c.val F)
      obtain ⟨x,k⟩ := (section_tail g.normal g.eps (a.val F) (max 1 (b.val F)) _).mp ⟨c.val F,rfl⟩
      have y := sec_fix _ g.normal (g.eps.pos 0) (zero_lt_one.trans_le (le_max_left ..)) k
      rw [sec_zero_coef] at y
      exact ⟨_,(l rfl g).trans_lt x,y.1,le_rfl⟩
    omega

end Four

namespace Mixed
def grade (p : Mixed) := p.shape.grade

theorem above (g : Jumps T F) (p : Mixed) (h : n+1 < p.grade) :
    ceilingAt (stage F n) < p.rank F := by
  obtain ⟨z,x,y,e⟩ := Four.peak g _ p.rooted.2 h
  rw [stage_succ] at y
  have j := (support g n).large
  have t : coreBound+1 < z := by
    have l := isPrincipal_add_omega0_opow z
    have a := j.eps z
    rw [y] at a
    rw [a] at l
    exact l x (strong.trans x)
  have b := (offset_spec j.normal coreBound).2
    (show coreBound < largeOn (stage F n) (coreBound+1) from
      (lt_add_one _).trans_le j.normal.strictMono.le_apply)
  exact (offset_next j.normal coreBound).symm.trans_lt
    (((j.normal.strictMono (b.trans_lt t)).trans_eq y).trans_le e)

theorem separated (g : Jumps T F) (p q : Mixed) (h : p.grade < q.grade) :
    p.rank F < q.rank F := by
  by_cases a : p.grade = 0
  · obtain ⟨z,l,eqZ,e⟩ := Four.peak g _ q.rooted.2 (show 0 < q.shape.grade from zero_le.trans_lt h)
    suffices p.rank F = coreBound from this.trans_lt (l.trans_le e)
    clear h
    clear e eqZ l z q
    induction p generalizing F T with
    | seed => rfl
    | raise p ih =>
      rw [rank_raise]
      apply ih g.large
      simp only [grade,shape,Four.grade] at a
      split_ifs at a <;> simp_all [grade]
    | move => simp [grade,shape,Four.grade] at a
  have k : p.shape.grade ≤ p.grade-1+1 := by change p.grade ≤ _; omega
  exact (Four.upper g p.shape k).trans (above g q (by omega))
end Mixed

#print axioms Four.peak
#print axioms Mixed.above
#print axioms Mixed.separated

end
end LogicUnity.CrossRepo.PointerCover.Stack
