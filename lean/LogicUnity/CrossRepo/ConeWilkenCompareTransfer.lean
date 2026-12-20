import LogicUnity.CrossRepo.ConeWilkenCompareStrict

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {N i j k n m : ℕ} {a b d x y : O}
variable {F G : Frame}
variable {p q : Letter} {xs ys : List Letter}

/-!
# Finite terms on different Wilken ladders

The ψ image of a word is unchanged by changing the upper cardinals.
Strict comparison in that image guarantees that a descending sum
remains descending. The output rank of a letter determines exactly
which cardinal bounds it satisfies.
-/

structure Transfer (F G : Frame) (p q : Letter) : Prop where
  image : p.dst = q.dst
  earlier : ∀ i, p.prior i = q.prior i
  bound : ∀ i, p.src < F.Ω (i+1) → q.src < G.Ω (i+1)

structure Agreement (F G : Frame) (xs ys : List Letter) : Prop where
  image : target xs = target ys
  earlier : ∀ i, peak i xs = peak i ys
  covers : ∀ q ∈ ys, ∃ p ∈ xs, Transfer F G p q

theorem Agreement.bound (u : Agreement F G xs ys) (i : ℕ) (h : source xs < F.Ω (i+1)) :
    source ys < G.Ω (i+1) := by
  apply sumL_lt_of ⟨G.ladder.pos _, G.ladder.principal _⟩
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, hp, t⟩ := u.covers q hq
  exact t.bound i ((head_le_sumL (List.mem_map_of_mem hp)).trans_lt h)

theorem Agreement.collapse (u : Agreement F G xs ys) (v : Word G N n ys) (hj : j < N) :
    Transfer F G (collapse F N j xs) (collapse G N j ys) := by
  have c : code j xs = code j ys := by rw [code, code, u.earlier j, u.image]
  constructor
  · exact congrArg (psiN N j) c
  · intro i
    rcases lt_trichotomy i j with l|rfl|l
    · rw [prior_higher l, prior_higher l, u.earlier i]
    · rw [prior_same, prior_same]
      exact c
    · rw [prior_lower l, prior_lower l]
  · intro i h
    rcases lt_or_ge i j with l|l
    · exact (h.not_ge (Omega_succ_le_theta_high F.ladder l hj _)).elim
    · exact (v.collapses hj).trans_le (G.ladder.strictMono.monotone (Nat.succ_le_succ l))

theorem LetterOK.weak (vp : LetterOK F N n p) (vq : LetterOK F N m q) (e : p.src ≤ q.src) :
    p.dst ≤ q.dst := by
  rcases e.lt_or_eq with l|l
  · exact (vp.strict vq l).le
  · exact (congrArg Letter.dst (vp.unique vq l)).le

theorem Word.of_transfers (w : Word F N n xs)
    (step : ∀ p ∈ xs, ∃ q, LetterOK G N n q ∧ Transfer F G p q) :
    ∃ ys, Word G N n ys ∧ Agreement F G xs ys := by
  induction xs with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, ⟨rfl, fun _ => rfl, by simp⟩⟩
  | cons p xs ih =>
    obtain ⟨q, vq, c⟩ := step p List.mem_cons_self
    obtain ⟨ys, v, u⟩ := ih w.tail (fun r h => step r (List.mem_cons_of_mem _ h))
    refine ⟨q::ys, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, v.1⟩
      intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr, cr⟩ := u.covers z hz
      have rmem : r ∈ p::xs := List.mem_cons_of_mem _ hr
      have le := (w.2 r rmem).weak (w.2 p List.mem_cons_self) (w.head_bound rmem)
      rw [cr.image, c.image] at le
      exact le_of_not_gt fun g => le.not_gt (vq.strict (v.2 z hz) g)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact vq
      · exact v.2 z hz
    · rw [target_cons, target_cons, c.image, u.image]
    · intro i
      rw [peak_cons, peak_cons, c.earlier i, u.earlier i]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨p, List.mem_cons_self, c⟩
      obtain ⟨r, hr, t⟩ := u.covers z hz
      exact ⟨r, List.mem_cons_of_mem _ hr, t⟩

theorem Word.transfer (w : Word F N n xs) (G : Frame) :
    ∃ ys, Word G N n ys ∧ Agreement F G xs ys := by
  induction n generalizing xs with
  | zero => exact w.of_transfers fun p hp => False.elim (w.2 p hp)
  | succ n ih =>
    apply w.of_transfers
    intro p hp
    obtain ⟨j, zs, hj, vz, b, rfl⟩ := (w.2 p hp).unfold
    obtain ⟨ys, vy, u⟩ := ih vz
    exact ⟨collapse G N j ys, ⟨j, ys, hj, vy, u.bound (j+1) b, rfl⟩, u.collapse vy hj⟩

end LogicUnity.CrossRepo.ConeWilkenCompare

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Agreement.bound
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Agreement.collapse
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.transfer

