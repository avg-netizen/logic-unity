import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns
import LogicUnity.CrossRepo.RoadMixedMinimaParser
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.PointerCoverParseBound

/-!
# The shortest Mixed tape, and the first address of a least chart that is not known

* **`shortest_iff`**: over every base, exactly one Mixed tape has at most eight rows, five beyond the stem: the seed `BOGainLimit.gainLimit`. `parsed_shortest`: the same for the parser; `seed_rank`: its rank. `next_rows`: every other one has at least 22 rows plus the rows of a base step.
* **`six_iff`**: behind the first five addresses [0,1,2,4,256] a sixth address t passes the test exactly if `Triple 4 256 t`: some word has critical index 4 and sends 4 to 256 and 256 to t. No hypothesis.
* **`gain_six`**: under `Leveled`, if the seed has a least chart, this begins [0,1,2,4,256,v], where v is the least t with `Triple 4 256 t`; v ≥ 2^(2^2059); and then no chart of the seed has a sixth address below v. Without a least chart the last part is not proved.
* **`gain_seven`**: in every admitted chart of the seed the seventh address is at least tower (C2 16). **`floor_not_admitted`**: so `floorChart` of `RoadMixedMinimaResidualColumns`, whose seventh address is tower (C2 8), is not admitted, and `gain_least_of_admitted` there has a false hypothesis. No hypothesis is used.
  These two statements were first written down in a draft by Gemini (claim 2026-12-23-2032, `GeminiMixedMinimaFloorRefutation`), which does not compile; the proofs here are separate.

Not claimed: that the seed has a least chart, or that it has none; the value v; that v alone decides the question.
-/

namespace LogicUnity.CrossRepo.RoadMixedLeastSix

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima
open AppDyadicCritical (Leveled)
open BOPath.Above.Product PointerCover.Stack

/-! ## The list -/

section
variable {T : ℕ → Pat}

theorem seed_tape (T : ℕ → Pat) : Mixed.tape T .seed = BOGainLimit.gainLimit := gain_limit_shape.symm
/-- Every other Mixed tape is much longer. -/
theorem next_rows (g : Segment T) (p : Mixed) (h : p.tape T ≠ BOGainLimit.gainLimit) :
    (T 5).length + 22 ≤ (p.tape T).length := by
  have k := Mixed.Parse.beyond g p fun e => h (by rw [Mixed.tape,e,gain_limit_shape])
  rw [Mixed.tape,List.length_append]
  change _ ≤ 3 + _
  omega
/-- **The seed is the only Mixed tape with at most eight rows.** -/
theorem shortest_iff (g : Segment T) (p : Mixed) :
    (p.tape T).length ≤ 8 ↔ p.tape T = BOGainLimit.gainLimit := by
  refine ⟨fun h => ?_,fun h => by rw [h]; decide⟩
  by_contra n
  have := next_rows g p n
  omega
/-- The same for the parser: it accepts exactly one tape with at most eight rows. -/
theorem parsed_shortest {F : K → K} (g : Jumps T F) {P : Pat} (l : P.length ≤ 8) :
    (Mixed.Parse.decode (T 5) P).isSome = true ↔ P = BOGainLimit.gainLimit := by
  rw [Mixed.Parse.decode_spec g.toSegment]
  constructor
  · rintro ⟨p,_,rfl⟩; exact (shortest_iff g.toSegment p).mp l
  · rintro rfl; exact ⟨.seed,trivial,seed_tape T⟩
/-- Its rank. -/
theorem seed_rank : HasRankRaw BOGainLimit.gainLimit Alexander313.Carlson.coreBound := by
  rw [gain_limit_shape]; exact factor_block.rank
end

/-! ## The sixth address -/

variable {t : ℕ} {ys : List ℕ}

/-- **The sixth address behind [0,1,2,4,256] asks for one word 4 ↦ 256 ↦ t.** -/
theorem six_iff : Project BOGainLimit.gainLimit [0,1,2,4,256,t] ↔ Triple 4 256 t := by
  constructor
  · intro h
    have r := h.rows ([3,4,5,6],1) (by rw [gain_rows]; simp)
    exact r.resolve_left (by simp [pins])
  · intro h
    have lt : 508 ≤ t := by have := RealizeTapeGaps.triple (by decide : 4 < 256) h; omega
    obtain ⟨N,hN⟩ : ∃ N, N = t+9 := ⟨_,rfl⟩
    obtain ⟨v,s,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp h
    obtain ⟨W,p⟩ := orbit_pull N v
    obtain ⟨c,g₀,g₁,_⟩ := generator_small (show 9 ≤ N by omega)
    have p₀ := p 0
    have p₁ := p 1
    have p₂ := p 2
    simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
    rw [c,s] at p₀
    rw [c,s,g₀,v₀] at p₁
    rw [c,s,g₀,g₁,v₀,v₁] at p₂
    have W0 : sigN N W = 0 := by
      by_contra q
      have f := actN_fix (N:=N) (a:=W) (Nat.pos_of_ne_zero q)
      omega
    have st := RoadStem256.stem_least.1.rows
    refine ⟨by rw [gain_limit_shape]; exact factor_block.root.valid,by rw [gain_rows]; simp,by simp; omega,?_⟩
    intro r m
    rw [gain_rows] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (st ([0,1,2],1) (by decide))
    · exact .inr (st ([0,1,2,3],1) (by decide))
    · exact .inr (st ([0,1,2,3,4],2) (by decide))
    · change Pass [0,1,2,4,256,t] 3
      refine .inr ((witness_at (N:=N) (by simp; omega) _).mpr ⟨W,⟨by simp,W0⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
      · exact p₀.symm
      · exact p₁.symm
      · exact p₂.symm
    · exact .inr h
    · change Pass [4,256,t] 2
      obtain ⟨a,b⟩ := pair_actions (show 4 < t by omega) (show t < N by omega)
      refine .inr ((witness_at (N:=N) (by simp; omega) _).mpr ⟨_,⟨by simp,a⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      exact b
    · change Pass [t] 1
      obtain ⟨a,_⟩ := pair_actions (show t < t+1 by omega) (show t+1 < N by omega)
      refine .inr ((witness_at (N:=N) (by simp; omega) _).mpr ⟨_,⟨by simp,a⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      omega
    · change Pass [0,1,2] 3
      refine .inr ((witness_at (N:=N) (by simp; omega) _).mpr ⟨_,⟨by simp,c⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      omega

section
variable (H : Leveled)
include H

/-- Under `Leveled` some word 4 ↦ 256 ↦ t exists, so there is a least t. -/
theorem triple_exists : ∃ t, Triple 4 256 t := by
  have a : Project BOGainLimit.gainLimit [0,1,2,4,256] := by
    rw [gain_limit_shape]
    exact (prefix_iff factor_block.root.valid gain_linked rfl).mpr RoadStem256.stem_least.1
  obtain ⟨N,h⟩ := a.next H (by rw [gain_rows]; simp)
  exact ⟨N,six_iff.mp (h N le_rfl)⟩

/-- **The first address of a least chart of the seed that is not known.** -/
theorem gain_six (l : Least BOGainLimit.gainLimit ys) :
    ∃ v, ys.take 6 = [0,1,2,4,256,v] ∧ Triple 4 256 v ∧ (∀ t, Triple 4 256 t → v ≤ t) ∧
      2^(2^2059) ≤ v ∧ ∀ zs, Admitted BOGainLimit.gainLimit zs → v ≤ RealizeTapeRecognition.read zs 5 := by
  have five := RoadStem256.gain_limit_fifth H l
  have len : ys.length = 10 := l.1.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨v,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at five
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := five
  have tr : Triple 4 256 v := six_iff.mp (restrict l.1 ⟨qs,rfl⟩)
  refine ⟨v,rfl,tr,fun t h => ?_,four_far RoadStem256.triple_two_four tr,fun zs a => ?_⟩
  · obtain ⟨zs,a,ws,rfl⟩ := (six_iff.mpr h).extend H
    have := l.2 _ a
    simp only [List.cons_append,List.forall₂_cons] at this
    exact this.2.2.2.2.2.1
  · exact (pointwise_iff (l.1.length.trans a.length.symm)).mp (l.2 zs a) 5 (by simp)
end

/-! ## The seventh address, and the chart of the old lower bounds -/

/-- **The seventh address of every admitted chart of the seed is at least tower (C2 16)**: the word x3 ↦ x4 ↦ x5 ↦ x6 gives two triples from x3, so four from x2, so sixteen words from x0. -/
theorem gain_seven {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) : x0 + RealizeTapePointwise.tower (C2 16) ≤ x6 := by
  have o := h.sorted
  simp at o
  obtain ⟨N,hN⟩ : ∃ N, N = x9+1 := ⟨_,rfl⟩
  obtain ⟨z,⟨u,su,u₀,u₁,u₂⟩,⟨w,_,w₀,w₁,w₂⟩,⟨q,sq,q₀,q₁,q₂⟩,_⟩ := gain_words (N:=N) h (by omega)
  have v₀ : actN N (.dot w u) x2 = x3 := by have i := actN_app N w u x0; rwa [w₀,u₀,w₁] at i
  have v₁ : actN N (.dot w u) x3 = x4 := by have i := actN_app N w u x1; rwa [w₁,u₁,w₂] at i
  have V : TripleAt N x2 x3 x4 := ⟨_,by rw [sigN_app,su,w₀],v₀,v₁⟩
  have E₀ : TripleAt N x3 x4 x5 := ⟨q,sq,q₀,q₁⟩
  have f₀ : actN N (.dot q q) x4 = x5 := by have i := actN_app N q q x3; rwa [q₀,q₁] at i
  have f₁ : actN N (.dot q q) x5 = x6 := by have i := actN_app N q q x4; rwa [q₁,q₂] at i
  have E₁ : TripleAt N x3 x5 x6 := E₀.push (actN_fix (by rw [sigN_app,sq,q₀]; omega)) f₀ f₁
  have k : Chain x3 x4 2 x6 := .snoc (.snoc (.nil (by omega)) (by omega) (E₀.triple (by omega) (by omega) (by omega)))
    (by omega) (E₁.triple (by omega) (by omega) (by omega))
  have c := double_chain (V.triple (by omega) (by omega) (by omega)) (by omega) (by omega) k
  have r := c.column_count z ⟨N,u,by omega,su,u₀,u₁,u₂⟩ (by omega) (by omega) (by omega)
  have e : (2:ℕ)^(2^2) = 16 := by norm_num
  rwa [e] at r

/-- **The chart of the old lower bounds is not admitted.** -/
theorem floor_not_admitted : ¬ Admitted BOGainLimit.gainLimit floorChart := by
  intro h
  have k := gain_seven (x0:=0) (x1:=1) (x2:=RealizeTapePointwise.tower (C2 0)) (x3:=RealizeTapePointwise.tower (C2 (2^0))) (x4:=RealizeTapePointwise.tower (C2 (2^1)))
    (x5:=RealizeTapePointwise.tower (C2 (2^2))) (x6:=RealizeTapePointwise.tower (C2 (2^3))) (x7:=RealizeTapePointwise.tower (C2 (2^4))) (x8:=RealizeTapePointwise.tower (C2 (2^5)))
    (x9:=RealizeTapePointwise.tower (C2 (2^7))) h
  have mono : StrictMono C2 := strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have two (a b : ℕ) (l : a < b) : RealizeTapePointwise.tower a < RealizeTapePointwise.tower b := Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) l)
  have l := two _ _ (mono (show 2^3 < 16 by norm_num))
  rw [Nat.zero_add] at k
  exact absurd k (not_le.mpr l)
theorem floor_not_least : ¬ Least BOGainLimit.gainLimit floorChart := fun h => floor_not_admitted h.1

end LogicUnity.CrossRepo.RoadMixedLeastSix

#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.shortest_iff
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.next_rows
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.parsed_shortest
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.seed_rank
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.six_iff
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.triple_exists
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.gain_six
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.gain_seven
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.floor_not_admitted
