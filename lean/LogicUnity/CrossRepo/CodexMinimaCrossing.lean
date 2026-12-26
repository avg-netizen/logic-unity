import LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower
import LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14
import LogicUnity.CrossRepo.RealizeTapePointwiseCenter

/-!
# The sixth address of the shortest Mixed tape

A return chain lowers all the critical indices strictly above its starting
point and below its end to the one starting point, at no greater cost at the end.
We apply this at 4 and 256 to every one of the first four addresses of the seed.
-/

namespace LogicUnity.CrossRepo.CodexMinimaCrossing

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open GeminiMixedReturnsFourLtTower (returns_256_4)
open GeminiSeedTransport (six_iff_ge)
open BOPath.Above.Product (stem factor_block)

local notation "seed" => BOGainLimit.gainLimit

variable {a b c d e t s r u p q i j m n x y z v w : ℕ}

/-! ## Lower bounds with a prescribed intermediate address -/

/-- Doubling a chain of triples after a prescribed prefix produces a chain
from the end of that prefix. The prefix has already paid for its doubles. -/
theorem suffix_double (ab : a < b) (bc : b < c) (z : Triple a b c)
    (P : Chain b c n d) (Q : Chain b d m e) :
    Chain a d (2 ^ (n + m) - 2 ^ n) e := by
  induction Q with
  | nil => simp only [Nat.add_zero, Nat.sub_self]; exact .nil (ab.trans (bc.trans_le P.lt.2))
  | @snoc m x y Q l h ih =>
    obtain ⟨f, sf, fb, fx⟩ :=
      (triple_iff (N := y+1) (by have := Q.lt; omega) (by omega) (by omega)).mp h
    have fa : actN (y+1) f a = a := actN_fix (by omega)
    have R := (double_chain z ab bc (P.append Q)).transport (f := f) (N := y+1)
      (by omega) (by rw [fx]; omega)
    rw [fa,fb,fx] at R
    have hle : 2 ^ n ≤ 2 ^ (n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.add_assoc, pow_succ, Nat.mul_two, Nat.add_sub_assoc hle,
      Nat.add_comm (2^(n+m))]
    exact ih.append R

/-- If the first, second and third links of the chart are stretched,
the fifth address must pay for them even after the other links are forgotten. -/
theorem stem_bounds (h : Admitted stem [a,b,c,d,e]) :
    a + 256 * (b-a) ≤ e ∧ a + 128 * (c-a) ≤ e ∧ a + 64 * (d-a) ≤ e := by
  obtain ⟨z,ab,bc,_⟩ := stem_quads h
  have ord := h.sorted
  simp at ord
  obtain ⟨N,hN⟩ : ∃ N, N = e+1 := ⟨_,rfl⟩
  obtain ⟨_, _, _, _, ⟨f, sf, fa, fb, fc⟩, ⟨g, _, ga, gb, gc⟩⟩ :=
    stem_words (N := N) h (by omega)
  have X : Triple b c d := by
    refine (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr
      ⟨.dot f f, by rw [sigN_app, sf, fa], ?_, ?_⟩
    · have l := actN_app N f f a
      rwa [fa,fb] at l
    · have l := actN_app N f f b
      rwa [fb,fc] at l
  have Y : Triple c d e := by
    refine (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr
      ⟨.dot g f, by rw [sigN_app, sf, ga], ?_, ?_⟩
    · have l := actN_app N g f a
      rwa [ga,fa,gb] at l
    · have l := actN_app N g f b
      rwa [gb,fb,gc] at l
  have P : Chain b c 1 d := .snoc (.nil bc) (by omega) X
  have R₂ : Chain b d 2 e := by
    obtain ⟨w, sw, wc, wd⟩ :=
      (triple_iff (N := N) (by omega) (by omega) (by omega)).mp Y
    have wa : actN N w a = a := actN_fix (by omega)
    have wb : actN N w b = b := actN_fix (by omega)
    obtain ⟨F, sF, Fa, Fb, Fd⟩ := (QuadAt.push (f := w)
      (show QuadAt N a b c d from ⟨f,sf,fa,fb,fc⟩) wa wb wc wd)
    have R' := (double_chain z ab bc P).transport (N := N) (f := F)
      (by omega) (by rw [Fd]; omega)
    rw [Fa,Fb,Fd] at R'
    exact R'
  have R : Chain b c 3 e := P.append R₂
  exact ⟨(double_chain z ab bc R).count,
    (suffix_double ab bc z (.nil bc) R).count,
    (suffix_double ab bc z P R₂).count⟩

/-- At the minimum fifth address the entire stem is forced, without leastness. -/
theorem stem_rigid (h : Admitted stem [a,b,c,d,256]) :
    a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4 := by
  obtain ⟨A,B,C⟩ := stem_bounds h
  have l := (pointwise_iff (show [0,1,2,4,256].length = [a,b,c,d,256].length from rfl)).mp
    (RoadStem256.stem_least.2 _ h) 3 (by decide)
  change 4 ≤ d at l
  have ord := h.sorted
  simp at ord
  omega

/-! ## Changing the critical index at a crossing -/

/-- If a triple starts after the origin of a return chain, but below its end q,
one can lower the origin to the start of the chain. The resulting triple
reaches at least q, and ends strictly earlier if the old triple overshot q. -/
theorem lower_crossing (R : Returns q p)
    (l : p < i) (u : i < q) (b : q ≤ e) (h : Triple i e t) :
    ∃ e' t', q ≤ e' ∧ e' < t' ∧ t' ≤ t ∧ (q < e → t' < t) ∧ Triple p e' t' := by
  have et : e < t := by have := RealizeTapeGaps.triple (u.trans_le b) h; omega
  obtain ⟨f, sf, _, fe⟩ :=
    (triple_iff (N := t+1) (by omega) (by omega) (by omega)).mp h
  have fq : actN (t+1) f q ≤ t := (actN_mono _ _ b).trans_eq fe
  obtain ⟨e', t', lo, lt, hi, tr⟩ := R.reduce (N := t+1) f (by omega) (by omega)
    (actN_fix (by omega)) (by omega)
  refine ⟨e', t', lo, lt, hi.trans fq, ?_, tr⟩
  exact fun b' => hi.trans_lt ((actN_strict_active b' (by omega : actN (t+1) f q < t+1)).trans_eq fe)

/-- At the cost of a fixed endpoint, the critical index may be the
start of the return chain as well. -/
theorem crossing_iff (R : Returns q p) :
    (∃ i e, p ≤ i ∧ i < q ∧ q ≤ e ∧ Triple i e t) ↔
      ∃ e, q ≤ e ∧ Triple p e t := by
  constructor
  · rintro ⟨i,e,l,u,b,h⟩
    rcases l.eq_or_lt with rfl|l
    · exact ⟨e,b,h⟩
    obtain ⟨e',t',lo,lt,hi,_,tr⟩ := lower_crossing R l u b h
    exact ⟨e',lo,tr.raise (R.lt.trans_le lo) lt hi⟩
  · rintro ⟨e,b,h⟩
    exact ⟨p,e,le_rfl,R.lt,b,h⟩

/-- The first four entries of the seed are *all* critical indices for
a single triple with the last two entries of its six-place prefix. -/
theorem four_origins (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) :
    ∀ i ∈ [a,b,c,d], Triple i e t := by
  have ord := h.sorted
  simp at ord
  have top : p < p+1 := Nat.lt_succ_self _
  obtain ⟨_,_,⟨f,sf,fa,fb,fe⟩,_⟩ := gain_level h top
  obtain ⟨_,C,_⟩ := gain_level_four h top
  obtain ⟨_,_,_,⟨q,sq,qd,qe,_⟩,_⟩ := gain_words h top
  have A : Triple a b e :=
    (triple_iff (N := p+1) (by omega) (by omega) (by omega)).mpr ⟨f,sf,fa,fb⟩
  have B : Triple b e t := by
    refine (triple_iff (N := p+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot f f, by rw [sigN_app, sf, fa], ?_, ?_⟩
    · have l := actN_app (p+1) f f a
      rwa [fa,fb] at l
    · have l := actN_app (p+1) f f b
      rwa [fb,fe] at l
  have D : Triple d e t :=
    (triple_iff (N := p+1) (by omega) (by omega) (by omega)).mpr ⟨q,sq,qd,qe⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact B.back (by omega) A (by omega) (by omega) le_rfl
  · exact B
  · exact C.triple (by omega) (by omega) (by omega)
  · exact D

/-- The seed admits the same sixth address on a prefix starting with
0, 1, 2, 4 if *any* of its first four addresses belongs to [4,256). -/
theorem normalize (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (hi : i ∈ [a,b,c,d]) (l : 4 ≤ i) (k : i < 256) :
    ∃ e', 256 ≤ e' ∧ Project seed [0,1,2,4,e',t] := by
  obtain ⟨e',lo,T⟩ := (crossing_iff returns_256_4).mp
    ⟨i,e,l,k,(gain_lower h).1,four_origins h i hi⟩
  exact ⟨e',lo,(six_iff_ge lo).mpr T⟩

/-- An interior address gives a strictly cheaper prefix. The case where
the fifth address is 256 is impossible by the rigidity of the stem. -/
theorem normalize_strict (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (hi : i ∈ [a,b,c,d]) (l : 4 < i) (k : i < 256) :
    ∃ e' t', 256 ≤ e' ∧ t' < t ∧ Project seed [0,1,2,4,e',t'] := by
  have hi' := hi
  simp at hi'
  have gt : 256 < e := by
    rcases (gain_lower h).1.eq_or_lt with he|he
    · subst e
      have := stem_rigid (GeminiMixedSeedPlaces.general_admitted_implies h).1
      omega
    · exact he
  obtain ⟨e',t',lo,_,_,lt,tr⟩ := lower_crossing returns_256_4 l k gt.le (four_origins h i hi)
  exact ⟨e',t',lo,lt gt,(six_iff_ge lo).mpr tr⟩

/-- All three early addresses are critical indices for the pair (d,e). -/
theorem three_origins (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) :
    ∀ i ∈ [a,b,c], Triple i d e := by
  have ord := h.sorted
  simp at ord
  have top : p < p+1 := Nat.lt_succ_self _
  obtain ⟨_,⟨f,sf,fa,fb,fd⟩,_⟩ := gain_level h top
  obtain ⟨C,_⟩ := gain_level_four h top
  have A : Triple a b d :=
    (triple_iff (N := p+1) (by omega) (by omega) (by omega)).mpr ⟨f,sf,fa,fb⟩
  have B : Triple b d e := by
    refine (triple_iff (N := p+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot f f, by rw [sigN_app, sf, fa], ?_, ?_⟩
    · have l := actN_app (p+1) f f a
      rwa [fa,fb] at l
    · have l := actN_app (p+1) f f b
      rwa [fb,fd] at l
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact B.back (by omega) A (by omega) (by omega) le_rfl
  · exact B
  · exact C.triple (by omega) (by omega) (by omega)

/-- For large d, even an earlier 4 gives a strictly cheaper prefix. -/
theorem normalize_early (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (hi : i ∈ [a,b,c]) (l : 4 ≤ i) (k : i < 256) (hd : 256 ≤ d) :
    ∃ d', 256 ≤ d' ∧ e < t ∧ Project seed [0,1,2,4,d',e] := by
  obtain ⟨d',lo,T⟩ := (crossing_iff returns_256_4).mp
    ⟨i,d,l,k,hd,three_origins h i hi⟩
  have ord := h.sorted
  simp at ord
  exact ⟨d',lo,by omega,(six_iff_ge lo).mpr T⟩

/-- If any of the first three entries is 2 or 3, the two triples
needed behind 0,1,2 are already present, after lowering the 3. -/
theorem two_triples (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (hi : i ∈ [a,b,c]) (l : 2 ≤ i) (k : i < 4) :
    Triple 2 d e ∧ Triple d e t := by
  obtain ⟨_,hd,_,de,_⟩ := GeminiMixedSeedPlaces.general_admitted_implies h
  exact ⟨(three_origins h i hi).back_interval (k := 1) (by decide) l k hd de,
    four_origins h d (by simp)⟩

/-- Conversely, at arbitrary d ≥ 4 the two triples already give the
entire six-place prefix behind 0,1,2. -/
theorem project_two (hd : 4 ≤ d) (A : Triple 2 d e) (B : Triple d e t) :
    Project seed [0,1,2,d,e,t] := by
  have st := stem_base_iff.mpr ⟨hd,A⟩
  have de : d < e := by have := RealizeTapeGaps.triple (by omega : 2 < d) A; omega
  have et : e < t := by have := RealizeTapeGaps.triple de B; omega
  refine ⟨by rw [gain_limit_shape]; exact factor_block.root.valid,
    by rw [gain_rows]; simp, by simp; omega, ?_⟩
  intro ρ m
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (st.rows ([0,1,2],1) (by decide))
  · exact .inr (st.rows ([0,1,2,3],1) (by decide))
  · exact .inr (st.rows ([0,1,2,3,4],2) (by decide))
  · exact (link_three (by omega) de et).mpr B
  · exact .inr B
  · change Pass [d,e,t] 2
    obtain ⟨s,j⟩ := pair_actions (de.trans et) (Nat.lt_succ_self _)
    refine .inr ((witness_at (N := t+1) (by simp; omega) _).mpr ⟨_,⟨by simp,s⟩,?_⟩)
    intro i bi
    have : i = 0 := by simp at bi; omega
    subst i
    exact j
  · change Pass [t] 1
    obtain ⟨s,_⟩ := pair_actions (Nat.lt_succ_self t) (Nat.lt_succ_self _)
    refine .inr ((witness_at (N := t+2) (by simp) _).mpr ⟨_,⟨by simp,s⟩,?_⟩)
    intro i bi
    simp at bi
  · change Pass [0,1,2] 3
    refine .inr ((witness_at (N := 9) (by simp) _).mpr
      ⟨.gen,⟨by simp,(generator_small (le_refl 9)).1⟩,?_⟩)
    intro i bi
    simp at bi

/-! ## Exact endpoints and full charts -/

/-- Two adjacent exponent intervals meet at 16. A triple passing
256 can be pulled all the way back to 4, keeping both later addresses. -/
theorem back_four (l : 4 ≤ i) (k : i < 256) (lo : 256 ≤ e) (h : Triple i e t) :
    Triple 4 e t := by
  have et : e < t := by have := RealizeTapeGaps.triple (k.trans_le lo) h; omega
  rcases lt_or_ge i 16 with m|m
  · exact (Slide.zero 16).back_to (b:=2) (k:=1) (by decide) l m (by change 16 ≤ e; omega) et h
  · have T : Triple 16 e t := (Slide.zero 256).back_to (b:=4) (k:=2) (by decide) m k lo et h
    exact T.back et GeminiMixedReturnsFourLtTower.triple_four_sixteen_256
      (by decide) (by decide) lo

/-- A further pullback through 2, 4, 256. -/
theorem back_two (l : 2 ≤ i) (k : i < 256) (lo : 256 ≤ d) (h : Triple i d e) :
    Triple 2 d e := by
  have de : d < e := by have := RealizeTapeGaps.triple (k.trans_le lo) h; omega
  rcases lt_or_ge i 4 with m|m
  · exact h.back_interval (k:=1) (by decide) l m (by change 4 ≤ d; omega) de
  · exact (back_four m k lo h).back de RoadStem256.triple_two_four (by decide) (by decide) lo

/-- The final link in an arbitrary chart entails the corresponding
triple. No coordinates need to be canonical. -/
theorem final_triple (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) : Triple s u p := by
  have o := h.sorted
  simp at o
  have top : p < p+1 := Nat.lt_succ_self p
  obtain ⟨_,⟨f,sf,fa,fb,_⟩,_,_,_,⟨q,_,qa,qb,qc⟩⟩ := gain_words h top
  refine (triple_iff (N:=p+1) (by omega) (by omega) top).mpr
    ⟨.dot q f,by rw [sigN_app,sf,qa],?_,?_⟩
  · have l := actN_app (p+1) q f a
    rwa [qa,fa,qb] at l
  · have l := actN_app (p+1) q f b
    rwa [qb,fb,qc] at l

/-- The exact condition for keeping all of places 4 to 10 unchanged
while replacing the first three by 0, 1, 2. -/
theorem replace_three_iff (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) :
    Admitted seed [0,1,2,d,e,t,s,r,u,p] ↔ Triple 2 d e := by
  obtain ⟨_,hd,he,de,et,ts,sr,ru,up,_⟩ := GeminiMixedSeedPlaces.general_admitted_implies h
  constructor
  · exact fun k => stem_triple (GeminiMixedSeedPlaces.general_admitted_implies k).1
  intro A
  have st := stem_base_iff.mpr ⟨hd,A⟩
  refine ⟨h.valid,h.length,by simp; omega,fun ρ m => ?_⟩
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact st.rows ([0,1,2],1) (by decide)
  · exact st.rows ([0,1,2,3],1) (by decide)
  · exact st.rows ([0,1,2,3,4],2) (by decide)
  · exact ((link_three (by omega) de et).mpr (four_origins h d (by simp))).resolve_left (by simp)
  · exact h.rows ([3,4,5,6],1) (by decide)
  · exact h.rows ([3,4,5,6,7],2) (by decide)
  · exact h.rows ([5,6,7,8],1) (by decide)
  · exact ((link_three (by omega) (sr.trans ru) up).mpr (final_triple h)).resolve_left (by simp)

/-- Whenever one of the first three places lies in the lower band,
the entire chart normalizes. For a high fourth address the band
extends up through 255. -/
theorem replace_three (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (hi : i ∈ [a,b,c]) (l : 2 ≤ i) (k : i < 4 ∨ i < 256 ∧ 256 ≤ d) :
    Admitted seed [0,1,2,d,e,t,s,r,u,p] := by
  apply (replace_three_iff h).mpr
  rcases k with m|⟨m,n⟩
  · exact (two_triples h hi l m).1
  · exact back_two l m n (three_origins h i hi)

/-! ## An exact split of the first open test -/

/-- Three remaining tests. The third skips every possible
critical index in [2,256) for d,e and in [4,256) for e,t. -/
structure SixthTests (v : ℕ) : Prop where
  fixed : ∀ e t, 256 < e → Triple 4 e t → v ≤ t
  two : ∀ d e t, 256 ≤ d → Triple 2 d e → Triple d e t →
    ¬ Triple 4 d e → ¬ Triple 4 e t → v ≤ t
  skip : ∀ a b c d e t, 256 ≤ c → (a < 2 ∨ 256 ≤ a) → (b < 2 ∨ 256 ≤ b) →
    ¬ Triple 2 d e → ¬ Triple 4 e t →
    Project seed [a,b,c,d,e,t] → v ≤ t

/-- Extending a six-place prefix and using the old stem minimum. -/
theorem step_prefix (H : Leveled) (g : Greedy v w x y z)
    (h : Step seed [0,1,2,4,256,v,w,x,y,z] 5)
    (P : Project seed [a,b,c,d,e,t]) : v ≤ t := by
  obtain ⟨m,hm,pref⟩ := P.extend H
  have below : ∀ j < 5, read [0,1,2,4,256,v,w,x,y,z] j ≤ read m j := by
    intro j b
    have k := stem_below hm j b
    rwa [read_prefix (ys:=[0,1,2,4,256,v,w,x,y,z]) ⟨[v,w,x,y,z],rfl⟩ (by simpa using b)] at k
  change read [0,1,2,4,256,v,w,x,y,z] 5 ≤ read [a,b,c,d,e,t] 5
  rw [read_prefix pref (by simp)]
  by_cases lt : ∃ j < 5, read [0,1,2,4,256,v,w,x,y,z] j < read m j
  · exact h m hm below lt
  · refine g.first.2 m hm 5 (by simp) fun j k => ?_
    exact ((below j k).eq_of_not_lt fun b => lt ⟨j,k,b⟩).symm

theorem SixthTests.cross (g : Greedy v w x y z) (h : SixthTests v)
    (he : 256 ≤ e) (hit : Triple 4 e t) : v ≤ t := by
  rcases he.eq_or_lt with rfl|k
  · exact g.six_le t hit
  · exact h.fixed e t k hit

theorem SixthTests.lower (g : Greedy v w x y z) (h : SixthTests v)
    (P : Admitted seed [a,b,c,d,e,t,s,r,u,p]) : v ≤ t := by
  obtain ⟨st,hd,he,de,et,_⟩ := GeminiMixedSeedPlaces.general_admitted_implies P
  have D := four_origins P d (by simp)
  by_cases K : Triple 4 e t
  · exact h.cross g he K
  have hd' : 256 ≤ d := le_of_not_gt fun l => K (back_four hd l he D)
  by_cases L : Triple 4 d e
  · exact (h.cross g hd' L).trans et.le
  by_cases M : Triple 2 d e
  · exact h.two d e t hd' M D L K
  have outside : ∀ i ∈ [a,b,c], i < 2 ∨ 256 ≤ i := by
    intro i hi
    by_contra! n
    exact M (back_two n.1 n.2 hd' (three_origins P i hi))
  have c0 := outside c (by simp)
  have := (stem_lower st).2.1
  exact h.skip a b c d e t (by omega) (outside a (by simp)) (outside b (by simp))
    M K (restrict P ⟨[s,r,u,p],rfl⟩)

/-- An equivalence for place 6 alone, independent of places 7 to 10. -/
theorem step_iff (H : Leveled) (g : Greedy v w x y z) :
    Step seed [0,1,2,4,256,v,w,x,y,z] 5 ↔ SixthTests v := by
  constructor
  · intro h
    refine ⟨fun e t k T => step_prefix H g h ((six_iff_ge k.le).mpr T),
      fun d e t hd A B _ _ => step_prefix H g h (project_two (by omega) A B),
      fun _ _ _ _ _ _ _ _ _ _ _ P => step_prefix H g h P⟩
  · intro h m hm _ _
    have len : m.length = 10 := hm.length
    rcases m with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
    exact h.lower g hm

/-! ## A lost factor of two costs an entire tower level -/

private theorem square_block (S : Slide p (tower n)) (lo : p < a)
    (hi : a < p + tower n) (w : p + tower n ≤ x)
    (v : x < t) (h : Triple a x t) : p + tower (n+1) ≤ t := by
  obtain ⟨f,sf,_,fx⟩ := (triple_iff (N:=t+1) (by omega) (by omega) (by omega)).mp h
  have fp : actN (t+1) f p = p := actN_fix (by omega)
  have u : actN (t+1) f (p + tower n) ≤ t := (actN_mono _ _ w).trans_eq fx
  have sq := S.square (returns_tower n) f (by rw [sf]; exact hi)
    (by rw [fp]; exact lo.trans hi) (u.trans_lt (Nat.lt_succ_self _))
  rw [tower_succ]
  exact sq.trans u

private theorem square_at (S : Slide p (tower n)) (lo : p < a)
    (hi : a < p + tower n) (w : p + tower n ≤ x)
    (v : x < t) (h : Triple a x t) : tower (n+1) ≤ t :=
  (Nat.le_add_left _ _).trans (square_block S lo hi w v h)

/-- When a is off its tower block boundary the last link from a suffices.
On a boundary, use the penultimate address in the chain from b instead. -/
private theorem two_last (ab : a < b)
    (hx : a + 2 * tower n ≤ x) (hy : a + tower (n+1) ≤ y)
    (bx : a + tower n * (b-a) ≤ x) (bt : a + tower (n+1) * (b-a) ≤ t)
    (xt : x < t) (yt : y < t) (X : Triple b x t) (Y : Triple a y t) :
    tower (n+2) ≤ t := by
  let p := a / tower (n+1) * tower (n+1)
  have hp : p ≤ a := Nat.div_mul_le_self a _
  have hq : a < p + tower (n+1) :=
    Nat.lt_div_mul_add (show 0 < tower (n+1) from Nat.two_pow_pos _)
  have S : Slide p (tower (n+1)) := Slide.divides (dvd_mul_left _ _)
  rcases hp.eq_or_lt with r|r
  · rw [r] at S
    by_cases top : a + tower (n+1) ≤ b
    · rw [tower_succ]
      exact (Nat.mul_le_mul_left _ (by omega : tower (n+1) ≤ b-a)).trans
        ((Nat.le_add_left _ _).trans bt)
    have lim : b < a + tower (n+1) := lt_of_not_ge top
    rcases lt_or_ge x (a + tower (n+1)) with u|u
    · have sm : b < a + tower n := by
        by_contra! g
        have db : tower n ≤ b-a := by omega
        have m := (Nat.add_le_add_left (Nat.mul_le_mul_left (tower n) db) a).trans bx
        rw [tower_succ] at u
        exact u.not_ge m
      have d : a + 2^(0+2^n+1) ≤ x := by
        rw [Nat.zero_add,pow_succ,Nat.mul_comm]
        exact hx
      have S' : Slide a (2^(0+2^(n+1))) := by rw [Nat.zero_add]; exact S
      have q := S'.below (b:=0) (k:=n) (dvd_zero _) (by simpa using ab)
        (by rw [Nat.zero_add]; exact sm) d (by rw [Nat.zero_add]; exact u) xt X
      rw [Nat.zero_add] at q
      exact (Nat.le_add_left _ _).trans q.le
    · exact square_at S ab lim u xt X
  · exact square_at S r hq ((Nat.add_le_add_right hp _).trans hy) yt Y

private theorem last_mark (Q : Chain a d n t) (pos : 0 < n) :
    ∃ y, y < t ∧ Triple a y t ∧ a + 2^(n-1) * (d-a) ≤ y := by
  cases Q with
  | nil => omega
  | snoc P u X => exact ⟨_,u,X,P.count⟩

/-- If the gap from a has already reached twice the column floor
at an intermediate point, every nonempty continuation ends at least
one tower level higher than the ordinary column count. -/
theorem factor_two (ab : a < b) (bc : b < c) (z : Triple a b c)
    (P : Chain b c n d) (Q : Chain b d (m+1) t)
    (big : a + 2 * tower n ≤ d) : tower (n+m+2) ≤ t := by
  cases Q with
  | @snoc _ x _ R xt X =>
    have X₀ := (double_chain z ab bc (P.append R)).count
    have Q : Chain b d (m+1) t := .snoc R xt X
    have Y₀ := (double_chain z ab bc (P.append Q)).count
    rw [←Nat.add_assoc] at Y₀
    have Y := suffix_double ab bc z P Q
    rw [←Nat.add_assoc] at Y
    have inc : 2^n < 2^(n+m+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨y,yt,Z,k⟩ := last_mark Y (by omega)
    refine two_last ab ?_ ?_ X₀ Y₀ xt yt X Z
    · have h := (suffix_double ab bc z P R).count
      refine le_trans (Nat.add_le_add_left ?_ a) h
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (show 2 * tower n ≤ d-a by omega))
      rw [Nat.mul_left_comm]
      unfold tower
      rw [←pow_add,Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (by omega))]
    · refine le_trans (Nat.add_le_add_left ?_ a) k
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (show 2 * tower n ≤ d-a by omega))
      unfold tower
      rw [←Nat.mul_assoc,←pow_succ,←pow_add]
      congr 1
      omega

/-- The column recurrence after a prescribed prefix, with the
intermediate address retained. -/
theorem suffix_column (ab : a < b) (bc : b < c) (z : Triple a b c)
    (P : QChain a b c n d) (Q : QChain a b d m e) :
    Chain b d (C2 (n+m) - C2 n) e := by
  induction Q with
  | nil =>
    rw [Nat.add_zero,Nat.sub_self]
    exact .nil (bc.trans_le (P.column z ab bc).lt.2)
  | @snoc m e y Q l q ih =>
    obtain ⟨N,f,yN,_,fa,fb,fe⟩ := q
    have col := double_chain z ab bc ((P.append Q).column z ab bc)
    have R := col.transport (N:=N) (f:=f) (l.trans yN) (by rw [fe]; exact yN)
    rw [fa,fb,fe] at R
    have inc : StrictMono C2 :=
      strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    have k : C2 n ≤ C2 (n+m) := inc.monotone (Nat.le_add_right ..)
    rw [←Nat.add_assoc,C2,Nat.add_comm (C2 (n+m)),Nat.add_sub_assoc k,Nat.add_comm]
    exact ih.append R

/-- A chain at the second address, split at the fourth and fifth.
These cuts would be lost by applying the numerical column estimate. -/
theorem seed_chains (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) :
    Triple a b c ∧ a < b ∧ b < c ∧
    Chain b c 1 d ∧ Chain b d 2 e ∧ Chain b e 2056 t := by
  have ord := h.sorted
  simp at ord
  have top : p < p+1 := Nat.lt_succ_self _
  obtain ⟨Z,_⟩ := gain_words h top
  obtain ⟨D,E,_⟩ := gain_level h top
  have P : QChain a b c 1 d := .snoc .nil (by omega) (D.quad (by omega))
  have Q : QChain a b d 1 e := .snoc .nil (by omega) (E.quad (by omega))
  obtain ⟨_,⟨f,sf,fc,fe⟩,_⟩ := gain_level_four h top
  have R := (P.append Q).shift (N:=p+1) (f:=f)
    (actN_fix (by omega)) (actN_fix (by omega)) (by omega) (by rw [fe]; omega)
  rw [fc,fe] at R
  have ab : a < b := by omega
  have bc : b < c := by omega
  exact ⟨Z,ab,bc,P.column Z ab bc,suffix_column ab bc Z P Q,
    suffix_column ab bc Z (P.append Q) R⟩

/-- Below the *next* tower floor the whole stem lies in a small
window relative to the first address. This includes noncanonical
and arbitrarily translated charts. -/
theorem small_six (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) (low : t < tower 2060) :
    b = a+1 ∧ a+2 ≤ c ∧ c < a+4 ∧ a+4 ≤ d ∧ d < a+8 ∧
    a+256 ≤ e ∧ e < a+512 := by
  obtain ⟨Z,ab,bc,P,Q,R⟩ := seed_chains h
  have C : c < a+4 := lt_of_not_ge fun k =>
    low.not_ge (factor_two (m:=2058) ab bc Z (.nil bc) (P.append (Q.append R)) k)
  have D : d < a+8 := lt_of_not_ge fun k =>
    low.not_ge (factor_two (m:=2057) ab bc Z P (Q.append R) k)
  have E : e < a+512 := lt_of_not_ge fun k =>
    low.not_ge (factor_two (m:=2055) ab bc Z (P.append Q) R k)
  clear low
  have g := RealizeTapeGaps.triple ab Z
  have d₀ : a + 4 * (b-a) ≤ d := (double_chain Z ab bc P).count
  have e₀ : a + 256 * (b-a) ≤ e := (double_chain Z ab bc (P.append Q)).count
  omega

private theorem split_chain (h : Chain a b m e) (k : n ≤ m) :
    ∃ d, Chain a b n d ∧ Chain a d (m-n) e := by
  induction h with
  | nil l =>
    obtain rfl := Nat.eq_zero_of_le_zero k
    exact ⟨_,.nil l,.nil l⟩
  | @snoc m x y P l T ih =>
    rcases k.eq_or_lt with rfl|k
    · rw [Nat.sub_self]
      exact ⟨_,.snoc P l T,.nil (P.lt.1.trans_le (P.lt.2.trans l.le))⟩
    · obtain ⟨d,S,R⟩ := ih (by omega)
      rw [Nat.succ_sub (by omega : n ≤ m)]
      exact ⟨d,S,.snoc R l T⟩

/-- Two consecutive squares from the same origin. A long chain
which ends below the next tower has to start on a block boundary. -/
theorem chain_alignment (h : Chain a b (2^(n+1)) t) (pos : 1 ≤ n)
    (low : t < tower (n+2)) : tower n ∣ a := by
  have big : 2 ≤ 2^n := Nat.pow_le_pow_right (n:=2) (by decide) pos
  obtain ⟨z,P,R⟩ := split_chain h (n:=2^n+2) (by rw [pow_succ]; omega)
  obtain ⟨x,B,C⟩ := split_chain P (n:=2^n) (by omega)
  rw [Nat.add_sub_cancel_left] at C
  have hx : a + tower n ≤ x :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt B.lt.1)) _).trans B.count
  let p := a / tower n * tower n
  let q := a / tower (n+1) * tower (n+1)
  have hp : p ≤ a := Nat.div_mul_le_self a _
  have hq : q ≤ a := Nat.div_mul_le_self a _
  have hi : a < p + tower n := Nat.lt_div_mul_add (Nat.two_pow_pos _)
  have hi' : a < q + tower (n+1) := Nat.lt_div_mul_add (Nat.two_pow_pos _)
  have hp' : tower n ∣ p := dvd_mul_left _ _
  have hq' : tower (n+1) ∣ q := dvd_mul_left _ _
  have qp : q ≤ p := by
    have qdiv : tower n ∣ q := (by rw [tower_succ]; exact dvd_mul_right _ _ :
      tower n ∣ tower (n+1)).trans hq'
    obtain ⟨i,eq⟩ := qdiv
    have l : i ≤ a / tower n := (Nat.le_div_iff_mul_le (show 0 < tower n from Nat.two_pow_pos _)).mpr
      (by rw [Nat.mul_comm,←eq]; exact hq)
    exact eq.le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ l)
  rcases hp.eq_or_lt with hp|hp
  · exact hp ▸ hp'
  cases C with
  | @snoc _ y _ C yz Y =>
    cases C with
    | snoc C xy X =>
      cases C
      have sq := square_block (Slide.divides hp') hp hi (by omega) xy X
      have sq' := square_at (Slide.divides hq') (qp.trans_lt hp) hi' (by omega) yz Y
      exact (low.not_ge (sq'.trans R.lt.2)).elim

/-- An origin on a block boundary cannot make even a small
overshoot for free. The first link already rounds beyond twice
the floor and every later link doubles that loss. -/
theorem rounded_chain (h : Chain a d m t) (pos : 0 < m)
    (S : Slide a (2^(2^n+1))) (high : a + tower n < d) :
    a + 2^m * (2 * tower n) ≤ t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨x,P,Q⟩ := split_chain h (n:=1) (by omega)
  rw [Nat.succ_sub_one] at Q
  have v : a + 2 * (2 * tower n) ≤ x := by
    rcases lt_or_ge d (a + 2 * tower n) with l|l
    · cases P with
      | snoc R dx T =>
        cases R
        have r : d < a + 2^(2^n+1) := by rw [pow_succ,Nat.mul_comm]; exact l
        have b := S.round high r dx T
        rw [pow_succ _ (2^n+1),pow_succ _ (2^n)] at b
        unfold tower
        omega
    · have := P.count
      rw [pow_one] at this
      omega
  rw [pow_succ,Nat.mul_assoc]
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega :
    2 * (2 * tower n) ≤ x-a)) _) Q.count

/-- A *strict* overshoot at an intermediate address costs one
whole tower level when at least two links remain. -/
theorem strict_cost (ab : a < b) (bc : b < c) (z : Triple a b c)
    (P : Chain b c n d) (Q : Chain b d (m+2) t)
    (big : a + tower n < d) : tower (n+m+3) ≤ t := by
  by_contra! low
  have long := double_chain z ab bc (P.append Q)
  rw [show n+(m+2) = n+m+1+1 by omega] at long
  have al := chain_alignment long (by omega) low
  have k : 2^n + 1 ≤ 2^(n+m+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have S : Slide a (2^(2^n+1)) := Slide.divides ((pow_dvd_pow 2 k).trans al)
  obtain ⟨x,B,C⟩ := split_chain Q (n:=1) (by omega)
  rw [show m+2-1 = m+1 by omega] at C
  have D := suffix_double ab bc z P B
  rw [pow_succ,Nat.mul_two,Nat.add_sub_cancel] at D
  have u := rounded_chain D (Nat.two_pow_pos _) S big
  have u' : a + 2 * tower (n+1) ≤ x := by
    rw [tower_succ,Nat.mul_left_comm 2]
    exact u
  have r := factor_two ab bc z (P.append B) C u'
  rw [show n+1+m+2 = n+m+3 by omega] at r
  exact low.not_ge r

/-- A sixth address below the next tower must have an exactly
translated copy of the least stem. The translation is a multiple of
the preceding huge tower, not an arbitrary additive constant. -/
theorem small_six_rigid (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) (low : t < tower 2060) :
    tower 2058 ∣ a ∧ b = a+1 ∧ c = a+2 ∧ d = a+4 ∧ e = a+256 := by
  obtain ⟨Z,ab,bc,P,Q,R⟩ := seed_chains h
  have L := double_chain Z ab bc (P.append (Q.append R))
  have align : tower 2058 ∣ a := by
    have l : 1+(2+2056) = 2058+1 := by decide
    rw [l] at L
    exact chain_alignment L (by decide) low
  refine ⟨align,?_⟩
  have C : c ≤ a+2 := le_of_not_gt fun k =>
    low.not_ge (strict_cost (m:=2057) ab bc Z (.nil bc) (P.append (Q.append R)) k)
  have D : d ≤ a+4 := le_of_not_gt fun k =>
    low.not_ge (strict_cost (m:=2056) ab bc Z P (Q.append R) k)
  have E : e ≤ a+256 := le_of_not_gt fun k =>
    low.not_ge (strict_cost (m:=2054) ab bc Z (P.append Q) R k)
  obtain ⟨bb,cc,_,dd,_,ee,_⟩ := small_six h low
  exact ⟨bb,cc.antisymm C |>.symm,dd.antisymm D |>.symm,ee.antisymm E |>.symm⟩

/-- Strict improvement of the full-band crossing estimate whenever
the first image exceeds 256. No admitted chart, totality or large
cardinal premise is needed. -/
theorem overshoot (l : 2 ≤ i) (k : i < 256) (lo : 256 < e) (h : Triple i e t) :
    tower 2060 ≤ t := by
  have T := back_two l k lo.le h
  have A := RoadStem256.triple_two_four.raise (by decide) (by decide) lo.le
  obtain ⟨Z,ab,bc,P⟩ := stem_quads (stem_base_iff.mpr ⟨by decide,A⟩)
  have et : e < t := by have := RealizeTapeGaps.triple (k.trans lo) h; omega
  obtain ⟨f,sf,fc,fe⟩ := (triple_iff (N:=t+1) (by omega) (by omega) (by omega)).mp T
  have Q := P.shift (N:=t+1) (f:=f) (actN_fix (by omega)) (actN_fix (by omega))
    (by omega) (by rw [fe]; omega)
  rw [fc,fe] at Q
  have R : Chain 1 e 2056 t := suffix_column ab bc Z P Q
  exact strict_cost (m:=2054) ab bc Z (P.column Z ab bc) R lo

/-- Every cut at least two links short of the target is fixed
whenever the target lies below the next tower. -/
theorem forced_cut (ab : a < b) (bc : b < c) (z : Triple a b c)
    (P : Chain b c n d) (Q : Chain b d (m+2) t)
    (low : t < tower (n+m+3)) : d = a + tower n := by
  have h := (double_chain z ab bc P).count
  have lo : a + tower n ≤ d := (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt ab)) _).trans h
  exact (le_of_not_gt (fun l => low.not_ge (strict_cost ab bc z P Q l))).antisymm lo

/-- A small crossing at origin 2 forces the exact intervening
images of 4 and 16. These use two different cuts of the same chain. -/
theorem intermediate {N : ℕ} {f : LTerm}
    (sf : sigN N f = 2) (fc : actN N f 2 = 256) (fe : actN N f 256 = t)
    (cap : t < N) (low : t < tower 2060) :
    actN N f 4 = tower 11 ∧ actN N f 16 = tower 19 := by
  have xN : actN N f 4 < N := (actN_mono _ _ (by decide : 4 ≤ 256)).trans_lt (fe.trans_lt cap)
  have cN : 256 < N := fc.symm.trans_lt
    ((actN_mono _ _ (by decide : 2 ≤ 4)).trans_lt xN)
  have cx : 256 < actN N f 4 := fc.symm.trans_lt (actN_strict_active (by decide) (fc.trans_lt cN))
  have xt := (actN_strict_active (by decide : 4 < 256) xN).trans_eq fe
  obtain ⟨Z,P,M,g,gN,sg,ga,gb,gd⟩ := base_quads RoadStem256.triple_two_four
  obtain ⟨sj,ja,jb,jc,_⟩ := generator_small (show 9 ≤ N by omega)
  have fa : actN N f 0 = 0 := actN_fix (by rw [sf]; decide)
  have fb : actN N f 1 = 1 := actN_fix (by rw [sf]; decide)
  have D : QuadAt N 0 1 2 4 := ⟨_,sj,ja,jb,jc⟩
  have E : Quad 0 1 4 256 := ⟨M,g,gN,sg,ga,gb,gd⟩
  have Q : QChain 0 1 2 3 (actN N f 4) := .snoc P cx
    ((D.push fa fb fc rfl).quad xN)
  have R : QChain 0 1 (actN N f 4) 1 t := .snoc .nil xt
    (((E.level cN).push fa fb rfl fe).quad cap)
  have L : Chain 1 2 11 (actN N f 4) := Q.column Z (by decide) (by decide)
  have K : Chain 1 (actN N f 4) 2048 t := suffix_column (by decide) (by decide) Z Q R
  constructor
  · have h := forced_cut (m:=2046) (by decide) (by decide) Z L K low
    rw [Nat.zero_add] at h
    exact h
  obtain ⟨_,w0,w1,w2,w4⟩ := GeminiMixedSeedUpperJ13J14.orbit13_of_ge (N:=N) cN
  let W := LTerm.dot f (RoadStem256.W 13)
  have W0 : actN N W 0 = 1 := by
    have l := actN_app N f (RoadStem256.W 13) 0
    rwa [fa,w0,fb] at l
  have W1 : actN N W 1 = actN N f 4 := by
    have l := actN_app N f (RoadStem256.W 13) 1
    rwa [fb,w1] at l
  have W256 : actN N W 256 = actN N f 16 := by
    have l := actN_app N f (RoadStem256.W 13) 2
    rwa [fc,w2] at l
  have Wx : actN N W (actN N f 4) = t := by
    have l := actN_app N f (RoadStem256.W 13) 4
    rwa [w4,fe] at l
  have G : QChain 0 1 256 1 (actN N f 4) :=
    .snoc .nil cx ((D.push fa fb fc rfl).quad xN)
  have L₀ : Chain 1 2 3 256 := P.column Z (by decide) (by decide)
  have L₁ : Chain 1 256 8 (actN N f 4) := suffix_column (by decide) (by decide) Z P G
  have B : Chain 0 1 8 256 := double_chain Z (by decide) (by decide) L₀
  have C : Chain 0 256 2040 (actN N f 4) := suffix_double (by decide) (by decide) Z L₀ L₁
  have V := B.transport (f:=W) cN (by rw [W256]; exact
    (actN_mono N f (by decide : 16 ≤ 256)).trans_lt (fe.trans_lt cap))
  have U := C.transport (f:=W) xN (by rw [Wx]; exact cap)
  rw [W0,W1,W256] at V
  rw [W0,W256,Wx] at U
  have h := forced_cut (m:=2038) (by decide) (by decide) Z (L.append V) U low
  rw [Nat.zero_add,show 11+8=19 by decide] at h
  exact h

/-- A cheap crossing anywhere in the full band supplies two
further triples with *specified* origins and middle addresses. -/
theorem forced_images (l : 2 ≤ i) (k : i < 256) (lo : 256 ≤ e)
    (h : Triple i e t) (low : t < tower 2060) :
    e = 256 ∧ Triple 256 (tower 11) t ∧ Triple (tower 11) (tower 19) t := by
  have eq : e = 256 := ((le_of_not_gt fun b => low.not_ge (overshoot l k b h))).antisymm lo
  subst e
  have T := back_two l k le_rfl h
  have et : 256 < t := by have := RealizeTapeGaps.triple k h; omega
  have cN : 256 < t+1 := by omega
  obtain ⟨f,sf,fc,fe⟩ := (triple_iff (N:=t+1) (by omega) cN (by omega)).mp T
  obtain ⟨x,y⟩ := intermediate sf fc fe (Nat.lt_succ_self _) low
  have U := RoadStem256.triple_two_four.transport (f:=f) (by decide) (by decide) cN
    (by rw [fe]; omega)
  have V := GeminiMixedReturnsFourLtTower.triple_four_sixteen_256.transport (f:=f)
    (by decide) (by decide) cN (by rw [fe]; omega)
  rw [fc,x,fe] at U
  rw [x,y,fe] at V
  exact ⟨rfl,U,V⟩

/-- All competing sixth addresses below the new tower are covered
by the original threshold or by translations of the canonical stem.
The first five *relative* places need no further search here. -/
theorem low_step_iff (H : Leveled) (g : Greedy v w x y z) (low : v ≤ tower 2060) :
    Step seed [0,1,2,4,256,v,w,x,y,z] 5 ↔
    ∀ a t, 0 < a → tower 2058 ∣ a →
      Project seed [a,a+1,a+2,a+4,a+256,t] → v ≤ t := by
  constructor
  · intro h _ _ _ _ P
    exact step_prefix H g h P
  · intro h m hm _ _
    have len : m.length = 10 := hm.length
    rcases m with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
    change v ≤ t
    by_contra! lt
    obtain ⟨al,rfl,rfl,rfl,rfl⟩ := small_six_rigid hm (lt.trans_le low)
    rcases Nat.eq_zero_or_pos a with rfl|pos
    · exact lt.not_ge (g.six_le t (four_origins hm 4 (by decide)))
    · exact lt.not_ge (h a t pos al (restrict hm ⟨[s,r,u,p],rfl⟩))

private theorem adjacent_sum (n : ℕ) : tower n + tower (n+1) ≤ tower (n+2) := by
  have sq : 2 * tower (n+1) ≤ tower (n+2) := by
    rw [tower_succ (n+1)]
    exact Nat.mul_le_mul_right _ (returns_tower _).lt
  have a : tower n ≤ tower (n+1) := by
    rw [tower_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

/-- A sufficient upper bound on the greedy value. A nonzero
translation would already consume the extra summand. -/
theorem step_of_near (g : Greedy v w x y z) (near : v ≤ tower 2058 + tower 2059) :
    Step seed [0,1,2,4,256,v,w,x,y,z] 5 := by
  intro m hm _ _
  have len : m.length = 10 := hm.length
  rcases m with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  change v ≤ t
  by_contra! lt
  have bound := adjacent_sum 2058
  rw [show 2058+1=2059 by decide,show 2058+2=2060 by decide] at bound
  have low := lt.trans_le (near.trans bound)
  obtain ⟨al,rfl,rfl,rfl,rfl⟩ := small_six_rigid hm low
  rcases Nat.eq_zero_or_pos a with rfl|pos
  · exact lt.not_ge (g.six_le t (four_origins hm 4 (by decide)))
  · have floor := (gain_columns hm).2.2.2.2.1
    rw [show (2:ℕ)^2 = 4 by decide,C2_four] at floor
    exact lt.not_ge (near.trans ((Nat.add_le_add_right (Nat.le_of_dvd pos al) _).trans floor))

private theorem return_exact (R : Returns t i) (l : 0 < i) (k : i < 256)
    (big : 8 < n) (floor : tower n ≤ t) (low : t < tower (n+1)) :
    t = tower n := by
  have hi : 256 < tower n := RealizeTapePointwise.pow_lt
    (i:=8) (j:=2^n) (big.trans Nat.lt_two_pow_self)
  refine (le_of_not_gt fun b => low.not_ge ?_).antisymm floor
  rw [tower_succ]
  exact R.no_square_cross (n:=2^n) (returns_tower n) l (k.trans hi) b

/-- A return crossing 256 from the band must visit exactly 256,
and the endpoint itself must be the smaller tower. -/
theorem return_cut (R : Returns t i) (l : 4 ≤ i) (k : i < 256)
    (high : 256 < t) (low : t < tower 2060) :
    t = tower 2059 ∧ Triple 4 256 t ∧ Returns t 256 := by
  have cut : Triple 4 256 t ∧ Returns t 256 := by
    induction R with
    | @last c => omega
    | @step c x y b T U ih =>
      rcases lt_or_ge x 256 with d|d
      · exact ih (l.trans b.le) d high low
      have e := (le_of_not_gt fun a => low.not_ge (overshoot (le_trans (by decide) l) k a T)).antisymm d
      subst x
      exact ⟨back_four l k le_rfl T,U⟩
  have floor : tower 2059 ≤ t :=
    GeminiMixedReturnsFourLtTower.returns_ge_four_below_256_far l k high R
  exact ⟨return_exact (n:=2059) R (lt_of_lt_of_le (by decide) l) k (by decide) floor low,cut⟩

theorem return_four_iff (high : 256 < t) (low : t < tower 2060) :
    Returns t 4 ↔ t = tower 2059 ∧ Triple 4 256 t ∧ Returns t 256 :=
  ⟨fun R => return_cut R le_rfl (by decide) high low,
    fun h => .step (by decide) h.2.1 h.2.2⟩

/-- One return from anywhere in the band would suffice for the
sixth-place test. Existence of this return remains open. -/
theorem step_of_return (g : Greedy v w x y z)
    (R : Returns t i) (l : 4 ≤ i) (k : i < 256) (high : 256 < t) (low : t < tower 2060) :
    Step seed [0,1,2,4,256,v,w,x,y,z] 5 := by
  have A := return_cut R l k high low
  exact step_of_near g (((g.six_le t A.2.1).trans_eq A.1).trans (Nat.le_add_left ..))

end LogicUnity.CrossRepo.CodexMinimaCrossing

#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.stem_rigid
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.crossing_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.normalize_strict
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.back_four
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.replace_three
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.step_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.factor_two
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.chain_alignment
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.strict_cost
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.small_six_rigid
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.overshoot
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.intermediate
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.low_step_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.step_of_near
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.forced_images
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.return_four_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaCrossing.step_of_return
