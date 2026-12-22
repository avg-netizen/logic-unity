import LogicUnity.CrossRepo.RoadMixedMinimaParser

/-!
# Anchor 2: every triple from 2 through a middle at least 4 ends at or above 256

The least end τ of a triple from 2 through 4 satisfies 256 ≤ τ (`triple_256`). Here the same
two squarings bound every triple from 2 through a larger middle: its end is strictly above 256.
They also bound the fifth address of every chart of the stem whose second address is below 4.

The upper side: the chart of the stem built from the eighth left power ends at most at the image
of 2 under the seventh left power. If that image is 256, as Dougherty's tables give, then τ = 256
and the base-point form of the residual holds.
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open AppDyadicCritical (Leveled sig sig_zero dyadic shiftWord)
open BOPath.Above.Product (stem Form Upper Linked)

variable {a b c d e t z N : ℕ}

/-- A triple from 2 through a middle above 4 ends strictly above 256. -/
theorem two_wide (hz : 5 ≤ z) (h : Triple 2 z t) : 256 < t := by
  have lt : 2*z ≤ 2+t := RealizeTapeGaps.triple (by omega : 2 < z) h
  let N := t+9
  have tN : t < N := by omega
  obtain ⟨v,s,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) tN).mp h
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (show 9 ≤ N by omega)
  have f₀ : actN N v 0 = 0 := actN_fix (by rw [s]; decide)
  have f₁ : actN N v 1 = 1 := actN_fix (by rw [s]; decide)
  let F := LTerm.dot v .gen
  have F₀ : actN N F 0 = 1 := by have i := actN_app N v .gen 0; rwa [f₀,g₀,f₁] at i
  have F₁ : actN N F 1 = z := by have i := actN_app N v .gen 1; rwa [f₁,g₁,v₀] at i
  have Fz : actN N F z = actN N v 4 := by have i := actN_app N v .gen 2; rwa [v₀,g₂] at i
  have Fs : sigN N F = 0 := by change sigN N (.dot v .gen) = 0; rw [sigN_app,c,f₀]
  -- v is strictly increasing above its critical index 2
  have v4 : actN N v 4 < t := by
    have := actN_strict_active (N:=N) (a:=v) (show 4 < z by omega)
      (lt_of_le_of_lt (actN_mono N v (show 4 ≤ z by omega)) (v₁.trans_lt tN))
    omega
  let G := LTerm.dot F .gen
  have Gs : sigN N G = 1 := by change sigN N (.dot F .gen) = 1; rw [sigN_app,c,F₀]
  have G₀ : actN N G 0 = 0 := actN_fix (by rw [Gs]; decide)
  have Gz : actN N G z = actN N F 2 := by have i := actN_app N F .gen 1; rwa [F₁,g₁] at i
  have G2 : actN N G (actN N F 2) = actN N F 4 := by
    have i := actN_app N F .gen 2; rwa [g₂] at i
  have F4 : actN N F 4 ≤ actN N v 4 := (actN_mono N F (show 4 ≤ z by omega)).trans_eq Fz
  have F2 : actN N F 2 ≤ actN N F 4 := actN_mono N F (by decide)
  have G4 : actN N G 4 ≤ actN N F 2 := (actN_mono N G (show 4 ≤ z by omega)).trans_eq Gz
  -- first squaring bounds F 2, which bounds the second
  have b4 : actN N G 4 < N := by omega
  have q₁ := Slide.square (p:=0) (n:=2) (N:=N) (Slide.zero _) returns_four G
    (by rw [Gs]; decide) (by rw [G₀]; decide) (by rw [Nat.zero_add]; exact b4)
  rw [Nat.zero_add] at q₁
  change 0 + 4*4 ≤ actN N G 4 at q₁
  have m : actN N G 16 ≤ actN N F 4 :=
    (actN_mono N G (show 16 ≤ actN N F 2 by omega)).trans_eq G2
  have q₂ := Slide.square (p:=0) (n:=4) (N:=N) (Slide.zero _) (returns_sixteen Four.jump) G
    (by rw [Gs]; decide) (by rw [G₀]; decide) (by rw [Nat.zero_add]; change actN N G 16 < N; omega)
  rw [Nat.zero_add] at q₂
  change 0 + 16*16 ≤ actN N G 16 at q₂
  omega

/-- Every triple from 2 through a middle at least 4 ends at or above 256. -/
theorem two_ge (hz : 4 ≤ z) (h : Triple 2 z t) : 256 ≤ t := by
  rcases hz.eq_or_lt with rfl|lt
  · exact triple_256 h
  · exact (two_wide lt h).le

/-- Base-point form of the residual with 256 in place of τ. -/
theorem base_ge (h : Admitted stem [0,1,2,z,t]) : 256 ≤ t := by
  obtain ⟨hz,tr⟩ := stem_base_iff.mp h
  exact two_ge hz tr

/-- Every chart of the stem whose second address is below 4 has fifth address at least 256. -/
theorem chart_small (h : Admitted stem [a,b,c,d,e]) (hb : b < 4) : 256 ≤ e := by
  let N := e+1
  have eN : e < N := Nat.lt_succ_self e
  obtain ⟨ab,bc,cd,de,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h eN
  have d4 : 4 ≤ d := (stem_lower h).2.2.1
  -- v = w·u : c ↦ d ↦ e
  let v := LTerm.dot w u
  have vs : sigN N v = c := by change sigN N (.dot w u) = c; rw [sigN_app,su,w₀]
  have vc : actN N v c = d := by have i := actN_app N w u a; rwa [w₀,u₀,w₁] at i
  have vd : actN N v d = e := by have i := actN_app N w u b; rwa [w₁,u₁,w₂] at i
  have va : actN N v a = a := actN_fix (by rw [vs]; omega)
  have vb : actN N v b = b := actN_fix (by rw [vs]; omega)
  -- F = v·u : a ↦ b ↦ d ↦ e
  let F := LTerm.dot v u
  have Fs : sigN N F = a := by change sigN N (.dot v u) = a; rw [sigN_app,su,va]
  have Fa : actN N F a = b := by have i := actN_app N v u a; rwa [va,u₀,vb] at i
  have Fb : actN N F b = d := by have i := actN_app N v u b; rwa [vb,u₁,vc] at i
  have Fd : actN N F d = e := by have i := actN_app N v u c; rwa [vc,u₂,vd] at i
  -- G = F·u : b ↦ d ↦ F c ↦ e, fixing everything below b
  let G := LTerm.dot F u
  have Gs : sigN N G = b := by change sigN N (.dot F u) = b; rw [sigN_app,su,Fa]
  have Gb : actN N G b = d := by have i := actN_app N F u a; rwa [Fa,u₀,Fb] at i
  have Gd : actN N G d = actN N F c := by have i := actN_app N F u b; rwa [Fb,u₁] at i
  have Ge : actN N G (actN N F c) = e := by have i := actN_app N F u c; rwa [u₂,Fd] at i
  have G₀ : actN N G 0 = 0 := actN_fix (by rw [Gs]; omega)
  have Fc : actN N F c ≤ e := (actN_mono N F cd.le).trans_eq Fd
  have b4 : actN N G 4 < N := by
    have := (actN_mono N G d4).trans_eq Gd
    omega
  have q₁ := Slide.square (p:=0) (n:=2) (N:=N) (Slide.zero _) returns_four G
    (by rw [Gs]; change b < 0 + 4; omega) (by rw [G₀]; decide) (by rw [Nat.zero_add]; exact b4)
  rw [Nat.zero_add] at q₁
  change 0 + 4*4 ≤ actN N G 4 at q₁
  have F16 : 16 ≤ actN N F c := by
    have := (actN_mono N G d4).trans_eq Gd
    omega
  have m : actN N G 16 ≤ e := (actN_mono N G F16).trans_eq Ge
  have q₂ := Slide.square (p:=0) (n:=4) (N:=N) (Slide.zero _) (returns_sixteen Four.jump) G
    (by rw [Gs]; change b < 0 + 16; omega) (by rw [G₀]; decide)
    (by rw [Nat.zero_add]; change actN N G 16 < N; omega)
  rw [Nat.zero_add] at q₂
  change 0 + 16*16 ≤ actN N G 16 at q₂
  omega

/-- Every chart of the stem with second address below 16 and fourth address at least 15 has
fifth address at least 256. -/
theorem chart_mid (h : Admitted stem [a,b,c,d,e]) (hb : b < 16) (hd : 15 ≤ d) : 256 ≤ e := by
  let N := e+1
  have eN : e < N := Nat.lt_succ_self e
  obtain ⟨ab,bc,cd,de,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h eN
  let v := LTerm.dot w u
  have vs : sigN N v = c := by change sigN N (.dot w u) = c; rw [sigN_app,su,w₀]
  have vc : actN N v c = d := by have i := actN_app N w u a; rwa [w₀,u₀,w₁] at i
  have vd : actN N v d = e := by have i := actN_app N w u b; rwa [w₁,u₁,w₂] at i
  have va : actN N v a = a := actN_fix (by rw [vs]; omega)
  have vb : actN N v b = b := actN_fix (by rw [vs]; omega)
  let F := LTerm.dot v u
  have Fa : actN N F a = b := by have i := actN_app N v u a; rwa [va,u₀,vb] at i
  have Fb : actN N F b = d := by have i := actN_app N v u b; rwa [vb,u₁,vc] at i
  have Fd : actN N F d = e := by have i := actN_app N v u c; rwa [vc,u₂,vd] at i
  let G := LTerm.dot F u
  have Gs : sigN N G = b := by change sigN N (.dot F u) = b; rw [sigN_app,su,Fa]
  have Gb : actN N G b = d := by have i := actN_app N F u a; rwa [Fa,u₀,Fb] at i
  have Gd : actN N G d = actN N F c := by have i := actN_app N F u b; rwa [Fb,u₁] at i
  have Ge : actN N G (actN N F c) = e := by have i := actN_app N F u c; rwa [u₂,Fd] at i
  have G₀ : actN N G 0 = 0 := actN_fix (by rw [Gs]; omega)
  have Fc : actN N F c ≤ e := (actN_mono N F cd.le).trans_eq Fd
  -- G is strictly increasing above b, so F c = G d > G b = d ≥ 15
  have up : d < actN N F c := by
    have := actN_strict_active (N:=N) (a:=G) (show b < d by omega) (by rw [Gb]; omega)
    rwa [Gb,Gd] at this
  have m : actN N G 16 ≤ e := (actN_mono N G (show 16 ≤ actN N F c by omega)).trans_eq Ge
  have q₂ := Slide.square (p:=0) (n:=4) (N:=N) (Slide.zero _) (returns_sixteen Four.jump) G
    (by rw [Gs]; change b < 0 + 16; omega) (by rw [G₀]; decide)
    (by rw [Nat.zero_add]; change actN N G 16 < N; omega)
  rw [Nat.zero_add] at q₂
  change 0 + 16*16 ≤ actN N G 16 at q₂
  omega

/-- The same in any block of 16 starting at a multiple p of 16: if the second address lies in the
block, the fourth address is at least p+15, and the second address is not the block start or the
fourth address stays in the block, then the fifth address is at least p+256. -/
theorem chart_block {p : ℕ} (h : Admitted stem [a,b,c,d,e]) (hp : 16 ∣ p) (lo : p ≤ b)
    (hb : b < p+16) (hd : p+15 ≤ d) (side : p < b ∨ d < p+16) : p+256 ≤ e := by
  let N := e+1
  have eN : e < N := Nat.lt_succ_self e
  obtain ⟨ab,bc,cd,de,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h eN
  let v := LTerm.dot w u
  have vs : sigN N v = c := by change sigN N (.dot w u) = c; rw [sigN_app,su,w₀]
  have vc : actN N v c = d := by have i := actN_app N w u a; rwa [w₀,u₀,w₁] at i
  have vd : actN N v d = e := by have i := actN_app N w u b; rwa [w₁,u₁,w₂] at i
  have va : actN N v a = a := actN_fix (by rw [vs]; omega)
  have vb : actN N v b = b := actN_fix (by rw [vs]; omega)
  let F := LTerm.dot v u
  have Fa : actN N F a = b := by have i := actN_app N v u a; rwa [va,u₀,vb] at i
  have Fb : actN N F b = d := by have i := actN_app N v u b; rwa [vb,u₁,vc] at i
  have Fd : actN N F d = e := by have i := actN_app N v u c; rwa [vc,u₂,vd] at i
  let G := LTerm.dot F u
  have Gs : sigN N G = b := by change sigN N (.dot F u) = b; rw [sigN_app,su,Fa]
  have Gb : actN N G b = d := by have i := actN_app N F u a; rwa [Fa,u₀,Fb] at i
  have Gd : actN N G d = actN N F c := by have i := actN_app N F u b; rwa [Fb,u₁] at i
  have Ge : actN N G (actN N F c) = e := by have i := actN_app N F u c; rwa [u₂,Fd] at i
  have Fc : actN N F c ≤ e := (actN_mono N F cd.le).trans_eq Fd
  have up : d < actN N F c := by
    have := actN_strict_active (N:=N) (a:=G) (show b < d by omega) (by rw [Gb]; omega)
    rwa [Gb,Gd] at this
  have Gp : actN N G p < p+16 := by
    rcases lo.lt_or_eq with s|s
    · rw [actN_fix (by rw [Gs]; exact s)]; omega
    · subst s
      rw [Gb]; omega
  have m : actN N G (p+16) ≤ e := (actN_mono N G (show p+16 ≤ actN N F c by omega)).trans_eq Ge
  have q := Slide.square (p:=p) (n:=4) (N:=N) (Slide.divides hp) (returns_sixteen Four.jump) G
    (by rw [Gs]; change b < p + 16; omega) Gp (by change actN N G (p+16) < N; omega)
  have q' : p + 256 ≤ actN N G (p+16) := q
  exact q'.trans m

/-! ## The upper side -/

private theorem next' {x y z : ℕ} (k : ℕ)
    (u : actN N (shiftWord k) x = y) (v : actN N .gen x = z) :
    actN N (shiftWord (k+1)) y = actN N (shiftWord k) z := by
  rw [←u,shiftWord,actN_app,v]

/-- The chart of the stem from the eighth left power: its fifth address is the image of 4 under
the eighth left power, and that is at most the image of 2 under the seventh left power. -/
theorem eighth_chart (h : evalL N (uL 4) ≠ 2^N) :
    Admitted stem [0,1,2,4,actN N (shiftWord 7) 4] ∧
      actN N (shiftWord 7) 4 ≤ actN N (shiftWord 6) 2 := by
  have b : 9 ≤ N := by
    by_contra! a
    have l := (sigN_zero _ le_rfl).mp RealizeOrbitSeparation.fourth_hidden
    exact h ((sigN_zero _ le_rfl).mpr (by rw [sigN_project a.le];omega))
  have e := (finite_generator_rail h).1 4 le_rfl
  obtain ⟨s,g₃,lt⟩ := eighth h
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small b
  -- the bound by the seventh left power
  have m := pair_actions (by decide : 0 < 3) (by omega : 3 < N)
  change sigN N (shiftWord 6) = 0 ∧ actN N (shiftWord 6) 0 = 3 at m
  have y : 4 ≤ actN N (shiftWord 6) 1 := by
    have := actN_strict_active (a:=shiftWord 6) (by decide : 0 < 1) (m.2.trans_lt (by omega))
    omega
  have sv := next' 6 (rfl : actN N (shiftWord 6) 1 = _) g₁
  have bound : actN N (shiftWord 7) 4 ≤ actN N (shiftWord 6) 2 :=
    (actN_mono N _ y).trans_eq sv
  -- the chart
  obtain ⟨f,hf⟩ := Slide.pow 1 N (by change 2 + 2 < N; omega)
  have h₀ : actN N f 0 = 2 := hf 0 (by decide)
  have h₁ : actN N f 1 = 3 := hf 1 (by decide)
  have h₂ : actN N f 2 = 4 := hf 2 (by decide)
  have x₀ : actN N (shiftWord 7) 0 = 0 := actN_fix (by rw [s]; decide)
  have x₁ : actN N (shiftWord 7) 1 = 1 := actN_fix (by rw [s]; decide)
  have x₂ : actN N (shiftWord 7) 2 = 2 := actN_fix (by rw [s]; decide)
  have w₀ := actN_app N (shiftWord 7) f 0
  have w₁ := actN_app N (shiftWord 7) f 1
  have w₂ := actN_app N (shiftWord 7) f 2
  rw [x₀,h₀,x₂] at w₀
  rw [x₁,h₁,g₃] at w₁
  rw [x₂,h₂] at w₂
  have up := actN_strict_active (a:=shiftWord 7) (by decide : 3 < 4) (g₃.trans_lt (by omega))
  rw [g₃] at up
  exact ⟨stem_of_word b (lt.trans e) up w₀ w₁ w₂,bound⟩

/-- If the seventh left power sends 2 to at most 256 at a level where the fourth generator
iterate is visible, then τ = 256: a triple from 2 through 4 ends at 256 and none ends lower. -/
theorem tau_of_seventh (h : evalL N (uL 4) ≠ 2^N) (s : actN N (shiftWord 6) 2 ≤ 256) :
    Triple 2 4 256 ∧ ∀ t, Triple 2 4 t → 256 ≤ t := by
  obtain ⟨c,l⟩ := eighth_chart h
  have tr := stem_triple c
  have ge := triple_256 tr
  have eq : actN N (shiftWord 7) 4 = 256 := by omega
  rw [eq] at tr
  exact ⟨tr,fun _ => triple_256⟩

/-- The stem has the least chart [0,1,2,4,256] as soon as a triple from 2 through 4 ends at 256
and no chart of the stem has fifth address below 256. No hypothesis on the tables. -/
theorem least_of_256 (h : Triple 2 4 256)
    (m : ∀ ys, Admitted stem ys → 256 ≤ RealizeTapeRecognition.read ys 4) :
    Least stem [0,1,2,4,256] := by
  refine ⟨stem_iff_triple.mpr h,fun ys y => ?_⟩
  have len : ys.length = 5 := y.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  obtain ⟨hb,hc,hd,_⟩ := stem_lower y
  have := m _ y
  exact .cons (Nat.zero_le _) (.cons hb (.cons hc (.cons hd (.cons this .nil))))

/-- What is left of Residual 1 once τ = 256: with p the multiple of 16 at or below the second
address b, only charts with 4 ≤ b < 256 whose fourth address d stays below p+15, or whose b is
the block start p and whose d leaves the block, are not covered by `chart_small` and
`chart_block`. -/
theorem residual_of_256 (h : Triple 2 4 256)
    (r : ∀ a b c d e, Admitted stem [a,b,c,d,e] → 4 ≤ b → b < 256 →
      (d < 16*(b/16)+15 ∨ (b = 16*(b/16) ∧ 16*(b/16)+16 ≤ d)) → 256 ≤ e) :
    Least stem [0,1,2,4,256] := by
  refine least_of_256 h fun ys y => ?_
  have len : ys.length = 5 := y.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  change 256 ≤ e
  have o := y.sorted
  simp at o
  rcases lt_or_ge b 4 with b4|b4
  · exact chart_small y b4
  rcases le_or_gt 256 b with b2|b2
  · omega
  by_cases left : d < 16*(b/16)+15 ∨ (b = 16*(b/16) ∧ 16*(b/16)+16 ≤ d)
  · exact r a b c d e y b4 b2 left
  push Not at left
  have k := chart_block (p:=16*(b/16)) y (dvd_mul_right 16 _) (Nat.mul_div_le b 16)
    (by omega) left.1 (by omega)
  omega

end LogicUnity.CrossRepo.RoadMixedMinima

#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_mid
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_block
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.eighth_chart
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.tau_of_seventh
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.least_of_256
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.residual_of_256
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.two_wide
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.two_ge
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.base_ge
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_small
