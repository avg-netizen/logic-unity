import LogicUnity.CrossRepo.RoadMixedMinimaAnchor
import LogicUnity.CrossRepo.RealizeTapePointwiseDiagonal

/-!
# Every chart of the stem ends at 256 or above

Every admitted chart [a,b,c,d,e] of the stem has e ≥ 256 (`chart_all`), with no hypothesis on the
tables. Together with a triple from 2 through 4 ending at 256 this gives the least chart
[0,1,2,4,256] of the stem (`stem_least`).

The chart carries five words with orbits ending at e: F = v·u (a ↦ b ↦ d ↦ e), G = F·u
(b ↦ d ↦ x ↦ e), v = w·u (c ↦ d ↦ e), F·F (b ↦ d ↦ e) and G·G (d ↦ x ↦ e). A word whose critical
index is not a multiple of 16 fixes the start P of its block of 16, so `Slide.square` with the
return chain at 16 bounds its image of P+16 by P+256 (`sq16`). If the critical index is not a
multiple of 4, a first square in its block of 4 moves the orbit past the block of 16 (`sq4`).
The gap bounds of the rows and one parity argument settle the charts with an address off the
multiples of 16 (`chart_ge`). When all four first addresses are multiples of 16 and e < 256, the
gaps force b = a+16, c = a+32, d ≥ a+64; the triple a ↦ a+16 ↦ a+32 forces 32 ∣ a
(`diagonal_iff`), and the alignment law `Triple.aligned` on b ↦ d ↦ x then asks 64 ∣ b, which
fails (`sixteen_absent`).
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open BOPath.Above.Product (stem)
open AppDyadicCritical (shiftWord)

variable {a b c d e s w N : ℕ} {f : LTerm}

/-- One square in the block of 16 of a critical index that is not a multiple of 16. -/
theorem sq16 (fs : sigN N f = s) (hs : s % 16 ≠ 0) (hw : 16*(s/16)+16 ≤ w)
    (fw : actN N f w ≤ e) (eN : e < N) : 16*(s/16) + 256 ≤ e := by
  have Pd : 2^4 ∣ 16*(s/16) := ⟨s/16, rfl⟩
  have fP : actN N f (16*(s/16)) = 16*(s/16) := actN_fix (by rw [fs]; omega)
  have m : actN N f (16*(s/16)+16) ≤ e := (actN_mono N f hw).trans fw
  have q := Slide.square (p:=16*(s/16)) (n:=4) (N:=N) (Slide.divides Pd)
    (returns_sixteen Four.jump) f (by rw [fs]; change s < 16*(s/16) + 16; omega)
    (by rw [fP]; change 16*(s/16) < 16*(s/16) + 16; omega)
    (by change actN N f (16*(s/16)+16) < N; omega)
  have q' : 16*(s/16) + 256 ≤ actN N f (16*(s/16)+16) := q
  exact q'.trans m

/-- Two squares along a three-step orbit whose critical index is not a multiple of 4 and whose
first image leaves the block of 4. -/
theorem sq4 {y z : ℕ} (fs : sigN N f = s) (hs : s % 4 ≠ 0) (f₀ : actN N f s = w)
    (f₁ : actN N f w = y) (f₂ : actN N f y = z) (hw : 4*(s/4)+4 ≤ w) (zN : z < N) :
    16*(s/16) + 256 ≤ z := by
  have Rd : 2^2 ∣ 4*(s/4) := ⟨s/4, rfl⟩
  have fR : actN N f (4*(s/4)) = 4*(s/4) := actN_fix (by rw [fs]; omega)
  have yz : y ≤ z := by
    have := actN_mono N f (show w ≤ y by
      have := actN_mono N f (show s ≤ w by omega); omega)
    omega
  have m : actN N f (4*(s/4)+4) ≤ y := (actN_mono N f hw).trans_eq f₁
  have q := Slide.square (p:=4*(s/4)) (n:=2) (N:=N) (Slide.divides Rd)
    returns_four f (by rw [fs]; change s < 4*(s/4) + 4; omega)
    (by rw [fR]; change 4*(s/4) < 4*(s/4) + 4; omega)
    (by change actN N f (4*(s/4)+4) < N; omega)
  have q' : 4*(s/4) + 16 ≤ actN N f (4*(s/4)+4) := q
  exact sq16 fs (by omega) (show 16*(s/16)+16 ≤ y by omega) f₂.le zN

/-- Every admitted chart of the stem whose first four addresses are not all multiples of 16
has fifth address at least 256. -/
theorem chart_ge (h : Admitted stem [a,b,c,d,e])
    (r : ¬ (a % 16 = 0 ∧ b % 16 = 0 ∧ c % 16 = 0 ∧ d % 16 = 0)) : 256 ≤ e := by
  let N := e+1
  have eN : e < N := Nat.lt_succ_self e
  obtain ⟨ab,bc,cd,de,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h eN
  have w4 : (witness [a,b,c,d] 1).isSome = true := h.rows ([0,1,2,3],1) (by decide)
  have gaps := RealizeTapeGaps.four ab bc w4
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
  -- G = F·u : b ↦ d ↦ x ↦ e
  let G := LTerm.dot F u
  have Gs : sigN N G = b := by change sigN N (.dot F u) = b; rw [sigN_app,su,Fa]
  have Gb : actN N G b = d := by have i := actN_app N F u a; rwa [Fa,u₀,Fb] at i
  have Gd : actN N G d = actN N F c := by have i := actN_app N F u b; rwa [Fb,u₁] at i
  have Ge : actN N G (actN N F c) = e := by have i := actN_app N F u c; rwa [u₂,Fd] at i
  have Fc : actN N F c ≤ e := (actN_mono N F cd.le).trans_eq Fd
  have dx : d < actN N F c := by
    have := actN_strict_active (N:=N) (a:=G) (show b < d by omega) (by rw [Gb]; omega)
    rwa [Gb,Gd] at this
  -- the triple b ↦ d ↦ x gives the gap of x
  have xgap : 2*d ≤ b + actN N F c :=
    RealizeTapeGaps.triple (show b < d by omega)
      ((triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨G,Gs,Gb,Gd⟩)
  -- F·F : b ↦ d ↦ e, and G·G : d ↦ x ↦ e
  let FF := LTerm.dot F F
  have FFs : sigN N FF = b := by change sigN N (.dot F F) = b; rw [sigN_app,Fs,Fa]
  have FFd : actN N FF d = e := by have i := actN_app N F F b; rwa [Fb,Fd] at i
  let GG := LTerm.dot G G
  have GGs : sigN N GG = d := by change sigN N (.dot G G) = d; rw [sigN_app,Gs,Gb]
  have GGx : actN N GG (actN N F c) = e := by
    have i := actN_app N G G d; rwa [Gd,Ge] at i
  -- u·u : b ↦ c ↦ d, for the parity case
  have tbcd : Triple b c d :=
    (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr
      ⟨.dot u u,by rw [sigN_app,su,u₀],
        by have i := actN_app N u u a; rwa [u₀,u₁] at i,
        by have i := actN_app N u u b; rwa [u₁,u₂] at i⟩
  have bcgap : 2*c ≤ b + d := RealizeTapeGaps.triple bc tbcd
  -- case on b
  by_cases b4 : b % 4 ≠ 0
  · rcases le_or_gt (4*(b/4)+4) d with hd|hd
    · exact le_trans (by omega) (sq4 Gs b4 Gb Gd Ge hd eN)
    · -- b, c, d in one block of 4 with b not a multiple of 4: c = b+1, d = b+2, b odd
      exfalso
      have hc : c = b+1 := by omega
      have hd' : d = b+2*1 := by omega
      rw [hc,hd'] at tbcd
      have := (diagonal_iff (c:=b) (d:=1) (by decide)).mp tbcd
      obtain ⟨n,hn,hd2⟩ := this
      have n0 : n = 0 := by
        rcases n with _|n
        · rfl
        · have := Nat.one_lt_two_pow (n:=n+1) (by omega); omega
      subst n0
      omega
  have b4' : b % 4 = 0 := by omega
  -- F on a
  by_cases a4 : a % 4 ≠ 0
  · exact le_trans (by omega) (sq4 Fs a4 Fa Fb Fd (by omega) eN)
  have a4' : a % 4 = 0 := by omega
  have ba4 : a + 4 ≤ b := by omega
  by_cases a16 : a % 16 ≠ 0
  · exact le_trans (by omega) (sq16 Fs a16 (show 16*(a/16)+16 ≤ d by omega) Fd.le eN)
  have a16' : a % 16 = 0 := by omega
  by_cases b16 : b % 16 ≠ 0
  · rcases le_or_gt (16*(b/16)+16) d with hd|hd
    · exact le_trans (by omega) (sq16 FFs b16 hd FFd.le eN)
    · exfalso
      omega
  have b16' : b % 16 = 0 := by omega
  by_cases c16 : c % 16 ≠ 0
  · exact le_trans (by omega) (sq16 vs c16 (show 16*(c/16)+16 ≤ d by omega) vd.le eN)
  have c16' : c % 16 = 0 := by omega
  by_cases d16 : d % 16 ≠ 0
  · exact le_trans (by omega)
      (sq16 GGs d16 (show 16*(d/16)+16 ≤ actN N F c by omega) GGx.le eN)
  exact (r ⟨a16',b16',c16',by omega⟩).elim

/-- No chart of the stem whose first four addresses are multiples of 16 ends below 256. The gap
bounds force b = a+16, c = a+32 and d ≥ a+64, the triple a ↦ a+16 ↦ a+32 forces 32 ∣ a, and the
triple b ↦ d ↦ x of G then contradicts the alignment law: it would need 64 ∣ b. -/
theorem sixteen_absent (h : Admitted stem [a,b,c,d,e]) (a16 : a % 16 = 0) (b16 : b % 16 = 0)
    (c16 : c % 16 = 0) (d16 : d % 16 = 0) (e256 : e < 256) : False := by
  let N := e+1
  have eN : e < N := Nat.lt_succ_self e
  obtain ⟨ab,bc,cd,de,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h eN
  have w4 : (witness [a,b,c,d] 1).isSome = true := h.rows ([0,1,2,3],1) (by decide)
  have gaps := RealizeTapeGaps.four ab bc w4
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
  have dx : d < actN N F c := by
    have := actN_strict_active (N:=N) (a:=G) (show b < d by omega) (by rw [Gb]; omega)
    rwa [Gb,Gd] at this
  have xe : actN N F c < e := by
    have := actN_strict_active (N:=N) (a:=G) dx (by rw [Gd]; omega)
    rwa [Gd,Ge] at this
  have xgap : 2*d ≤ b + actN N F c :=
    RealizeTapeGaps.triple (show b < d by omega)
      ((triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨G,Gs,Gb,Gd⟩)
  let GG := LTerm.dot G G
  have GGs : sigN N GG = d := by change sigN N (.dot G G) = d; rw [sigN_app,Gs,Gb]
  have GGd : actN N GG d = actN N F c := by have i := actN_app N G G b; rwa [Gb,Gd] at i
  have GGx : actN N GG (actN N F c) = e := by
    have i := actN_app N G G d; rwa [Gd,Ge] at i
  have egap : 2*actN N F c ≤ d + e :=
    RealizeTapeGaps.triple dx
      ((triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨GG,GGs,GGd,GGx⟩)
  have tabc : Triple a b c :=
    (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨u,su,u₀,u₁⟩
  have hb : b = a+16 := by omega
  have hc : c = a+2*16 := by omega
  rw [hb,hc] at tabc
  obtain ⟨n,hn,hdv⟩ := (diagonal_iff (c:=a) (d:=16) (by decide)).mp tabc
  have n4 : n = 4 := by
    rcases lt_trichotomy n 4 with l|l|l
    · have := Nat.pow_lt_pow_right (a:=2) (by decide) l; omega
    · exact l
    · have := Nat.pow_lt_pow_right (a:=2) (by decide) l; omega
  subst n4
  have a32 : 32 ∣ a := by simpa using hdv
  have tbdx : Triple b d (actN N F c) :=
    (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨G,Gs,Gb,Gd⟩
  have al := Triple.aligned (n:=5) tbdx dx (by omega) (by omega)
  have b64 : 64 ∣ b := by simpa using al
  omega

/-- With the triple from 2 through 4 ending at 256, the stem has the least chart [0,1,2,4,256]
as soon as no chart whose first four addresses are multiples of 16 ends below 256. -/
theorem least_of_sixteen (h : Triple 2 4 256)
    (r : ∀ a b c d e, Admitted stem [a,b,c,d,e] →
      a % 16 = 0 → b % 16 = 0 → c % 16 = 0 → d % 16 = 0 → 256 ≤ e) :
    Least stem [0,1,2,4,256] := by
  refine least_of_256 h fun ys y => ?_
  have len : ys.length = 5 := y.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  change 256 ≤ e
  by_cases k : a % 16 = 0 ∧ b % 16 = 0 ∧ c % 16 = 0 ∧ d % 16 = 0
  · exact r a b c d e y k.1 k.2.1 k.2.2.1 k.2.2.2
  · exact chart_ge y k

/-- **Residual 1 of MIXED-MINIMA, unconditionally:** every admitted chart of the stem has fifth
address at least 256. -/
theorem chart_all (h : Admitted stem [a,b,c,d,e]) : 256 ≤ e := by
  by_cases k : a % 16 = 0 ∧ b % 16 = 0 ∧ c % 16 = 0 ∧ d % 16 = 0
  · by_contra! lt
    exact sixteen_absent h k.1 k.2.1 k.2.2.1 k.2.2.2 lt
  · exact chart_ge h k

/-- With a triple from 2 through 4 ending at 256 the stem has the least chart [0,1,2,4,256]. -/
theorem stem_least (h : Triple 2 4 256) : Least stem [0,1,2,4,256] := by
  refine least_of_256 h fun ys y => ?_
  have len : ys.length = 5 := y.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  exact chart_all y

/-- With Dougherty's value of the seventh left power at 2 (at most 256 at a level where the
fourth generator iterate is visible): τ = 256 and the stem has the least chart [0,1,2,4,256]. -/
theorem stem_least_of_seventh (hv : evalL N (uL 4) ≠ 2^N) (s : actN N (shiftWord 6) 2 ≤ 256) :
    Least stem [0,1,2,4,256] :=
  stem_least (tau_of_seventh hv s).1

end LogicUnity.CrossRepo.RoadMixedMinima

#print axioms LogicUnity.CrossRepo.RoadMixedMinima.sq16
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.sq4
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_ge
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.least_of_sixteen
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.sixteen_absent
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_all
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_least_of_seventh
