import LogicUnity.CrossRepo.CodexLiveMixedSmallOrigin

/-!
# Row 11. The strict endpoint in the second column

A triple at the second origin carries the whole aligned prefix below
its final point when its argument strictly exceeds the prefix. Keeping
this endpoint strict through both transfers gives fourteen links at
the fifth entry and an improved uniform lower bound for every Mixed chart.
-/

namespace LogicUnity.CrossRepo.CodexLiveMixed.Overshoot

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open BOPath.Above PointerCover.Stack Mixed.Parse
open RawFrozenSuffixCopy CodexOrigins CodexMinimaNested
open CodexMinimaCrossing (seed_chains three_origins four_origins)

local notation "seed" => BOGainLimit.gainLimit
variable {a b c d e t u v w x y z i j k m n r s p q B : ℕ}
open CodexMixedDec
open CodexMinimaCrossing (suffix_double)
variable {D : ℕ}

set_option maxHeartbeats 650000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2100

/-- The old proof transported the actual second input. By transporting
the aligned prefix instead, the computed end lies strictly below y. -/
theorem strict_transport (S : Slide p (e-p)) (kp : 0 < k)
    (dv : 2^(k+n+5) ∣ x)
    (lo : level p x (k+n+2) < d) (hi : d < level p x (k+n+3))
    (T : Triple (level p x k) d y) (dy : d < y) (ye : y ≤ e) :
    level p x (k+n+6+n) < y := by
  have v := (pow_dvd_pow 2 (by omega : k+(n+2) ≤ k+n+5)).trans dv
  have ad : p+2^x < level p x k := Nat.add_lt_add_left
    (pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))) _
  have bd := (level_mono p x (by omega : k < k+n+2)).trans lo
  have yn := Nat.lt_succ_self y
  obtain ⟨g,s,f,h⟩ := (triple_iff (bd.trans (dy.trans yn)) (dy.trans yn) yn).mp T
  have endpt : level p x (k+(n+2)) < d := by rwa [←Nat.add_assoc]
  have cap : actN (y+1) g (level p x (k+(n+2))) < y :=
    (actN_strict_active endpt ((actN_mono _ _ endpt.le).trans_lt (h.trans_lt yn))).trans_eq h
  have W : Chain (p+2^x) (level p x k) (n+2) (level p x (k+(n+2))) :=
    tower_chain S v (by unfold level at endpt;omega)
  have H := W.transport (endpt.trans (dy.trans yn)) (cap.trans yn)
  rw [actN_fix (ad.trans_eq s.symm),f] at H
  obtain ⟨w,A,B⟩ := front_cut H (by omega : 2 ≤ n+2)
  rw [Nat.add_sub_cancel] at B
  have v' : 2^(k+n+2+3) ∣ x := dv
  have L := overshoot S v' (by omega) lo hi A (B.lt.2.trans (cap.le.trans ye))
  exact (grow_chain S B (cap.le.trans ye) (by omega : 0 < k+n+6) L).trans_lt cap

theorem paid_link (S : Slide p (e-p)) (kp : 0 < k)
    (dv : 2^(k+n+5) ∣ x) (lo : level p x (k+n+2) < d)
    (T : Triple (level p x k) d y) (dy : d < y) (ye : y ≤ e) :
    level p x (k+n+6+n) ≤ y := by
  rcases lt_or_ge d (level p x (k+n+3)) with sm|bg
  · exact (strict_transport S kp dv lo sm T dy ye).le
  have v := (pow_dvd_pow 2 (by omega : k+(n+3) ≤ k+n+5)).trans dv
  have start : p+2^(x+2^(k+(n+3))) ≤ d := by rw [←Nat.add_assoc];exact bg
  have top : 2^(x+2^(k+(n+3))) ≤ e-p := by omega
  have H := raise_end (tower_chain (k:=k) (m:=n+3) S v top) start
  have U : Chain (level p x k) d 1 y :=
    .snoc (.nil ((level_mono p x (by omega : k < k+n+2)).trans lo)) dy T
  have R := grow_chain S (amplified H U) ye kp le_rfl
  rwa [show k+(n+3)*2^1=k+n+6+n by omega] at R

theorem fourteenth_level (h : Admitted seed [p+2^x,level p x k,c,d,e,t,s,r,u,q])
    (l : t < liftCount 3) (S : Slide p (e-p)) (kp : 3 ≤ k)
    (dv : 2^(k+9) ∣ x) : level p x (k+14) ≤ e := by
  have lo := fourth_strict h l S kp ((pow_dvd_pow 2 (by omega : k+2 ≤ k+9)).trans dv)
  obtain ⟨_,_,_,_,L,_⟩ := seed_chains h
  rcases lt_or_ge d (level p x (k+3)) with sm|bg
  · cases L with
    | @snoc _ y _ R ye U =>
      cases R with
      | snoc P dy T =>
        cases P
        have v := (pow_dvd_pow 2 (by omega : k+0+5 ≤ k+9)).trans dv
        have V := strict_transport (k:=k) (n:=0) S (by omega : 0 < k) v lo sm T dy ye.le
        exact paid_link (n:=4) (k:=k) S (by omega) dv V U ye le_rfl
  have v := (pow_dvd_pow 2 (by omega : k+3 ≤ k+9)).trans dv
  unfold level at bg
  have U := raise_end (tower_chain (k:=k) (m:=3) S v (by have := L.lt;omega)) bg
  have Q := (gain_level h (Nat.lt_succ_self q)).2.1.quad (by have := h.sorted;simp at this;omega)
  have W : Chain (p+2^x) (level p x k) 24 e := amplified U (step_quad U Q)
  exact (level_mono p x (by omega : k+14 < k+24)).le.trans
    (grow_chain S W le_rfl (by omega : 0 < k) le_rfl)

#print axioms strict_transport
#print axioms fourteenth_level


/-- At odd k the first transfer can use an entire fork. The image
of its far endpoint is still strictly below the target. -/
theorem strict_fork (S : Slide p (e-p)) (kp : 3 ≤ k) (odd : k%2=1)
    (dv : 2^(k+7) ∣ x)
    (lo : level p x (k+2) < d) (hi : d < level p x (k+3))
    (T : Triple (level p x k) d y) (dy : d < y) (ye : y ≤ e) :
    level p x (k+8) < y := by
  have ab : p+2^x < level p x k := Nat.add_lt_add_left
    (pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))) _
  have bc := level_mono p x (Nat.lt_succ_self k)
  have cd := level_mono p x (Nat.lt_succ_self (k+1))
  have bd := bc.trans (cd.trans lo)
  have yn := Nat.lt_succ_self y
  obtain ⟨g,s,f,h⟩ := (triple_iff (bd.trans (dy.trans yn)) (dy.trans yn) yn).mp T
  let w := actN (y+1) g (level p x (k+1))
  let z := actN (y+1) g (level p x (k+2))
  have zy : z < y :=
    (actN_strict_active lo ((actN_mono _ _ lo.le).trans_lt (h.trans_lt yn))).trans_eq h
  have zn := zy.trans yn
  have wz : w < z := actN_strict_active cd ((actN_mono _ _ cd.le).trans_lt zn)
  have wn := wz.trans zn
  have dw : d < w := f.symm.trans_lt (actN_strict_active bc ((actN_mono _ _ bc.le).trans_lt wn))
  have v := (pow_dvd_pow 2 (by omega : k+2 ≤ k+7)).trans dv
  have v' := (pow_dvd_pow 2 (Nat.le_succ _)).trans v
  have a := level_step v'
  have b : Triple (level 0 x k) (level 0 x (k+1)) (level 0 x (k+2)) := (odd_quarter odd v).1
  obtain ⟨a₀,b₀,c₀,_⟩ := level_order_zero x k
  simp only [level,Nat.zero_add] at a b a₀ b₀ c₀
  have gp : level p x (k+2) ≤ e := (lo.trans dy).le.trans ye
  have cap : 2^(x+2^(k+2)) ≤ e-p := by unfold level at gp;omega
  have A : Triple (p+2^x) (level p x k) (level p x (k+1)) :=
    S.triple a a₀ b₀ (c₀.le.trans cap)
  have B : Triple (level p x k) (level p x (k+1)) (level p x (k+2)) :=
    S.triple b b₀ c₀ cap
  have C := A.transport ab bc ((cd.trans lo).trans (dy.trans yn)) wn
  have D := B.transport bc cd (lo.trans (dy.trans yn)) zn
  rw [actN_fix (ab.trans_eq s.symm),f] at C
  rw [f] at D
  change Triple (p+2^x) d w at C
  change Triple d w z at D
  have p₀ : p < d := (Nat.le_add_right p _).trans_lt lo
  have wide : level p x (k+4) < w := by
    have r := shifted_link S C (ab.trans bd) dw ((wz.trans zy).le.trans ye)
    unfold level at lo hi ⊢
    have m := r.sharp_price (by omega : d-p < w-p)
      ((pow_dvd_pow 2 (by omega : k+2+1 ≤ k+7)).trans dv) (by omega) (by omega)
    have n := m.1.lt_of_ne (fun eq => by
      have v : d-p = 2^(x+2^(k+3)) := m.2 eq.symm
      omega)
    change 2^(x+2^(k+4)) < w-p at n
    omega
  have pw := p₀.trans dw
  have ze := zy.le.trans ye
  have E : Triple (d-p) (w-p) (z-p) := by
    have t : Triple (p+(d-p)) (p+(w-p)) z := by
      rw [Nat.add_sub_of_le p₀.le,Nat.add_sub_of_le pw.le];exact D
    exact reflect_triple S (by omega) (by omega) ze t
  have sw := (level_mono p x (Nat.lt_succ_self (k+3))).trans wide
  have F := round_level v (i:=d-p) (y:=w-p) (z:=z-p)
    (by simp only [level,Nat.zero_add] at lo ⊢;omega)
    (by change d-p < 0 + 2^(x+2^(k+3));unfold level at hi;omega)
    (by change 0 + 2^(x+2^(k+3)) ≤ w-p;unfold level at sw;omega) (by omega) E
  have G : Triple (level p x (k+2)) w z := by
    simp only [level,Nat.zero_add] at F
    have H := S.triple F (by unfold level at lo;omega) (by omega) (by omega)
    rw [Nat.add_sub_of_le pw.le,Nat.add_sub_of_le (pw.trans wz).le] at H
    exact H
  exact (paid_link (k:=k+2) (n:=0) S (by omega) dv wide G wz ze).trans_lt zy

theorem eighteenth_level (h : Admitted seed [p+2^x,level p x k,c,d,e,t,s,r,u,q])
    (l : t < liftCount 3) (S : Slide p (e-p)) (kp : 3 ≤ k)
    (dv : 2^(k+11) ∣ x) : level p x (k+18) ≤ e := by
  have v := (pow_dvd_pow 2 (by omega : k+2 ≤ k+11)).trans dv
  have lo := fourth_strict h l S kp v
  have odd := (early_tower h l S kp v).1
  obtain ⟨_,_,_,_,L,_⟩ := seed_chains h
  rcases lt_or_ge d (level p x (k+3)) with sm|bg
  · cases L with
    | @snoc _ y _ R ye U =>
      cases R with
      | snoc P dy T =>
        cases P
        have v' := (pow_dvd_pow 2 (by omega : k+7 ≤ k+11)).trans dv
        have V := strict_fork S kp odd v' lo sm T dy ye.le
        exact paid_link (n:=6) (k:=k) S (by omega) dv V U ye le_rfl
  have a := (pow_dvd_pow 2 (by omega : k+3 ≤ k+11)).trans dv
  unfold level at bg
  have U := raise_end (tower_chain (k:=k) (m:=3) S a (by have := L.lt;omega)) bg
  have Q := (gain_level h (Nat.lt_succ_self q)).2.1.quad (by have := h.sorted;simp at this;omega)
  have W : Chain (p+2^x) (level p x k) 24 e := amplified U (step_quad U Q)
  exact (level_mono p x (by omega : k+18 < k+24)).le.trans
    (grow_chain S W le_rfl (by omega : 0 < k) le_rfl)

#print axioms strict_fork
#print axioms eighteenth_level


/-! The digit argument below is adapted from the 27 December local files
Stronger, ExactEdge, InteriorFloor, Residual, DenseBits, Doubled. We
leave the exact-power branch open, obtaining a structural implication
on a much wider interval independently of the new numerical bound. -/

local notation "near" => (floorIndex-9)
local notation "index" => (2^near : ℕ)
local notation "band" => tower index
local notation "rest" => (floorIndex-2^3)
local notation "moved" => (2^(3+rest)-2^3 : ℕ)
local notation "pulled" => (2^(3+2059)-2^3 : ℕ)
local notation "pLength" => (2^(3+2059)-2^3 : ℕ)

theorem near_lower : 229393 ≤ near := by
  have h := pow_le (by decide : 18 ≤ 2059)
  norm_num only [show (2:ℕ)^18 = 262144 by decide] at h
  unfold floorIndex
  omega

theorem band_below : index ≤ C2 6 :=
  (pow_le ((show near ≤ 2^2059 from Nat.sub_le ..).trans index_le)).trans
    (exponent_le _ 5 rfl)

theorem band_short (l : t < band) : t < liftCount 3 := sixth_short (l.trans_le
  (floor_monotone.monotone band_below))

theorem band_rest_aux (i : ℕ) (gi : 16 ≤ i) : 2^(i-9)+15 ≤ 2^(i-2^3) := by
  have aux (n m : ℕ) (h : 4 ≤ n) (g : n+1 ≤ m) : 2^n+15 ≤ 2^m := by
    have v := pow_le g
    rw [pow_succ,Nat.mul_two] at v
    exact (Nat.add_le_add_left ((by decide : 15 ≤ 2^4).trans (pow_le h)) _).trans v
  exact aux (i-9) (i-2^3) (by omega) (by omega)

theorem band_rest : index+15 ≤ 2^rest :=
  band_rest_aux floorIndex (pow_le (by decide : 4 ≤ 2059))

theorem near_pulled : near < pulled := by
  unfold floorIndex
  have h := pow_le (by decide : 2059 ≤ 3+2059)
  have := pow_le (by decide : 4 ≤ 2059)
  norm_num only [show (2:ℕ)^4 = 16 by decide] at this
  omega

theorem band_pulled : index ≤ 2^pulled := pow_le near_pulled.le

theorem band_moved : index+7 ≤ moved := by
  have aux {m n : ℕ} (h : n+15 ≤ 2^m) : n+7 ≤ (2^(3+m)-2^3 : ℕ) := by
    have hm := h.trans (pow_le (Nat.le_add_left m 3))
    norm_num
    omega
  exact aux band_rest

theorem band_slide (h : Admitted seed [p+D,b,c,d,e,t,s,r,u,q])
    (S : Box p D) (hb : p+256*D ≤ b) (l : t < band) : Slide p (e-p) := by
  have o := h.sorted
  simp at o
  exact slide_to (cost S (hb.trans (by omega)) (stem_rest h)) l band_moved

theorem band_alignment (h : Admitted seed [p+2^x,b,c,d,e,t,s,r,u,q])
    (l : t < band) (W : Slide p (e-p)) (far : p+2^(x+2^k) ≤ e) :
    2^(k+1) ∣ x :=
  exponent_bits (stem_rest h)
    (l.trans_le (floor_monotone.monotone ((Nat.le_add_right _ 15).trans band_rest))) W far

theorem band_ratio (h : Admitted seed [p+2^x,p+2^y,c,d,e,t,s,r,u,q])
    (S : Box p (2^x)) (hb : 256*2^x ≤ 2^y) (l : t < band) :
    ∃ k, 3 ≤ k ∧ y=x+2^k := by
  have lo : x+8 ≤ y := exp_le (by rw [pow_add,Nat.mul_comm];exact hb)
  obtain ⟨k,lb,low,high⟩ := power_band lo
  have W := band_slide h S (Nat.add_le_add_left hb _) l
  obtain ⟨z,_,bc,K,L,M⟩ := seed_chains h
  have o := h.sorted
  simp at o
  have z' := reflect_triple W (pow_lt ((Nat.le_add_right x _).trans_lt low)) bc (by omega) z
  have c' := (z'.power_price (by omega) (pow_le (show x+2^k+1 ≤ y from low))).1
  have cap : p+2^(x+2^(k+2)) ≤ c := by omega
  have dv := band_alignment h l W (cap.trans (by omega))
  refine ⟨k+1,by omega,high.eq_or_lt.resolve_right fun strict => ?_⟩
  have skip := skip_exp (W.restrict (by omega : c-p ≤ e-p))
    ((pow_dvd_pow 2 (by omega : k+1 ≤ k+2+1)).trans dv)
    low strict cap (m:=2059) (K.append (L.append M))
  have smaller : index ≤ 2^(2^2059-1) :=
    ((Nat.le_add_right _ 15).trans band_rest).trans
      (pow_le (Nat.sub_le_sub_left (by decide : 1 ≤ 2^3) (2^2059)))
  exact l.not_ge ((floor_monotone.monotone smaller).trans skip)

theorem band_inside (h : Admitted seed [p+2^x,b,c,d,e,t,s,r,u,q])
    (W : Slide p (e-p)) (l : t < band) (xy : x+2 ≤ y)
    (lo : p+2^y < b) (H : Chain (p+2^y) c pLength t) : False := by
  obtain ⟨k,kp,low,high⟩ := upper_band xy
  have o := h.sorted
  simp at o
  have b' := (Nat.add_le_add_left (pow_le low) p).trans_lt lo
  have dv := band_alignment h l W (b'.trans (by omega)).le
  obtain ⟨z,ab,bc,_⟩ := seed_chains h
  have g := shifted_link W z ab bc (by omega)
  have core (b c p : ℕ) (t : p < b) (u : b < c) : b-p < c-p := by omega
  have far := (g.sharp_price (core _ _ _ ((Nat.le_add_right p _).trans_lt ab) bc) dv kp (by omega)).1
  have cy : p+2^(x+2^(k+1)) ≤ c := by
    have h1 := pow_le (Nat.add_le_add_left (pow_le (show k+1 ≤ k+2 by omega)) x)
    exact (Nat.add_le_add_left (h1.trans far) p).trans_eq
      (Nat.add_sub_of_le ((Nat.le_add_right p _).trans (ab.trans bc).le))
  have mid : x+2^k+2^k = x+2^(k+1) := by rw [pow_succ,Nat.mul_two,Nat.add_assoc]
  have sl := W.restrict (show 2^(x+2^k+2^k) ≤ e-p by rw [mid];omega)
  have aligned := dvd_add ((pow_dvd_pow 2 (Nat.le_succ k)).trans dv) (dvd_refl _)
  have pulledChain := exp_pull sl aligned low (by omega) (by rw [mid];omega) H
  have lx : x < x+2^k := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have u := jump_to W lx (by omega)
  have v := prior_exp (W.restrict (by omega : c-p ≤ e-p)) rfl dv (by rw [mid];omega)
  have bound := two_origins pulledChain (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
    (Nat.add_lt_add_left (pow_lt lx) p) u v
  exact l.not_ge ((floor_monotone.monotone band_pulled).trans bound)

/-- The two initial entries with the required width and common slide. -/
def Aligned (a b e : ℕ) := ∃ p x k, 3 ≤ k ∧ a = p+2^x ∧ b = level p x k ∧
  Box p (2^x) ∧ p+256*2^x ≤ b ∧ Slide p (e-p)

theorem band_occupied (h : Admitted seed [p+D,b,c,d,e,t,s,r,u,q])
    (S : Box p D) (hb : p+256*D ≤ b) (l : t < band) : Aligned (p+D) b e := by
  have W := band_slide h S hb l
  have pos := S.pos
  obtain ⟨z,ab,bc,_⟩ := seed_chains h
  have pb : p < b := by omega
  obtain ⟨n,lo,hi⟩ := scale_exists pb
  have Z : Box p (256^n) := by
    have v := suffix h S hb
    have bd : (2^(3+(floorIndex-2^3))-2^3 : ℕ) ≤ (2^(3+floorIndex)-2^3 : ℕ) :=
      Nat.sub_le_sub_right (pow_le (Nat.add_le_add_left (Nat.sub_le ..) _)) _
    exact large_scale v l (band_moved.trans bd) lo
  have v := z.back bc (first_triple S) (by omega) (by omega) (by omega)
  obtain ⟨dw,ew⟩ := middle_cost h v pb
  obtain ⟨_,small⟩ := small_chart h (band_short l) Z (by omega) (by omega)
  have b' := small b (by simp) hi
  have c' : p+256*256^n ≤ c := le_of_not_gt (fun k => by
    have := small c (by simp) k
    have := RealizeTapeGaps.triple pb v
    omega)
  obtain ⟨x,_,rfl⟩ := S.exp
  have pw : 256^n = 2^(8*n) := by rw [pow_mul];rfl
  rcases lo.eq_or_lt with eq|lt
  · rw [pw] at eq
    subst b
    have hb' : 256*2^x ≤ 2^(8*n) := by omega
    obtain ⟨k,kp,r⟩ := band_ratio h S hb' l
    exact ⟨p,x,k,kp,rfl,by rw [level,←r],S,hb,W⟩
  have R := interior_tail h (band_short l) Z v lt b' c'
  rw [pw] at lt b' R
  have m : x+2 ≤ 8*n := exp_le (by rw [pow_add];omega)
  exact (band_inside h W l m lt R).elim

theorem band_shape (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band) (no : ¬Aligned a b e) :
    ∃ n, Box a (256^n) ∧ a+256^n < b ∧ b < a+2*256^n ∧ a+256*256^n ≤ c := by
  obtain ⟨z,ab,_⟩ := seed_chains h
  obtain ⟨n,lo,hi⟩ := scale_exists ab
  have short := band_short l
  have dv : 256*256^n ∣ a := by
    by_contra hdn
    obtain ⟨p,D,S,_,rfl,hb⟩ := locate h short z lo (by simp : a ∈ [a,b])
      (by simp : b ∈ [b,c]) lo hdn
    exact no (band_occupied h S hb l)
  obtain ⟨p,S,o,g⟩ := place a n
  obtain ⟨rfl,hl,hc⟩ := at_scale h short S ((Nat.le_add_right _ _).trans o) g lo hi
    ((Nat.mul_dvd_mul_right (by decide : 2 ∣ 256) _).trans dv)
  refine ⟨_,S,lo.lt_of_ne ?_,hl,hc⟩
  rintro rfl
  exact l.not_ge ((floor_monotone.monotone band_below).trans (exact_gap S hc h))

theorem band_predecessor : index ≤ 2^pLength-1 := Nat.le_sub_one_of_lt (pow_lt near_pulled)

theorem band_tail (S : Box a B) (w : a+256*B ≤ c)
    (H : Chain (a+B) c n t) (v : index ≤ n) : band ≤ t :=
  (floor_monotone.monotone (v.trans (Nat.le_add_left n 3))).trans
    (chain_tower S ((first_three S w).append H))

theorem band_digits (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band) (no : ¬Aligned a b e) :
    ∃ n x, Box a (256^n) ∧ 8 ∣ x ∧ x < 8*n ∧
      b=a+256^n+2^x ∧ a+256*256^n ≤ c := by
  obtain ⟨n,S,lo,hi,w⟩ := band_shape h l no
  have dl := dvd_add (sub_dvd S) (dvd_refl _)
  have no : ¬256*256^n ∣ b := fun d => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lo)
      (Nat.dvd_sub ((dvd_mul_left _ 256).trans d) dl)
    omega
  obtain ⟨v,D,Z,dv,rfl,cx⟩ := locate h (band_short l) (seed_chains h).1 lo.le
    (by simp : b ∈ [a,b]) (by simp : c ∈ [b,c]) (by omega) no
  have vx := Nat.le_of_dvd (Nat.sub_pos_of_lt lo)
    (Nat.dvd_sub (dvd_add (sub_dvd Z) (dvd_refl _)) (dv.trans dl))
  have pw : 256^n = 2^(8*n) := by rw [pow_mul];rfl
  have u' : v = a+256^n := by
    by_contra ne
    have vl : a+256^n < v := by omega
    obtain ⟨_,_,_,K,L,M⟩ := seed_chains h
    have tail := cost (m:=2059) Z cx (K.append (L.append M))
    have dl' := dl
    rw [pw] at dl'
    obtain ⟨p,pl,pv,V⟩ := bit_step (b:=v) dl' (by rwa [←pw]) (by omega) (by omega : a+2^(8*n)+2*2^(8*n) ≤ c)
    have suffix := outer_double tail pv V
    have R := pull_chain dl' pl (by omega) (by omega) suffix
    rw [←pw] at R
    exact l.not_ge (band_tail S w R band_predecessor)
  subst v
  obtain ⟨x,dx,rfl⟩ := Z.exp
  exact ⟨n,x,S,dx,exp_lt (by omega),rfl,w⟩

theorem band_chain (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (l : t < band) (S : Box a (256^n)) (lo : a+256^n < b)
    (hi : b < a+2*256^n) (w : a+256*256^n ≤ c) :
    Triple a (a+2^(8*n)) (a+2^(8*n+1)) ∧
    Chain (a+2^(8*n)) (a+2^(8*n+1)) interiorIndex t := by
  have R := interior_tail h (band_short l) S (seed_chains h).1 lo hi w
  rw [pow_succ,Nat.mul_comm (2^(8*n)) 2,show 2^(8*n) = (256:ℕ)^n by rw [pow_mul];rfl]
  exact ⟨first_triple S,(first_three S w).append R⟩

theorem band_gamma (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band)
    (S : Box a B) (w : a+256*B ≤ c) (lo : a+B < i) (hi : i < b)
    (V : Triple i b c) (W : Triple (a+B) i c) : False := by
  obtain ⟨_,_,bc,K,L,M⟩ := seed_chains h
  have tail : Chain b c 2059 t := K.append (L.append M)
  have p := outer_double tail hi V
  have v := outer_double p lo W
  have aux (m : ℕ) (q : near < m) : index ≤ 2^m-1 :=
    Nat.le_sub_one_of_lt (pow_lt q)
  have r : near < 2^2059-1 := by
    unfold floorIndex
    have j := pow_le (by decide : 4 ≤ 2059)
    norm_num only [show (2:ℕ)^4 = 16 by decide] at j
    omega
  exact l.not_ge (band_tail S w v (aux _ r))

theorem band_smaller (h : Admitted seed [a,a+2^y+2^x,c,d,e,t,s,r,u,q])
    (l : t < band) (S : Box a (2^y)) (w : a+256*2^y ≤ c)
    (xy : x < y) (v : 2^m ∣ y) : 2^m ∣ x := by
  by_contra no
  obtain ⟨i,im,dv,ne⟩ := low_bit no
  obtain ⟨p,eq,clear⟩ := prev_block dv ne
  have yp := Nat.le_of_dvd (Nat.sub_pos_of_lt xy)
    (Nat.dvd_sub ((pow_dvd_pow 2 im.le).trans v) dv)
  have cover : 2^(x+2^i) ≤ 2^y := pow_le (by omega)
  have cap : a+2^y+2^y ≤ c := by omega
  have R := beta_slide S
  have px : p < x := by have := Nat.two_pow_pos i;omega
  have g := Nat.add_lt_add_left (pow_lt px) (a+2^y)
  have b : a+2^y+2^x < a+2^y+2^y := Nat.add_lt_add_left (pow_lt xy) _
  have U := prior_exp (e:=a+2^y+2^y) (p:=a+2^y)
    (by rw [Nat.add_sub_cancel_left];exact R) eq clear (Nat.add_le_add_left cover _)
  exact band_gamma h l S w (Nat.lt_add_of_pos_right (Nat.two_pow_pos p)) g
    (U.raise g b cap) ((jump_to R px (pow_le xy.le)).raise
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos p)) g (b.le.trans cap))

theorem band_exponents (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band) (no : ¬Aligned a b e) :
    ∃ y x, 2^(interiorIndex-near) ∣ y ∧ 2^(interiorIndex-near) ∣ x ∧
      x < y ∧ Box a (2^y) ∧ b=a+2^y+2^x ∧ a+256*2^y ≤ c := by
  obtain ⟨n,x,S,_,xy,rfl,w⟩ := band_digits h l no
  have eq : 256^n = 2^(8*n) := by rw [pow_mul];rfl
  have e := pow_lt xy
  obtain ⟨z,H⟩ := band_chain h l S
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos x)) (by omega) w
  have dvd := previous_divides (m:=near) z H ((by decide : 8 ≤ 2^3).trans
    (pow_le ((by decide : 3 ≤ 229393).trans near_lower))) l
  rw [eq] at S w h ⊢
  exact ⟨8*n,x,dvd,band_smaller h l S w xy dvd,xy,S,rfl,w⟩

theorem band_length : near ≤ interiorIndex-near := by
  unfold interiorIndex floorIndex
  rw [pow_add]
  have h := pow_le (by decide : 4 ≤ 2059)
  norm_num only [show (2:ℕ)^4 = 16 by decide] at h
  omega

theorem band_aligned (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band) :
    Aligned a b e := by
  by_contra no
  obtain ⟨y,x,vy,vx,xy,S,rfl,w⟩ := band_exponents h l no
  have pos := (by decide : 0 < 229393).trans_le near_lower
  have H := twin_doubled h S w xy vx vy (pos.trans_le band_length)
  exact l.not_ge (band_tail S w H (bonus_power band_length (by decide)))

#print axioms band_aligned


/-- All the digits before the fourth entry are controlled on the
same large band. Superscript alignment is obtained after two passes. -/
theorem band_prefix (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < band) :
    ∃ p x k, 3 ≤ k ∧ k%2 = 1 ∧ a=p+2^x ∧ b=level p x k ∧
      Box p (2^x) ∧ Slide p (e-p) ∧ 2^(k+19) ∣ x ∧
      level p x (k+1) ≤ c ∧ c < level p x (k+2) ∧ level p x (k+2) < d ∧
      level p x (k+18) ≤ e := by
  obtain ⟨p,x,k,kp,rfl,rfl,H,_,W⟩ := band_aligned h l
  obtain ⟨z,ab,bc,K,L,_⟩ := seed_chains h
  have whole : Chain (p+2^x) (level p x k) 8 e := double_chain z ab bc (K.append L)
  have far := grow_chain W whole le_rfl (by omega : 0 < k) le_rfl
  have a := band_alignment h l W far
  have e₁ := fourteenth_level h (band_short l) W kp a
  have b := band_alignment h l W e₁
  have e₂ := eighteenth_level h (band_short l) W kp
    ((pow_dvd_pow 2 (by omega : k+11 ≤ k+14+1)).trans b)
  have f := band_alignment h l W e₂
  have v := (pow_dvd_pow 2 (by omega : k+2 ≤ k+18+1)).trans f
  obtain ⟨odd,c₁,c₂⟩ := early_tower h (band_short l) W kp v
  exact ⟨p,x,k,kp,odd,rfl,rfl,H,W,f,c₁,c₂,fourth_strict h (band_short l) W kp v,e₂⟩

theorem chain_payment (h : Admitted seed [p+2^x,b,c,d,e,t,s,r,u,q])
    (S : Box p (2^x)) (hb : p+2*2^x ≤ b) (H : Chain (p+2^x) b n e)
    (eq : n*2^n = m) (v : 2^i ≤ m) : tower (2^(i+m)) ≤ t := by
  have := S.pos
  have U := (first_triple S).raise (by omega) (by omega) hb
  have G := two_quad_amplify H (final_pair h)
  rw [eq] at G
  have w := at_origin U (by omega) G
  have z : 2^(i+m) ≤ m*2^m := by rw [pow_add];exact Nat.mul_le_mul_right _ v
  exact (floor_monotone.monotone z).trans w

theorem wide_bound : 402653212 ≤ near := by
  have h := pow_le (by decide : 29 ≤ 2059)
  norm_num only [show (2:ℕ)^29 = 536870912 by decide] at h
  unfold floorIndex
  omega

theorem enough (v : m ≤ 402653212) (l : t < tower (2^m)) : t < band :=
  l.trans_le (floor_monotone.monotone (pow_le (v.trans wide_bound)))

theorem seed_floor (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) :
    tower (2^4718614) ≤ t := by
  by_contra! low
  have l := enough (by decide : 4718614 ≤ 402653212) low
  obtain ⟨p,x,k,kp,_,rfl,rfl,S,W,v,_,_,_,e₂⟩ := band_prefix h l
  have g := (pow_dvd_pow 2 (by omega : k+18 ≤ k+19)).trans v
  unfold level at e₂
  have H := raise_end (tower_chain (k:=k) (m:=18) W g (by omega)) e₂
  have hb : p+2*2^x ≤ level p x k := by
    rw [Nat.mul_comm 2,←pow_succ]
    exact Nat.add_le_add_left (pow_le (Nat.add_le_add_left (Nat.two_pow_pos k) _)) _
  have a := chain_payment h S hb H (by decide : 18*2^18 = 4718592)
    (by decide : 2^22 ≤ 4718592)
  rw [show 22+4718592=4718614 by decide] at a
  exact low.not_ge a

theorem mixed_floor {M : Mixed} {T : ℕ → Pat} {ys : List ℕ}
    (h : Admitted (M.tape T) ys) : tower (2^4718614) ≤ read ys 5 := by
  obtain ⟨_,_,_,_,A⟩ := seed_read h
  exact seed_floor A

theorem strict_improvement : tower strongIndex < tower (2^4718614) :=
  floor_monotone (pow_lt (by decide : 49167 < 4718614))

#print axioms band_prefix
#print axioms seed_floor
#print axioms mixed_floor
#print axioms strict_improvement

/-- On a second large band even the third entry is prescribed.
The fourth has strict upper and lower bounds. -/
theorem narrow_prefix (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (low : t < tower (2^402653212)) :
    ∃ p x k, 3 ≤ k ∧ k%2 = 1 ∧ a=p+2^x ∧ b=level p x k ∧ c=level p x (k+1) ∧
      level p x (k+2) < d ∧ d < level p x (k+3) ∧
      level p x (k+18) ≤ e ∧ Slide p (e-p) ∧ 2^(k+19) ∣ x := by
  have l := enough le_rfl low
  obtain ⟨p,x,k,kp,odd,rfl,rfl,S,W,v,lc,hc,ld,he⟩ := band_prefix h l
  obtain ⟨z,ab,bc,K,L,_⟩ := seed_chains h
  have hi : d < level p x (k+3) := by
    by_contra! bg
    have a := (pow_dvd_pow 2 (by omega : k+3 ≤ k+19)).trans v
    unfold level at bg
    have U := raise_end (tower_chain (k:=k) (m:=3) W a (by have := L.lt;omega)) bg
    have Q := (gain_level h (Nat.lt_succ_self q)).2.1.quad (by have := h.sorted;simp at this;omega)
    have P : Chain (p+2^x) (level p x k) 24 e := amplified U (step_quad U Q)
    have hb : p+2*2^x ≤ level p x k := by
      rw [Nat.mul_comm 2,←pow_succ]
      exact Nat.add_le_add_left (pow_le (Nat.add_le_add_left (Nat.two_pow_pos k) _)) _
    have paid := chain_payment h S hb P (by decide : 24*2^24 = 402653184)
      (by decide : 2^28 ≤ 402653184)
    rw [show 28+402653184=402653212 by decide] at paid
    exact low.not_ge paid
  have c₀ : c=level p x (k+1) := by
    have U : Chain (p+2^x) (level p x k) 1 c := .snoc (.nil ab) bc z
    have V : Chain (p+2^x) c 1 d := suffix_double ab bc z (.nil bc) K
    exact exact_mark (i:=1) (j:=0) (W.restrict (Nat.sub_le_sub_right L.lt.2 _))
      (by omega : 1 < k) U V ((pow_dvd_pow 2 (by omega : k+1+1 ≤ k+19)).trans v) hi
  exact ⟨p,x,k,kp,odd,rfl,rfl,c₀,ld,hi,he,W,v⟩

#print axioms narrow_prefix

theorem benchmark (h : Admitted seed [1,256,c,d,e,t,s,r,u,q])
    (low : t < tower (2^402653212)) :
    c=65536 ∧ (d=2^40 ∨ d=2^48 ∨ d=2^56) ∧ tower 21 ≤ e ∧ e < tower 2052 := by
  obtain ⟨p,x,k,_,_,a,b,v,_,hi,he,_,_⟩ := narrow_prefix h low
  have pos := Nat.two_pow_pos x
  obtain rfl : p=0 := by omega
  rw [Nat.zero_add] at a
  obtain rfl : x=0 := le_antisymm (exp_le a.ge) (Nat.zero_le _)
  rw [unshifted_level] at b v hi he
  obtain rfl : k=3 := floor_monotone.injective b.symm
  obtain ⟨_,⟨i,lo,_,f⟩,cap⟩ := first_benchmark h
    ((enough le_rfl low).trans_le (floor_monotone.monotone band_below))
  have g : d = 2^(8*i) := by rw [pow_mul];exact f
  have bound : 8*i < 64 := exp_lt (g.symm.trans_lt hi)
  refine ⟨v,?_,he,cap⟩
  rcases (show i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl
  · exact .inl g
  · exact .inr (.inl g)
  exact .inr (.inr g)

#print axioms benchmark

/-! A separate upper bound for the fourth entry through all of T(C₂(6)).
This part needs the tower pair as a hypothesis. -/
theorem no_excess (h : Admitted seed [p+2^x,level p x k,c,d,e,t,s,r,u,q])
    (l : t < tower (C2 6)) (S : Slide p (e-p)) (_kp : 3 ≤ k)
    (dv : 2^(k+34) ∣ x) (cap : level p x (k+n) ≤ y)
    (tail : Chain (level p x k) y m e)
    (bound : 2049 ≤ n*2^m) (small : n ≤ 34) : False := by
  have np : 0 < n := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at bound;omega)
  have g := (pow_dvd_pow 2 (Nat.add_le_add_left small k)).trans dv
  have last := tail.lt.2
  unfold level at cap
  have z := tower_chain (k:=k) (m:=n) S g (by omega)
  have H : Chain (p+2^x) (level p x k) n y := by
    cases n with
    | zero => omega
    | succ n => exact raise_end z cap
  have ord := h.sorted
  simp at ord
  have o := Nat.lt_add_of_pos_right (n:=x) (Nat.two_pow_pos k)
  have G := jump_to S o (by unfold level at ord;omega)
  obtain ⟨_,A,V⟩ := front_cut (amplified H tail) bound
  exact no_long_second h l (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) G
    (raise_end A V.lt.2)

set_option maxHeartbeats 2200000 in
theorem fourth_eight (h : Admitted seed [p+2^x,level p x k,c,d,e,t,s,r,u,q])
    (l : t < tower (C2 6)) (S : Slide p (e-p)) (kp : 3 ≤ k)
    (dv : 2^(k+6) ∣ x) :
    d ≤ level p x (k+8) ∧
    (d=level p x (k+8) → Triple (level p x k) d (level p x (k+16)) ∧
      level p x (k+2048) ≤ e) := by
  have big := (reinforced_alignment h l S kp dv).2.1
  have hi : 34 ≤ strongIndex :=
    (by decide : 34 ≤ 2^6).trans (pow_le (by decide : 6 ≤ 49167))
  have v := (pow_dvd_pow 2 ((Nat.add_le_add_left hi k).trans (Nat.le_succ _))).trans big
  rcases lt_or_ge d (level p x (k+8)) with sm|bg
  · exact ⟨sm.le,fun w => (sm.ne w).elim⟩
  have a := (pow_dvd_pow 2 (by omega : k+8 ≤ k+34)).trans v
  have ord := h.sorted
  simp at ord
  unfold level at bg
  have U := raise_end (tower_chain (k:=k) (m:=8) S a (by omega)) bg
  have Q := (gain_level h (Nat.lt_succ_self q)).2.1.quad (by omega)
  have R := step_quad U Q
  obtain ⟨y,A,B⟩ := front_cut R (by decide : 1 ≤ 8)
  have first : d < y ∧ Triple (level p x k) d y := by
    cases A with
    | snoc H dy T => cases H;exact ⟨dy,T⟩
  have eq : d=level p x (k+8) := by
    apply le_antisymm _ bg
    by_contra! g
    have m := (pow_dvd_pow 2 (by omega : k+11 ≤ k+34)).trans v
    have c := paid_link (n:=6) (k:=k) S (by omega) m g first.2 first.1 B.lt.2
    exact no_excess (n:=18) h l S kp v c B (by decide) (by decide)
  have P : Chain (p+2^x) (level p x k) 2048 e := by
    have P := amplified U R
    rw [show 8*2^8=2048 by decide] at P
    exact P
  refine ⟨eq.le,fun _ => ⟨?_,grow_chain S P le_rfl (by omega : 0 < k) le_rfl⟩⟩
  have cap : level p x (k+16) ≤ y := by
    have A' : Chain (level p x k) d 1 y :=
      .snoc (.nil R.lt.1) first.1 first.2
    exact grow_chain S (amplified U A') B.lt.2 (by omega : 0 < k) le_rfl
  have bound : y ≤ level p x (k+16) := by
    by_contra! gt
    obtain ⟨z,R₁,R₂⟩ := front_cut B (by decide : 1 ≤ 8-1)
    cases R₁ with
    | snoc J yz V =>
      cases J
      have m := (pow_dvd_pow 2 (by omega : k+19 ≤ k+34)).trans v
      have c := paid_link (n:=14) (k:=k) S (by omega) m gt V yz R₂.lt.2
      exact no_excess (n:=34) h l S kp v c R₂ (by decide) (by decide)
  rw [cap.antisymm bound]
  exact first.2

#print axioms fourth_eight

theorem five_hundred (h : Admitted seed [1,256,c,d,e,t,s,r,u,q])
    (low : t < tower (C2 6)) :
    tower 21 ≤ e ∧ e < tower 2052 ∧ ∃ i, 5 ≤ i ∧ i ≤ 256 ∧ d = 256^i ∧
      (c = 65536 ∨ (c = 16777216 ∧ 9 ≤ i)) ∧
      (i=256 → Triple 256 (tower 11) (tower 19) ∧ tower 2051 ≤ e) := by
  have H : Admitted seed [0+2^0,level 0 0 3,c,d,e,t,s,r,u,q] := h
  have S : Slide 0 (e-0) := .zero _
  obtain ⟨sm,eq⟩ := fourth_eight H low S (by decide) (dvd_zero _)
  have m := eighteenth_level H (sixth_short low) S (by decide) (dvd_zero _)
  obtain ⟨v,⟨i,a,_,g⟩,cap⟩ := first_benchmark h low
  have G : d=2^(8*i) := by rw [pow_mul];exact g
  have bd : 8*i ≤ 2048 := exp_le (G.symm.trans_le sm)
  rw [unshifted_level,show 3+18=21 by decide] at m
  have aux (n : ℕ) (s : 8*n ≤ 2048) : n ≤ 256 := by omega
  refine ⟨m,cap,i,a,aux i bd,g,?_,?_⟩
  · rcases v with e₁|e₂
    · exact Or.inl e₁
    refine Or.inr ⟨e₂,?_⟩
    obtain ⟨_,_,n,j,_,_,_,_,_,_,W,r₁,r₂,_⟩ :=
      unshifted_grid (k:=3) h low le_rfl (by decide)
    have e₃ : 2^n = 2^24 := r₁.symm.trans e₂
    have z : n = 24 := le_antisymm (exp_le e₃.le) (exp_le e₃.ge)
    have w : j=8*i := le_antisymm (exp_le (r₂.symm.trans G).le) (exp_le (G.symm.trans r₂).le)
    have b : 64 < j := W (by rw [z];decide)
    have cut (i j : ℕ) (r : 64 < j) (e : j=8*i) : 9 ≤ i := by omega
    exact cut i j b w
  intro a
  subst i
  have z : d = level 0 0 (3+8) := G
  have o := eq z
  rw [z] at o
  simp only [unshifted_level,show 3+8=11 by decide,show 3+16=19 by decide,
    show 3+2048=2051 by decide] at o
  exact o

theorem mixed_narrow {M : Mixed} {T : ℕ → Pat} {ys : List ℕ}
    (h : Admitted (M.tape T) ys) (low : read ys 5 < tower (2^402653212)) :
    ∃ p x k, 3 ≤ k ∧ k%2 = 1 ∧ read ys 0=p+2^x ∧ read ys 1=level p x k ∧
      read ys 2=level p x (k+1) ∧ level p x (k+2) < read ys 3 ∧
      read ys 3 < level p x (k+3) ∧ level p x (k+18) ≤ read ys 4 ∧
      Slide p (read ys 4-p) ∧ 2^(k+19) ∣ x := by
  obtain ⟨_,_,_,_,A⟩ := seed_read h
  exact narrow_prefix A low

#print axioms five_hundred
#print axioms mixed_narrow

end LogicUnity.CrossRepo.CodexLiveMixed.Overshoot

