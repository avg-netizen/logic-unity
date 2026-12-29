import LogicUnity.CrossRepo.CodexOriginsTransfer

/-!
# First-gap scale of a short Mixed chart

Use the largest power B of 256 no greater than the first gap. A short
chart must begin at the left edge of its 256B block. Its second point
lies in the second B block and its third is beyond the large block.
-/

namespace LogicUnity.CrossRepo.CodexMixedDec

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


set_option maxHeartbeats 400000

theorem scale_exists (ab : a < b) :
    ∃ j : ℕ, a+256^j ≤ b ∧ b < a+256*256^j := by
  have x := Nat.pow_log_le_self 256 (Nat.sub_pos_of_lt ab).ne'
  have y := Nat.lt_pow_succ_log_self (by decide : 1 < (256:ℕ)) (b-a)
  rw [pow_succ,Nat.mul_comm] at y
  exact ⟨Nat.log 256 (b-a),by omega,by omega⟩

theorem at_scale (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (l : t < liftCount 3) (S : Box p B) (pp : p ≤ a) (ap : a < p+256*B)
    (ab : a+B ≤ b) (ba : b < a+256*B) (dv : 2*B ∣ a) :
    p = a ∧ b < a+2*B ∧ a+256*B ≤ c := by
  obtain ⟨z,ab',bc,K,_⟩ := seed_chains h
  have g := RealizeTapeGaps.triple ab' z
  have w := (double_chain z ab' bc K).count
  norm_num at w
  have wide : a+4*B ≤ d := by omega
  have top : p+256*B ≤ d := by
    by_contra! low
    exact S.short l (S.late h wide (by simp : d ∈ [a,b,c,d]) (by omega) low)
  have small (i : ℕ) (m : i ∈ [a,b,c]) (k : i < p+256*B) : i < p+2*B := by
    by_contra! lo
    exact S.short l (S.count (S.crossing lo k top (three_origins h _ m)
      (four_origins h _ (by simp))))
  have a' := small a (by simp) ap
  have pd : 256*B ∣ p := by
    obtain ⟨n,_,rfl⟩ := S.exp
    have Q := S.top
    rw [show 256*2^n = 2^(8+n) by rw [pow_add]; rfl] at Q ⊢
    exact slide_iff.mp Q
  have two : 2*B ∣ p := (Nat.mul_dvd_mul_right (by decide : 2 ∣ 256) B).trans pd
  have pa : p = a := by
    by_contra ne
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (pp.lt_of_ne ne)) (Nat.dvd_sub dv two)
    omega
  subst p
  have b' := small b (by simp) ba
  exact ⟨rfl,b',le_of_not_gt (fun k => by have := small c (by simp) k; omega)⟩

theorem floor_monotone : StrictMono tower := strictMono_nat_of_lt_succ tower_lt

def floorIndex : ℕ := 2^2059

theorem exponent_le (r n : ℕ) (eq : r = C2 n) : 2^r ≤ C2 (n+1) := by
  rw [eq]
  exact Nat.le_add_left _ _

theorem index_le : floorIndex ≤ C2 5 := exponent_le 2059 4 C2_four.symm

theorem floor_lt : tower floorIndex < liftCount 3 := by
  change tower floorIndex < tower (C2 (2^3))
  apply floor_monotone
  have m : StrictMono C2 :=
    strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  exact index_le.trans_lt (m (by decide : 5 < 2^3))

theorem shape (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) (l : t < tower floorIndex) :
    ∃ B, Box a B ∧ a+B ≤ b ∧ b < a+2*B ∧ a+256*B ≤ c := by
  obtain ⟨z,ab,bc,K,L,M⟩ := seed_chains h
  obtain ⟨j,x,y⟩ := scale_exists ab
  have long : Chain a b floorIndex t := double_chain z ab bc (K.append (L.append M))
  have eq : 256^j = 2^(8*j) := by rw [pow_mul];rfl
  have dv : 2*256^j ∣ a := by
    rw [Nat.mul_comm,eq,←pow_succ]
    apply origin_bits (k:=8*j) long le_rfl l
    rw [Nat.sub_self,pow_zero,one_mul,←eq]
    omega
  obtain ⟨p,S,o,g⟩ := place a j
  have pa := (Nat.le_add_right _ _).trans o
  obtain ⟨eqp,b',c'⟩ := at_scale h (l.trans floor_lt) S pa g x y dv
  rw [eqp] at S
  exact ⟨_,S,x,b',c'⟩

#print axioms shape

/-! At the exact dyadic gap two scaled quads precede all four original
quads. Inside the block a low bit gives a new origin for a doubling.
After the first triple, pull the entire remaining chain back to a+B. -/

theorem pull_chain (dv : 2^n ∣ p) (o : p ≤ x) (u : x < p+2^n)
    (v : p+2^n ≤ c) (h : Chain x c m t) : Chain p c m t := by
  induction h with
  | nil l => exact .nil (o.trans_lt l)
  | snoc h l T ih => exact .snoc ih l (T.back_interval dv o u (v.trans h.lt.2) l)

theorem first_pair (S : Box a B) (high : a+256*B ≤ c) :
    QChain a (a+B) (a+2*B) 2 c := by
  have z := S.frame.2.2.1
  have i := S.pos
  exact quad_chain S.frame.1 (by omega) (by omega) (by omega)
    (show Chain (a+2*B) (a+4*B) 1 c from .snoc (.nil (by omega)) (by omega)
      (z.raise (by omega) (by omega) high))

theorem bit_step (dv : 2^n ∣ p) (l : p < b) (u : b < p+2^n)
    (w : p+2*2^n ≤ c) :
    ∃ x, p ≤ x ∧ x < b ∧ Triple x b c := by
  have no : ¬2^n ∣ b := fun he => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub he dv)
    omega
  obtain ⟨k,kle,L,H⟩ := low_bit no
  obtain ⟨x,e,D⟩ := prev_block L H
  have kp := Nat.two_pow_pos k
  have kn := pow_le kle.le
  have below := Nat.le_of_dvd (Nat.sub_pos_of_lt l)
    (Nat.dvd_sub L ((pow_dvd_pow 2 kle.le).trans dv))
  have h := (Slide.divides D).jump
  rw [pow_succ,←e] at h
  exact ⟨x,by omega,by omega,h.raise (by omega) (by omega) (by omega)⟩

theorem interior_floor (S : Box a B) (l : a+B < b) (u : b < a+2*B)
    (w : a+256*B ≤ c) (h : Chain b c m t) :
    tower (2^m) ≤ t := by
  obtain ⟨n,_,rfl⟩ := S.exp
  have top := S.top
  have dv : 2^n ∣ a := slide_iff.mp (top.restrict (by omega : 2^n ≤ 256*2^n))
  have da := dvd_add dv (dvd_refl _)
  have pos := Nat.two_pow_pos n
  obtain ⟨x,xl,xu,T⟩ := bit_step da l (by omega) (by omega : a+2^n+2*2^n ≤ c)
  have tail : Chain x c ((2^m)-1) t := by
    have g := CodexMinimaCrossing.suffix_double xu h.lt.1 T (.nil h.lt.1) h
    rw [Nat.zero_add, pow_zero] at g
    exact g
  have pulled := pull_chain da xl (by omega) (by omega) tail
  have z := quad_triple S.frame.1 (by omega) (by omega) (by omega)
  have start := (first_pair S w).column z (by omega) (by omega)
  have bound := (double_chain z (by omega) (by omega) (start.append pulled)).count
  have count (i : ℕ) : i ≤ C2 2 + (i-1) := by rw [show C2 2 = 3 by decide]; omega
  have k := count (2^m)
  refine (floor_monotone.monotone k).trans ?_
  exact (Nat.le_mul_of_pos_right (2^(2^(C2 2+((2^m)-1)))) (by omega : 0 < a+2^n-a)).trans
    ((Nat.le_add_left _ a).trans bound)

theorem exact_gap (S : Box a B) (high : a+256*B ≤ c)
    (h : Admitted seed [a,a+B,c,d,e,t,s,r,u,q]) :
    tower (C2 6) ≤ t := by
  have i := S.pos
  have o := h.sorted
  simp at o
  have A := three_origins h c (by simp)
  have D := four_origins h d (by simp)
  have tail := split_middle (by omega) (by omega) (by omega) A D
  have Q := (gain_level h (Nat.lt_succ_self q)).1.quad (by omega)
  have chain := quad_chain Q (by omega) (by omega) (by omega) tail
  have z := quad_triple S.frame.1 (by omega) (by omega) (by omega)
  exact (Nat.le_add_left _ a).trans
    (((first_pair S high).append chain).count z (by omega) (by omega))

theorem sixth_floor (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) :
    tower floorIndex ≤ t := by
  by_contra! l
  obtain ⟨B,S,L,U,W⟩ := shape h l
  rcases L.eq_or_lt with rfl|lb
  · have m : StrictMono C2 :=
      strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    have hi : floorIndex ≤ C2 6 := index_le.trans (m.monotone (by decide : 5 ≤ 6))
    exact l.not_ge ((floor_monotone.monotone hi).trans (exact_gap S W h))
  obtain ⟨_,_,_,K,L',M⟩ := seed_chains h
  exact l.not_ge (interior_floor (m:=2059) S lb U W (K.append (L'.append M)))

theorem mixed_floor {T : ℕ → Pat} {M : Mixed} {ys : List ℕ}
    (h : Admitted (M.tape T) ys) : tower floorIndex ≤ read ys 5 := by
  obtain ⟨_,_,_,_,A⟩ := seed_read h
  exact sixth_floor A


theorem new_floor_strict : tower 2060 < tower floorIndex := by
  apply floor_monotone
  exact lt_of_lt_of_le (by decide : 2060 < 2^12) (pow_le (by decide : 12 ≤ 2059))

theorem test_empty (H : Leveled) (low : p < tower floorIndex) (n : ℕ) :
    ¬ Found p n := by
  rintro ⟨a,b,c,d,e,R⟩
  obtain ⟨_,h,tail,rfl⟩ := R.project.extend H
  have len : ([a,b,c,d,e,p] ++ tail).length = 10 := h.length
  rcases tail with _|⟨s,_|⟨r,_|⟨u,_|⟨q,_|⟨_,_⟩⟩⟩⟩⟩ <;> simp at len
  exact low.not_ge (sixth_floor (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
    (s:=s) (r:=r) (u:=u) (q:=q) h)

#print axioms new_floor_strict
#print axioms test_empty

#print axioms exact_gap
#print axioms interior_floor
#print axioms sixth_floor
#print axioms mixed_floor

end LogicUnity.CrossRepo.CodexMixedDec

