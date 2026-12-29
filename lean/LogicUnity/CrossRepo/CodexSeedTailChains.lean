import LogicUnity.CrossRepo.CodexMixedDecFloor

/-!
# Uniform lower bounds for the four later seed places

An arbitrary nonempty chain based at the fourth place propagates all
the way to the first. In the unaligned case the first nonzero bit
provides a fresh doubling. In the aligned case a second scale gives
two extra quads, or supplies an intermediate triple within the chain.
-/

namespace LogicUnity.CrossRepo.CodexSeedTail

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open BOPath.Above PointerCover.Stack Mixed.Parse
open RawFrozenSuffixCopy CodexOrigins CodexMinimaNested CodexMixedDec
open CodexMinimaCrossing (seed_chains three_origins four_origins suffix_double)
local notation "seed" => BOGainLimit.gainLimit
variable {a b c d e t u v w x y z i j k m n r s p q B : ℕ}

set_option maxHeartbeats 600000


theorem lead (h : Chain d e n z) (pos : 0 < n) :
    ∃ t m, n=1+m ∧ e < t ∧ Triple d e t ∧ Chain d t m z := by
  induction h with
  | nil => omega
  | @snoc n x y h xy T ih =>
    by_cases eq : n=0
    · subst n
      cases h with
      | nil l => exact ⟨y,0,rfl,xy,T,.nil (l.trans xy)⟩
    obtain ⟨t,m,E,L,K,Q⟩ := ih (by omega)
    exact ⟨t,m+1,by omega,L,K,.snoc Q xy T⟩

theorem bonus (ci : c < i) (id : i < d) (de : d < e)
    (A : Triple c i d) (D : Triple i d e) (h : Chain d e n z)
    (pos : 0 < n) : Chain c d (2^n+1) z := by
  obtain ⟨t,m,rfl,l,T,Q⟩ := lead h pos
  have prefix' := insert_middle ci id de l A D T
  have rest := suffix_double (ci.trans id) de (D.back de A ci id le_rfl)
    (show Chain d e 1 t from .snoc (.nil de) l T) Q
  have le : 2^1 ≤ (2:ℕ)^(1+m) := pow_le (by omega)
  rw [show (2:ℕ)^(1+m)+1=3+(2^(1+m)-2^1) by omega]
  exact prefix'.append rest

theorem high_chain (S : Box p B) (L : p+4*B ≤ d) (U : d < p+256*B)
    (V : p+256*B ≤ e) (h : Chain d e n z) :
    Chain (p+4*B) e n z := by
  induction h with
  | nil l => exact .nil (L.trans_lt l)
  | snoc h l T ih => exact .snoc ih l (S.bands.1 _ _ _ L U (V.trans h.lt.2) T)

def depth (n : ℕ) := C2 (2^(2^n))
def budget (n : ℕ) := tower (2^(depth n))

theorem old_lt (n : ℕ) : liftCount (2^n) < budget n :=
  floor_monotone (Nat.lt_two_pow_self)

theorem budget_upper (n : ℕ) : budget n < liftCount (2^n+1) := by
  have inc : StrictMono C2 := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  apply floor_monotone
  apply lt_of_le_of_lt (exponent_le (depth n) (2^(2^n)) rfl)
  apply inc
  rw [pow_succ]
  have two : 1 < (2:ℕ)^(2^n) := Nat.one_lt_two_pow (Nat.two_pow_pos _).ne'
  omega

theorem exclude_chain (S : Box p B) (low : z < budget n)
    (h : Chain (p+2*B) (p+4*B) (2^n+1) z) : False :=
  (low.trans (budget_upper n)).not_ge
    ((Nat.le_mul_of_pos_right _ S.pos).trans ((Nat.le_add_left _ _).trans (S.count h)))


theorem scaled (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (chain : Chain d e n z) (pos : 0 < n) (low : z < budget n)
    (S : Box p B) (pp : p ≤ a) (ap : a < p+256*B)
    (ab : a+B ≤ b) (ba : b < a+256*B) (dv : 2*B ∣ a) :
    p = a ∧ b < a+2*B ∧ a+256*B ≤ c := by
  obtain ⟨A,ab',bc,K,_⟩ := seed_chains h
  have g := RealizeTapeGaps.triple ab' A
  have w := (double_chain A ab' bc K).count
  norm_num at w
  have wide : a+4*B ≤ d := by omega
  have top : p+256*B ≤ d := by
    by_contra! lo
    have hi := (late_gap h).2.2
    have V : p+256*B ≤ e := by omega
    obtain ⟨j,L,U,T,Q⟩ := S.frame.2.2.2
    have L' : p+4*B < e := by omega
    have M := high_chain S (by omega) lo V chain
    exact exclude_chain S low (bonus L U L' T (Q.raise U (by omega) V) M pos)
  have small (i : ℕ) (m : i ∈ [a,b,c]) (k : i < p+256*B) : i < p+2*B := by
    by_contra! lo
    have E := S.bands.2 _ _ _ lo k top (three_origins h i m)
    have v := S.pos
    have f := S.frame.2.2.1.raise (by omega) (by omega) top
    have start : Chain (p+2*B) (p+4*B) 1 d := .snoc (.nil (by omega)) (by omega) f
    have tail := double_chain E (by omega) chain.lt.1 chain
    exact exclude_chain S low (by rw [Nat.add_comm (2^n) 1];exact start.append tail)
  have a' := small a (by simp) ap
  have pd : 256*B ∣ p := by
    obtain ⟨j,_,rfl⟩ := S.exp
    have Q := S.top
    rw [show 256*2^j = 2^(8+j) by rw [pow_add]; rfl] at Q ⊢
    exact slide_iff.mp Q
  have two : 2*B ∣ p := (Nat.mul_dvd_mul_right (by decide : 2 ∣ 256) B).trans pd
  have pa : p = a := by
    by_contra ne
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (pp.lt_of_ne ne)) (Nat.dvd_sub dv two)
    omega
  subst p
  have b' := small b (by simp) ba
  exact ⟨rfl,b',le_of_not_gt (fun k => by have := small c (by simp) k; omega)⟩

theorem extra_quads (n : ℕ) : 2^(depth n) ≤ C2 (2 + 2^(2^n)) := by
  have inc : StrictMono C2 := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  exact (exponent_le (depth n) (2^(2^n)) rfl).trans (inc.monotone (by omega))

/-- There is no upper limit on the chain length in this implication. -/
theorem chain_budget (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (chain : Chain d e n z) (pos : 0 < n) : budget n ≤ z := by
  obtain ⟨A,ab,bc,_,_⟩ := seed_chains h
  obtain ⟨j,x,y⟩ := scale_exists ab
  have o := h.sorted
  simp at o
  have cd : c < d := by omega
  have Q := (gain_level h (Nat.lt_succ_self q)).1.quad (by omega)
  have tail := double_chain (three_origins h c (by simp)) cd chain.lt.1 chain
  have W := quad_chain Q ab bc cd tail
  have V : Chain b c (depth n) z := W.column A ab bc
  have long := double_chain A ab bc V
  by_contra! l
  have eq : 256^j = 2^(8*j) := by rw [pow_mul];rfl
  have dv : 2*256^j ∣ a := by
    rw [Nat.mul_comm,eq,←pow_succ]
    apply origin_bits (k:=8*j) long le_rfl l
    rw [Nat.sub_self,pow_zero,one_mul,←eq]
    omega
  obtain ⟨p,S,o',g⟩ := place a j
  have pa := (Nat.le_add_right _ _).trans o'
  obtain ⟨rfl,b',c'⟩ := scaled h chain pos l S pa g x y dv
  rcases x.eq_or_lt with rfl|lt
  · have w := ((first_pair S c').append W).count (quad_triple S.frame.1 (by have := S.pos;omega)
      (by have := S.pos;omega) (by have := S.pos;omega)) (by have := S.pos;omega) (by have := S.pos;omega)
    exact l.not_ge ((floor_monotone.monotone (extra_quads n)).trans
      ((Nat.le_add_left _ _).trans w))
  exact l.not_ge (interior_floor S lt b' c' V)

#print axioms chain_budget


def tailDepth (m : ℕ) := 2 ^ C2 (2^m)
def floorAt (m : ℕ) := budget (tailDepth m)

theorem strengthened (m : ℕ) : liftCount (liftCount m) < floorAt m := old_lt (tailDepth m)

theorem tail_chain (B : Quad d e t s) (de : d < e) (et : e < t) (ts : t < s)
    (P : Chain t s m z) : Chain d e (tailDepth m) z := by
  have L := quad_triple B ts et de
  exact double_chain L de et ((quad_chain B de et ts P).column L de et)

/-- The same law covers the four later places without unfolding any
of the large exponents at the individual instances. -/
theorem tail_price (h : Admitted seed [a,b,c,d,e,t,s,r,u,q])
    (P : Chain t s m z) : floorAt m ≤ z := by
  have o := h.sorted
  simp at o
  obtain ⟨_,_,_,⟨g,sg,gd,ge,gt⟩,_⟩ := gain_words h (Nat.lt_succ_self q)
  have B : Quad d e t s := ⟨q+1,g,by omega,sg,gd,ge,gt⟩
  exact chain_budget h (tail_chain B (by omega) (by omega) (by omega) P) (Nat.two_pow_pos _)

theorem seed_tail (h : Admitted seed [a,b,c,d,e,t,s,r,u,q]) :
    floorAt 0 ≤ s ∧ floorAt 1 ≤ r ∧ floorAt 2 ≤ u ∧ floorAt 4 ≤ q := by
  have o := h.sorted
  simp at o
  obtain ⟨_,⟨f,sf,fa,fb,_⟩,_,_,⟨y,sy,yt,ys,yr⟩,⟨g,_,ga,gb,gc⟩⟩ :=
    gain_words h (Nat.lt_succ_self q)
  have C : Quad t s r u := ⟨q+1,y,by omega,sy,yt,ys,yr⟩
  have D : Triple s u q := by
    refine (triple_iff (N:=q+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot g f,by rw [sigN_app,sf,ga],?_,?_⟩
    · have l := actN_app (q+1) g f a
      rwa [ga,fa,gb] at l
    · have l := actN_app (q+1) g f b
      rwa [gb,fb,gc] at l
  have ts : t < s := by omega
  obtain ⟨R,U,P⟩ := tail_chains ts (by omega) (by omega) (by omega) C D
  exact ⟨tail_price h (.nil ts),tail_price h R,tail_price h U,tail_price h P⟩

theorem mixed_tail {T : ℕ → Pat} {M : Mixed} {ys : List ℕ}
    (h : Admitted (M.tape T) ys) :
    floorAt 0 ≤ read ys 6 ∧ floorAt 1 ≤ read ys 7 ∧
    floorAt 2 ≤ read ys 8 ∧ floorAt 4 ≤ read ys 9 := by
  have st := CodexMinimaTransfer.restrict_seed h
  have l : (ys.take 10).length = 10 := st.length
  have pref := List.take_prefix 10 ys
  rw [←read_prefix pref (by omega : 6 < (ys.take 10).length),
    ←read_prefix pref (by omega : 7 < (ys.take 10).length),
    ←read_prefix pref (by omega : 8 < (ys.take 10).length),
    ←read_prefix pref (by omega : 9 < (ys.take 10).length)]
  generalize ys.take 10 = xs at st l ⊢
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨q,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  exact seed_tail st

#print axioms strengthened
#print axioms seed_tail
#print axioms mixed_tail


/-- The fixed canonical origin pays for one extra link. -/
def fixedFloor (m : ℕ) := liftCount (liftCount m+1)

theorem separation (m : ℕ) : floorAt m < fixedFloor m := budget_upper (tailDepth m)

theorem fixed_price (h : Admitted seed [0,1,2,4,256,t,s,r,u,q])
    (P : Chain t s m z) : fixedFloor m ≤ z := by
  have o := h.sorted
  simp at o
  obtain ⟨_,_,_,⟨g,sg,gd,ge,gt⟩,_⟩ := gain_words h (Nat.lt_succ_self q)
  have B : Quad 4 256 t s := ⟨q+1,g,by omega,sg,gd,ge,gt⟩
  have M := tail_chain B (by omega) (by omega) (by omega) P
  obtain ⟨_,A,D,_⟩ := shifted_base (p:=0) (.zero _)
  have L := bonus (c:=2) (i:=3) (d:=4) (e:=256)
    (by decide) (by decide) (by decide) A D M (Nat.two_pow_pos _)
  have C := shifted_count (p:=0) (.zero _) (n:=2^(tailDepth m)+1) L
  rw [Nat.zero_add] at C
  exact C

theorem fixed_tail (h : Admitted seed [0,1,2,4,256,t,s,r,u,q]) :
    fixedFloor 0 ≤ s ∧ fixedFloor 1 ≤ r ∧ fixedFloor 2 ≤ u ∧ fixedFloor 4 ≤ q := by
  have o := h.sorted
  simp at o
  obtain ⟨_,⟨f,sf,fa,fb,_⟩,_,_,⟨y,sy,yt,ys,yr⟩,⟨g,_,ga,gb,gc⟩⟩ :=
    gain_words h (Nat.lt_succ_self q)
  have C : Quad t s r u := ⟨q+1,y,by omega,sy,yt,ys,yr⟩
  have D : Triple s u q := by
    refine (triple_iff (N:=q+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot g f,by rw [sigN_app,sf,ga],?_,?_⟩
    · have l := actN_app (q+1) g f 0
      rwa [ga,fa,gb] at l
    · have l := actN_app (q+1) g f 1
      rwa [gb,fb,gc] at l
  have ts : t < s := by omega
  obtain ⟨R,U,P⟩ := tail_chains ts (by omega) (by omega) (by omega) C D
  exact ⟨fixed_price h (.nil ts),fixed_price h R,fixed_price h U,fixed_price h P⟩


/-- A single truncated projection below a canonical bound suffices
to refute leastness, regardless of all other coordinate minima. -/
def Under (xs : List ℕ) : Prop :=
  (6 < xs.length ∧ read xs 6 < fixedFloor 0) ∨
  (7 < xs.length ∧ read xs 7 < fixedFloor 1) ∨
  (8 < xs.length ∧ read xs 8 < fixedFloor 2) ∨
  (9 < xs.length ∧ read xs 9 < fixedFloor 4)

theorem refute_seed {xs : List ℕ} (H : Leveled) (P : Project seed xs) (cut : Under xs) :
    ¬ ∃ ys, Least seed ys := by
  intro ok
  obtain ⟨v,w,x,y,z,G⟩ := greedy_exists H
  have L := (least_iff_first G.first).mp ok
  obtain ⟨ms,A,pref⟩ := P.extend H
  have U := (pointwise_iff (L.1.length.trans A.length.symm)).mp (L.2 ms A)
  obtain ⟨h6,h7,h8,h9⟩ := fixed_tail G.admitted
  rcases cut with ⟨l,c⟩|⟨l,c⟩|⟨l,c⟩|⟨l,c⟩
  · exact c.not_ge (h6.trans ((U 6 (by simp)).trans_eq (read_prefix pref l).symm))
  · exact c.not_ge (h7.trans ((U 7 (by simp)).trans_eq (read_prefix pref l).symm))
  · exact c.not_ge (h8.trans ((U 8 (by simp)).trans_eq (read_prefix pref l).symm))
  · exact c.not_ge (h9.trans ((U 9 (by simp)).trans_eq (read_prefix pref l).symm))

open BOPath.Above.Product

theorem refute_each {xs : List ℕ} {T : ℕ → Pat} {F : K → K} {M : Mixed}
    (H : Leveled) (P : Project seed xs) (cut : Under xs)
    (g : Jumps T F) (ok : M.legal) : ¬ ∃ ys, Least (M.tape T) ys := by
  rintro ⟨_,h⟩
  exact refute_seed H P cut ⟨_,CodexMinimaTransfer.least_seed H g ok h⟩

theorem refute_all {xs : List ℕ} {F : K → K}
    (H : Leveled) (P : Project seed xs) (cut : Under xs)
    (g : Jumps epsStep F) : ¬ MainBench.MixedLeast := by
  intro all
  obtain ⟨v,w,x,y,z,G⟩ := greedy_exists H
  have steps := ((CodexMinimaTransfer.mixed_least_iff g).mp all H _ _ _ _ _ G).1
  exact refute_seed H P cut ((seed_criterion G).mpr steps)

#print axioms separation
#print axioms fixed_tail
#print axioms refute_seed
#print axioms refute_each
#print axioms refute_all

end LogicUnity.CrossRepo.CodexSeedTail

