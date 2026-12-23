import LogicUnity.CrossRepo.RoadCrossRootOpsNoteFast
import LogicUnity.CrossRepo.RoadCrossRootOpsChainRun

/-!
# CROSS-ROOT: runs of tapes of rank below ε₀ and the fast-growing functions

`run` is the final counter when every step of rules 3 and 4 (and every copy step) counts; `m = max k |P|`; `P` is a tape of a chain cone.

* **`CNam.run_mathlib`**: rank `x`, `ω ≤ x < ε₀`: `F'_(log x) (k+1) ≤ run + 1` and `run + 4 < F'_x (2^(m²+3m+5))`.
* **`CNam.run_power`**, `CNam.run_power_mathlib`: rank `ω^a`, `ω ≤ a < ε₀`: the index is `a` on both sides.
* **`CNam.run_log`**: every rank `x < ε₀` with `e = log x ≥ ω`: `F_e k ≤ run`, and `2^(run+4) ≤ F_(e+1) (2^(m²+3m+4))` for `m ≥ K`, `K` depending on the rank only.
* `CNam.fast_le_hardy0`: `F_u ≤ H_(ω^u)`. `power_bound`, `rank_bound`: the bounds on ordinals.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open Tm
variable {a b c d e r s x y z v : O} {i j k m n q : ℕ} {P : Pat} {g : ℕ → ℕ}

/-! ## The sequences of the names as a system on the ordinals below ε₀ -/

theorem T0_ge (h : x < ε₀) (l : IsSuccLimit x) (n : ℕ) : mf x n ≤ T0 x n :=
  (sys0.mono h l).monotone ((Nat.le_succ n).trans (CNam.idx_le n _))
theorem sysT : FSys {x : O | x < ε₀} T0 where
  down h l := l.trans_lt h
  lt h l n := sys0.lt h l _
  mono {x} h l := fun n m p => (sys0.mono h l) (by
    have : 2^(n+1) < 2^(m+1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := Nat.one_le_two_pow (n:=n+1); omega)
  sup h l p := (sys0.sup h l p).imp fun n w => w.trans_le (T0_ge h l n)
  bach {x y n} h l ly p q := (sys0.bach h l ly p q).trans ((sys0.mono (q.trans h) ly).monotone (Nat.zero_le _))

/-- The descent along `T0` passes through `mf x i + j` if the index is at least `i + j`. -/
theorem downT (h : x < ε₀) (l : IsSuccLimit x) (jk : i+j ≤ k) : ODown T0 k x (mf x i+j) := by
  have lt : mf x i+j < x := (seq_gap sys0 h l i j).trans_lt (sys0.lt h l _)
  refine odown_of sysT h (fun y ly p q => ?_) lt.le
  have hy := q.trans_lt h
  rcases q.eq_or_lt with rfl|q
  · exact ((seq_gap sys0 h l i j).trans ((sys0.mono h l).monotone jk)).trans (T0_ge h l k)
  · refine le_trans ?_ (T0_ge hy ly k)
    have a : mf x i < y := (le_self_add : _ ≤ mf x i+j).trans_lt p
    calc mf x i+j ≤ mf y 0+k := add_le_add (sys0.bach h l ly a q) (by exact_mod_cast (Nat.le_add_left j i).trans jk)
      _ ≤ mf y (0+k) := seq_gap sys0 hy ly 0 k
      _ = mf y k := by rw [Nat.zero_add]

namespace CNam
variable {u v w p : CNam}

theorem fast_T0 (h : u.ord < ε₀) (n : ℕ) : fast u n = fO T0 u.ord n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [fast_zero,ord_zero,fO_zero]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      rw [fast_succ,ord_add,ord_one,fO_succ]
      congr 1; exact funext fun m => ih v a ((lt_ord.mp a).trans h) m
    | limit =>
      have l := (u.kindC_spec _).mp k
      have a := fs_lt (limit_iff.mp k).1 n
      have e : (fs u n).ord = T0 u.ord n := fs_mathlib h k n
      rw [fast_limit k,fO_limit l (sysT.lt h l n),← e]
      exact ih _ a ((lt_ord.mp a).trans h) n

theorem hG_T0 (h : u.ord < ε₀) (l : u.ord ≤ ceilingAt (stage εF i)) (n : ℕ) : hG g (coneSeq (family epsStep i)) u.ord n = hG g T0 u.ord n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [ord_zero,hG_zero,hG_zero]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      rw [ord_add,ord_one,hG_succ,hG_succ]
      exact ih v a ((lt_ord.mp a).trans h) ((le_ord.mp a.le).trans l) _
    | limit =>
      have lu := (u.kindC_spec _).mp k
      have a := fs_lt (limit_iff.mp k).1 n
      have e : (fs u n).ord = T0 u.ord n := fs_mathlib h k n
      have f := coneSeq_fs i l k n
      rw [hG_limit lu (by rw [f]; exact lt_ord.mp a),hG_limit lu (sysT.lt h lu n),f,← e]
      exact ih _ a ((lt_ord.mp a).trans h) ((le_ord.mp a.le).trans l) _
end CNam

/-! ## `hG` along sums and powers -/

theorem hG_sum (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (n : ℕ) : hG g T0 (ω^e+r) n = hG g T0 (ω^e) (hG g T0 r n) := by
  induction r using WellFoundedLT.induction generalizing n with
  | ind r ih =>
    have rl : r < ε₀ := le_add_self.trans_lt h
    rcases ord_kinds r with rfl|⟨y,rfl⟩|l
    · rw [add_zero,hG_zero]
    · have a := lt_add_one y
      rw [← add_assoc,hG_succ,hG_succ]
      exact ih y a ((add_le_add_right a.le _).trans_lt h) (a.trans hr) _
    · have a := sysT.lt rl l n
      have ls := Ordinal.isSuccLimit_add (ω^e) l
      rw [hG_limit ls (sysT.lt h ls n),hG_limit l a,T0_add h hr l]
      exact ih _ a ((add_le_add_right a.le _).trans_lt h) (a.trans hr) _

theorem hG_mul (h : e < ε₀) : ∀ (k n : ℕ), hG g T0 (ω^e*(k:O)) n = (hG g T0 (ω^e))^[k] n
  | 0,n => by simp [hG_zero]
  | k+1,n => by
    have E : ω^e*((k+1:ℕ):O) = ω^e+ω^e*(k:O) := by rw [Nat.add_comm k 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one]
    have b : ω^e*(k:O) < ω^(e+1) := by rw [opow_add_one]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
    rw [E,hG_sum (add0 (eps0_pow h) (b.trans (eps0_pow (succ0 h)))) b,hG_mul h k,iterate_succ_apply']

theorem pow_lim (h : e ≠ 0) : IsSuccLimit ((ω:O)^e) := isSuccLimit_opow_left isSuccLimit_omega0 h
theorem hG_power (h : e < ε₀) (n : ℕ) : hG g T0 (ω^(e+1)) n = (hG g T0 (ω^e))^[2^(n+1)] (g n) := by
  have l : IsSuccLimit ((ω:O)^(e+1)) := pow_lim (lt_of_le_of_lt zero_le (lt_add_one e)).ne'
  rw [hG_limit l (sysT.lt (eps0_pow (succ0 h)) l n),T0_succ h,hG_mul h]
theorem hG_power_lim (h : e < ε₀) (l : IsSuccLimit e) (n : ℕ) : hG g T0 (ω^e) n = hG g T0 (ω^S0 e n) (g n) := by
  have l' : IsSuccLimit ((ω:O)^e) := pow_lim (lim_ne l)
  rw [hG_limit l' (sysT.lt (eps0_pow h) l' n),T0_pow h l]

/-! ## The step of the bound against `F_3` -/

theorem chainG_exp (n : ℕ) : chainG n + 4 ≤ 2^(4*n+5) := by
  have p1 : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have p0 := Nat.two_pow_pos n
  have a : 2^(n+1)*(n+1)+n+1+1 ≤ 4*(2^n*2^n) := by
    have : 2^(n+1)*(n+1) ≤ 2*(2^n*2^n) := by
      rw [pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p1)
    nlinarith
  have b : chainG n + 4 ≤ 32*((2^n*2^n)*(2^n*2^n)) := by
    unfold chainG
    have := chainS_mono a
    have q : 1 ≤ 2^n*2^n := Nat.mul_pos p0 p0
    generalize 2^n*2^n = z at *
    refine (Nat.add_le_add_right this 4).trans ?_
    unfold chainS; nlinarith
  refine b.trans (le_of_eq ?_)
  rw [show 4*n+5 = 5+(n+n+(n+n)) by omega]; simp only [pow_add]; norm_num

/-- `m ↦ 2^(m+4)`: the change of argument. -/
def up4 (m : ℕ) : ℕ := 2^(m+4)
theorem up4_ge (m : ℕ) : m+5 ≤ up4 m := by unfold up4; have := Nat.lt_two_pow_self (n:=m); rw [pow_add]; omega
theorem up4_two (n : ℕ) : 2^(n+1)+4 ≤ up4 n := by unfold up4; have := Nat.one_le_two_pow (n:=n); rw [pow_add,pow_add]; omega
theorem up4_mono : Monotone up4 := fun a b l => Nat.pow_le_pow_right (by omega) (by omega)

theorem chainG_three (n : ℕ) : up4 (chainG n) ≤ fO T0 3 (up4 n) := by
  refine le_trans (Nat.pow_le_pow_right (by omega) ((chainG_exp n).trans (Nat.pow_le_pow_right (by omega) ?_))) (fO_three (by have := up4_ge n; omega))
  unfold up4
  have : n+1 ≤ 2^n := Nat.lt_two_pow_self
  rw [pow_add]; omega

/-! ## The bound at a power of ω -/

theorem three0 (h : x < ε₀) : 3+x < ε₀ := add0 (by exact_mod_cast (natCast_lt_omega0 3).trans (omega0_lt_epsilon 0)) h
theorem F_ge (h : x < ε₀) (n : ℕ) : n < fO T0 x n := (fO_both sysT h).1 n
theorem F_mono (h : x < ε₀) : Monotone (fO T0 x) := (fO_strict sysT h).monotone
theorem F_down (h : x < ε₀) (w : ODown T0 k x v) : fO T0 v k ≤ fO T0 x k := (fO_both sysT h).2.2 v k w

theorem three_down (h : x < ε₀) (k : ℕ) (hk : 3 ≤ k) : ODown T0 k (3+x) 3 := by
  refine odown_of sysT (three0 h) (fun z lz _ q => ?_) le_self_add
  have hz := q.trans_lt (three0 h)
  have := seq_gap sysT hz lz 0 k
  refine le_trans (le_trans ?_ le_add_self) (this.trans (by rw [Nat.zero_add]))
  exact_mod_cast hk

/-- **At `ω^a`**: `2^(hG (ω^a) n + 4) ≤ F_(3+a) (2^(n+4))`. -/
theorem power_bound (h : a < ε₀) (n : ℕ) : up4 (hG chainG T0 (ω^a) n) ≤ fO T0 (3+a) (up4 n) := by
  induction a using WellFoundedLT.induction generalizing n with
  | ind a ih =>
    have three : ∀ {x : O}, x < ε₀ → ∀ n, up4 (chainG n) ≤ fO T0 (3+x) (up4 n) := fun {x} hx n =>
      (chainG_three n).trans (F_down (three0 hx) (three_down hx _ (by have := up4_ge n; omega)))
    rcases ord_kinds a with rfl|⟨b,rfl⟩|l
    · rw [opow_zero,show (1:O) = 0+1 from (zero_add _).symm,hG_succ,hG_zero]; exact three h n
    · have lb := lt_add_one b
      have hb := lb.trans h
      have h3 := three0 hb
      rw [hG_power hb,← add_assoc,fO_succ]
      have : ∀ i m, up4 ((hG chainG T0 (ω^b))^[i] m) ≤ (fO T0 (3+b))^[i] (up4 m) := by
        intro i
        induction i with
        | zero => exact fun _ => le_rfl
        | succ i jh => intro m; rw [iterate_succ_apply',iterate_succ_apply']; exact (ih b lb hb _).trans (F_mono h3 (jh m))
      refine (this _ _).trans (((F_mono h3).iterate _ (three hb n)).trans ?_)
      rw [← iterate_succ_apply]
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2^(n+1)+1 ≤ up4 n+1 by have := up4_two n; omega)
      rw [hd,Nat.add_comm _ d,Function.iterate_add_apply _ d]
      exact (Nat.le_add_right _ d).trans (CNam.iter_ge (F_ge h3) d _)
    · have la := sys0.lt h l (2^(n+1)-1+if wh a then 1 else lt0 a)
      have q : S0 a n < a := sys0.lt h l _
      have hq := q.trans h
      have h3 := three0 hq
      rw [hG_power_lim h l]
      refine (ih _ q hq _).trans ((F_mono h3 (three hq n)).trans ?_)
      rw [show (3:O)+a = a from three_add (omega0_le_of_isSuccLimit l)]
      have big := up4_two n
      have lt1 : lt0 a ≤ 1 := late_le _
      have one := Nat.one_le_two_pow (n:=n+1)
      have step : fO T0 (3+S0 a n) (fO T0 (3+S0 a n) (up4 n)) ≤ fO T0 (3+S0 a n+1) (up4 n) := by
        rw [fO_succ]
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ up4 n+1 by omega)
        rw [hd,Nat.add_comm _ d,Function.iterate_add_apply _ d]
        exact (Nat.le_add_right _ d).trans (CNam.iter_ge (F_ge h3) d _)
      refine step.trans (F_down h ?_)
      rcases le_or_gt ω (S0 a n) with w|w
      · rw [three_add w]
        have := downT (i:=2^(n+1)-1+lt0 a) (j:=1) (k:=up4 n) h l (by omega)
        rw [Nat.cast_one] at this
        exact this
      · obtain ⟨c,hc⟩ := lt_omega0.mp w
        have := downT (i:=2^(n+1)-1+lt0 a) (j:=4) (k:=up4 n) h l (by omega)
        have e : (3:O)+S0 a n+1 = mf a (2^(n+1)-1+lt0 a)+((4:ℕ):O) := by
          change _ = S0 a n + _
          rw [hc]; exact_mod_cast (show 3+c+1 = c+4 by omega)
        rw [e]; exact this

/-! ## The bound at every rank below ε₀ -/

theorem chainG_ge (n : ℕ) : n ≤ chainG n := by unfold chainG chainS; nlinarith [Nat.zero_le (2^(n+1)*(n+1))]
theorem chainG_mono : Monotone chainG := fun a b l => chainS_mono (by
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 2 > 0) (Nat.succ_le_succ l)) (Nat.succ_le_succ l)
  simp only [Nat.succ_eq_add_one] at this; omega)

theorem hG_ge (h : x < ε₀) (n : ℕ) : n ≤ hG chainG T0 x n := by
  induction x using WellFoundedLT.induction generalizing n with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|l
    · rw [hG_zero]
    · rw [hG_succ]; exact (chainG_ge n).trans (ih y (lt_add_one y) ((lt_add_one y).trans h) _)
    · have a := sysT.lt h l n
      rw [hG_limit l a]; exact (chainG_ge n).trans (ih _ a (a.trans h) _)

/-- Finitely many iterates of one function suffice, from some argument on. -/
theorem sum_bound (h : x < ε₀) (he : e < ε₀) (l : x < ω^(e+1)) : ∃ q K, ∀ n, K ≤ n → up4 (hG chainG T0 x n) ≤ (fO T0 (3+e))^[q] (up4 n) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases x0 : x = 0
    · subst x0; exact ⟨0,0,fun n _ => by rw [hG_zero]; exact le_rfl⟩
    obtain ⟨d,r,rfl,hr,-⟩ := lead_dec x0
    have hd : d < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
    have de : d ≤ e := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt l))
    have rl : r < ω^d+r := by
      refine lt_of_le_of_ne le_add_self fun z => ?_
      have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^d) (b:=r)).mp z.symm
      rw [← opow_add_one] at this; exact this.not_gt hr
    obtain ⟨q,K,H⟩ := ih r rl (rl.trans h) (rl.trans l)
    obtain ⟨N,D⟩ := odown_all sysT (three0 he) (add_le_add_right de 3)
    refine ⟨q+1,max K N,fun n hn => ?_⟩
    have hm := hG_ge (rl.trans h) n
    have um := up4_ge (hG chainG T0 r n)
    rw [hG_sum h hr,iterate_succ_apply']
    refine (power_bound hd _).trans ((F_down (three0 he) (D _ (by omega))).trans (F_mono (three0 he) (H n (by omega))))

/-- **One index more is enough for every rank**: from some argument on `2^(hG x n + 4) ≤ F_(3+e+1) (2^(n+4))` for `x < ω^(e+1)`. -/
theorem rank_bound (h : x < ε₀) (he : e < ε₀) (l : x < ω^(e+1)) : ∃ K, ∀ n, K ≤ n → up4 (hG chainG T0 x n) ≤ fO T0 (3+e+1) (up4 n) := by
  obtain ⟨q,K,H⟩ := sum_bound h he l
  refine ⟨max K q,fun n hn => (H n (by omega)).trans ?_⟩
  rw [fO_succ]
  have := up4_ge n
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show q ≤ up4 n+1 by omega)
  rw [hd,Nat.add_comm _ d,Function.iterate_add_apply _ d]
  exact (Nat.le_add_right _ d).trans (CNam.iter_ge (F_ge (three0 he)) d _)

theorem shift_le_late : ∀ o, shift o ≤ lateN o
  | .zero => le_rfl
  | .oadd a m b => by
    rw [shift,lateN]; split_ifs
    · exact late_le a
    · exact le_rfl
    · exact shift_le_late b

namespace CNam
variable {u v w p : CNam}

/-! ## Hardy functions from below -/

/-- **`F_u ≤ H_(ω^u)`** for names below ε₀. -/
theorem fast_le_hardy0 (h : u.ord < ε₀) (hp : p.ord = ω^u.ord) (n : ℕ) : fast u n ≤ hardy p n := by
  induction u using WellFoundedLT.induction generalizing p n with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      obtain rfl : p = 1 := ord_inj (by rw [hp,ord_zero,opow_zero,ord_one])
      rw [fast_zero,hardy_one]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      obtain ⟨g,hg⟩ := ord_onto (x:=ω^v.ord) ((opow_le_opow_right omega0_pos (le_ord.mp a.le)).trans_lt (hp ▸ p.ord_lt))
      have ig : Indec g := indec_pow.mpr ⟨_,hg⟩
      obtain rfl : p = g.mulW := ord_inj (by rw [ord_mulW,hp,hg,ord_add,ord_one,opow_add_one])
      have i := ih v a ((lt_ord.mp a).trans h) hg
      rw [fast_succ,hardy_mulW ig]
      refine ((fast_strict v).monotone.iterate_le_of_le i (n+1) n).trans ?_
      obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n:=n+1)).le
      rw [e,Nat.add_comm (n+1) d,Function.iterate_add_apply _ d (n+1)]
      exact Function.id_le_iterate_of_id_le (le_hardy g) d _
    | limit =>
      have l := (u.kindC_spec _).mp k
      have lp : p.kindC = .limit := (p.kindC_spec _).mpr (by change IsSuccLimit p.ord; rw [hp]; exact pow_lim (lim_ne l))
      have q : S0 u.ord n < u.ord := sys0.lt h l _
      obtain ⟨v,hv⟩ := ord_onto (q.trans u.ord_lt)
      have vu : v < u := lt_ord.mpr (by rw [hv]; exact q)
      have i := ih v vu ((lt_ord.mp vu).trans h) (p:=fs p n) (by rw [fs_pow_lim h l hp,hv]) n
      rw [hardy_limit lp,fast_limit k]
      refine le_trans (fast_down (down_entry h l (fs_mathlib h k n) hv ?_ n)) i
      -- the shift of a rank is at most the shift of an exponent
      exact Nat.add_le_add_left (shift_le_late _) _

/-- **`F_(log u) ≤ H_u`**: `v` the exponent of the first power. -/
theorem fast_log_le (h : u.ord < ε₀) (h0 : u ≠ 0) (hv : v.ord = Ordinal.log ω u.ord) (n : ℕ) : fast v n ≤ hardy u n := by
  obtain ⟨e,p,w,hp,rfl,hw,ip,q⟩ := name_dec h0
  have he : e < ε₀ := by rw [ord_add,hp] at h; exact eps0_of_pow (le_self_add.trans_lt h)
  have : Ordinal.log ω (p+w).ord = e := by
    rw [ord_add,hp]
    refine le_antisymm (Order.lt_add_one_iff.mp ((lt_opow_iff_log_lt one_lt_omega0 (by rw [← hp,← ord_add]; exact ord_ne.mp h0)).mp ?_)) ?_
    · exact isPrincipal_add_omega0_opow (e+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e)) hw
    · exact (opow_le_iff_le_log one_lt_omega0 (by rw [← hp,← ord_add]; exact ord_ne.mp h0)).mp le_self_add
  rw [this] at hv
  rw [hardy_add q]
  exact (fast_le_hardy0 (by rw [hv]; exact he) (by rw [hp,hv]) n).trans ((hardy_strict p).monotone (le_hardy w n))

/-! ## Runs of tapes -/

/-- **The run with mathlib's functions, the same index as the rank**: for a tape of a chain cone of rank `x`, `ω ≤ x < ε₀`, with `m = max k |P|`:
`F'_(log x) (k+1) ≤ run + 1` and `run + 4 < F'_x (2^(m² + 3m + 5))`. -/
theorem run_mathlib (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (inf : ω ≤ x) (h : x < ε₀) (k : ℕ) :
    fN (Ordinal.log ω x) (k+1) ≤ runK 1 1 P ⟨x,r⟩ k + 1 ∧ runK 1 1 P ⟨x,r⟩ k + 4 < fN x (2^(chainS (max k P.length)+5)) := by
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  have u0 : u ≠ 0 := ord_ne.mpr (omega0_pos.trans_le inf).ne'
  have lg : Ordinal.log ω u.ord ≤ u.ord := Ordinal.log_le_self _ _
  obtain ⟨v,hv⟩ := ord_onto (lg.trans_lt u.ord_lt)
  obtain ⟨a,b⟩ := run_chain_name w r (by rw [le_ord,ord_mulW,ord_one,one_mul]; exact inf) k
  refine ⟨?_,b.trans_lt (fast_between h inf _).2.2⟩
  have c := mathlib_le_fast (u:=v) (by rw [hv]; exact lg.trans_lt h) k
  rw [hv] at c
  exact c.trans (Nat.add_le_add_right ((fast_log_le h u0 hv k).trans a) 1)

/-- **At rank `ω^a` the index is `a` on both sides**, `ω ≤ a < ε₀`, `m = max k |P|`:
`F_a k ≤ run` and `2^(run + 4) ≤ F_a (2^(m² + 3m + 4))`. -/
theorem run_power (w : Reaches (family epsStep i) P) (r : HasRankRaw P (ω^u.ord)) (inf : ω ≤ u.ord) (h : u.ord < ε₀) (k : ℕ) :
    fast u k ≤ runK 1 1 P ⟨_,r⟩ k ∧ 2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ fast u (2^(chainS (max k P.length)+4)) := by
  obtain ⟨p,hp⟩ : ∃ p : CNam, p.ord = ω^u.ord := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  constructor
  · refine (fast_le_hardy0 h hp k).trans ?_
    have r' : HasRankRaw P p.ord := by rw [hp]; exact r
    have := (run_chain_name w r' (by rw [le_ord,ord_mulW,ord_one,one_mul,hp]; exact inf.trans (right_le_opow _ one_lt_omega0)) k).1
    simpa only [hp] using this
  · have c := run_chain w r k
    have l : p.ord ≤ ceilingAt (stage εF i) := chain_le w (by rw [hp]; exact r)
    have e := hG_T0 (g:=chainG) (by rw [hp]; exact eps0_pow h) l (chainS (max k P.length))
    rw [hp] at e
    rw [e] at c
    have d := power_bound h (chainS (max k P.length))
    rw [three_add inf] at d
    rw [fast_T0 h]
    exact (up4_mono c).trans d

/-- The same with mathlib's function: `F'_a (k+1) ≤ run + 1` and `run + 4 < F'_a (2^(2^(m² + 3m + 4) + 1))`. -/
theorem run_power_mathlib (w : Reaches (family epsStep i) P) (r : HasRankRaw P (ω^a)) (inf : ω ≤ a) (h : a < ε₀) (k : ℕ) :
    fN a (k+1) ≤ runK 1 1 P ⟨_,r⟩ k + 1 ∧ runK 1 1 P ⟨_,r⟩ k + 4 < fN a (2^(2^(chainS (max k P.length)+4)+1)) := by
  have hq : (ω:O)^a < height εF := by rw [← ord_ofTape (.path w) r]; exact ord_lt _
  obtain ⟨u,rfl⟩ := ord_onto ((right_le_opow a one_lt_omega0).trans_lt hq)
  obtain ⟨b,c⟩ := run_power w r inf h k
  refine ⟨(mathlib_le_fast h k).trans (Nat.add_le_add_right b 1),?_⟩
  exact lt_of_lt_of_le Nat.lt_two_pow_self (c.trans (fast_between h inf _).2.2.le)

/-- **At every rank the index is `log x`, with one more above**, from some argument on: for `ω ≤ e = log x`, `x < ε₀` there is a `K` that depends on the rank only, and for all tapes of rank `x` of chain cones and `m = max k |P| ≥ K`:
`F_e k ≤ run` and `2^(run + 4) ≤ F_(e+1) (2^(m² + 3m + 4))`. -/
theorem run_log (h : u.ord < ε₀) (hv : v.ord = Ordinal.log ω u.ord) (inf : ω ≤ v.ord) : ∃ K, ∀ {i : ℕ} {P : Pat} (_ : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (k : ℕ),
    fast v k ≤ runK 1 1 P ⟨_,r⟩ k ∧ (K ≤ max k P.length → 2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ fast (v+1) (2^(chainS (max k P.length)+4))) := by
  have lg : Ordinal.log ω u.ord ≤ u.ord := Ordinal.log_le_self _ _
  have vu : v.ord ≤ u.ord := hv ▸ lg
  have u0 : u ≠ 0 := ord_ne.mpr (omega0_pos.trans_le (inf.trans vu)).ne'
  have he := vu.trans_lt h
  have l : u.ord < ω^(v.ord+1) := by rw [hv,← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 _
  obtain ⟨K,H⟩ := rank_bound h he l
  refine ⟨K,fun {i P} w r k => ⟨?_,fun hK => ?_⟩⟩
  · exact (fast_log_le h u0 hv k).trans (run_chain_name w r (by rw [le_ord,ord_mulW,ord_one,one_mul]; exact inf.trans vu) k).1
  · have c := run_chain w r k
    rw [hG_T0 h (chain_le w r)] at c
    have d := H (chainS (max k P.length)) (by unfold chainS; nlinarith)
    rw [three_add inf] at d
    rw [fast_T0 (by rw [ord_add,ord_one]; exact succ0 he),ord_add,ord_one]
    exact (up4_mono c).trans d
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_mathlib
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_power_mathlib
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_log
