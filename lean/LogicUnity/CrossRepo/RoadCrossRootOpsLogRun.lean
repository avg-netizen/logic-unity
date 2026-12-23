import LogicUnity.CrossRepo.RoadCrossRootOpsCoef
import LogicUnity.CrossRepo.RoadCrossRootOpsQuot

/-!
# CROSS-ROOT: run bounds with the logarithm of the rank and no unknown constant

`mc` and `terms` as in `OpsCoef`; `mcO x`, `tmO x` are their values at the notation of the ordinal `x < ε₀`.
* **`coef_entry`**: if `v < y`, `y < ε₀` a limit, and all coefficients of `v` are at most `i`, then `v < y[i]` in mathlib's sequence. **`odown_coef`**: hence the descent
  with index `k ≥ mc v` passes through every smaller `v`.
* **`sum_bound_coef`**: `sum_bound` with explicit numbers: `terms x` iterates, for all `n` with `mc x ≤ n+2`.
* **`run_log_all`**: for every tape `P` of a chain cone of rank `x`, `0 < x < ε₀`, `e = log x`, every `k`, `m = max k |P|`:
  `F_e k ≤ run`, `2^(run+4) ≤ F_(3+e)^(|P|-2) (2^(m²+3m+4))` and `2^(run+4) ≤ F_(3+e+1) (2^(m²+3m+4))`. **`run_log_inf`**: for `e ≥ ω` the index `3+e` is `e`. No constant is
  left open. `run_log_mathlib`: with mathlib's functions, `e ≥ ω`.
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

/-! ## Coefficients of ordinals below ε₀ -/

noncomputable def mcO (x : O) : ℕ := mc (nt x).1
noncomputable def tmO (x : O) : ℕ := terms (nt x).1
theorem mcO_repr {o : ONote} (h : o.NF) : mcO o.repr = mc o := by rw [mcO,nt_eq h]
theorem tmO_repr {o : ONote} (h : o.NF) : tmO o.repr = terms o := by rw [tmO,nt_eq h]

/-- The first power and the rest. -/
theorem lead_mc (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) :
    mcO e ≤ mcO (ω^e+r) ∧ mcO r ≤ mcO (ω^e+r) ∧ tmO (ω^e+r) = tmO r+1 := by
  have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
  by_cases r0 : r = 0
  · subst r0
    have z : (nt 0).1 = 0 := nt_eq (o:=0) .zero
    rw [add_zero,mcO,mcO,mcO,tmO,tmO,nt_pow he,z]
    exact ⟨le_max_left _ _,Nat.zero_le _,rfl⟩
  · obtain ⟨a,m,b,q,w⟩ := nt_add h hr r0
    rcases w with ⟨ae,w⟩|w
    · have na : a.NF := by have := (nt r).2; rw [q] at this; exact this.fst
      have E : (nt e).1 = a := by rw [← ae]; exact nt_eq na
      simp only [mcO,tmO,q,w,E,mc,terms,PNat.add_coe,PNat.one_coe]; omega
    · simp only [mcO,tmO,q,w,mc,terms,PNat.one_coe]; omega

/-- Three in front raises the coefficients by at most three. -/
theorem mc_three (h : x < ε₀) : mcO (3+x) ≤ mcO x+3 := by
  haveI := (nt x).2
  have N : (ONote.oadd 0 3 0).NF := ONote.NF.oadd_zero _ _
  haveI := N
  have E : (3:O)+x = (ONote.oadd 0 3 0+(nt x).1).repr := by
    rw [ONote.repr_add,nt_repr h]; simp [ONote.repr]
  rw [E,mcO_repr (ONote.add_nf _ _)]
  refine (mc_aux 0 3 (0+(nt x).1)).trans ?_
  have z : mc 0 = 0 := rfl
  rw [ONote.zero_add,z]
  change max 0 (3+mcO x) ≤ _; omega

theorem oadd_lt {a s : ONote} {c : ℕ+} (h : (ONote.oadd a c s).NF) : (ONote.oadd a c s).repr < ω^a.repr*((c+1 : ℕ) : O) := by
  rw [Nat.cast_add,mul_add,Nat.cast_one,mul_one]
  exact (add_lt_add_iff_left _).mpr h.snd'.repr_lt

theorem mf_pos (hy : y < ε₀) (l : IsSuccLimit y) (i : ℕ) : 0 < mf y i := by
  obtain ⟨e,r,rfl,hr,-⟩ := lead_dec (lim_ne l)
  have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt hy)
  by_cases r0 : r = 0
  · subst r0
    rw [add_zero] at *
    rcases ord_kinds e with rfl|⟨d,rfl⟩|le'
    · exact absurd rfl (lim_exp l)
    · rw [mf_succ ((lt_add_one d).trans he)]
      exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos i)
    · rw [mf_pow he le']; exact opow_pos _ omega0_pos
  · rw [mf_add hy hr (lim_tail l r0)]; exact (opow_pos _ omega0_pos).trans_le le_self_add

/-- **An ordinal with coefficients at most `i` lies below entry `i` of every limit above it.** -/
theorem coef_entry (hy : y < ε₀) (l : IsSuccLimit y) {o : ONote} (h : o.NF) (lt : o.repr < y) (le : mc o ≤ i) : o.repr < mf y i := by
  induction y using WellFoundedLT.induction generalizing o with
  | ind y ih =>
    cases o with
    | zero => exact mf_pos hy l i
    | oadd a c s =>
      have na := h.fst
      have low := ONote.omega0_le_oadd a c s
      have mca : mc a ≤ i := (le_max_left _ _).trans le
      have mcc : (c:ℕ) ≤ i := (le_max_left _ _).trans ((le_max_right _ _).trans le)
      have mcs : mc s ≤ i := (le_max_right _ _).trans ((le_max_right _ _).trans le)
      have big := oadd_lt h
      obtain ⟨e,r,rfl,hr,-⟩ := lead_dec (lim_ne l)
      have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt hy)
      have ae : a.repr ≤ e := by
        refine Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp ((low.trans_lt lt).trans ?_))
        exact isPrincipal_add_omega0_opow (e+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e)) hr
      by_cases r0 : r = 0
      · subst r0
        rw [add_zero] at *
        rcases ord_kinds e with rfl|⟨d,rfl⟩|le'
        · exact absurd rfl (lim_exp l)
        · have ad : a.repr ≤ d := by
            refine Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (low.trans_lt lt))
          rw [mf_succ ((lt_add_one d).trans he)]
          refine big.trans_le (mul_le_mul' (opow_le_opow_right omega0_pos ad) ?_)
          exact_mod_cast Nat.succ_le_succ mcc
        · have al : a.repr < e := (opow_lt_opow_iff_right one_lt_omega0).mp (low.trans_lt lt)
          rw [mf_pow he le']
          have w := ih e (lt_pow0 he) he le' na al mca
          exact big.trans (opow_mul_lt_opow (natCast_lt_omega0 _) w)
      · have lr := lim_tail l r0
        have rl : r < ε₀ := le_add_self.trans_lt hy
        rw [mf_add hy hr lr]
        rcases ae.lt_or_eq with al|rfl
        · exact (big.trans (opow_mul_lt_opow (natCast_lt_omega0 _) al)).trans_le le_self_add
        obtain ⟨v,hv,E,mv⟩ : ∃ v : ONote, v.NF ∧ (ONote.oadd a c s).repr = ω^a.repr+v.repr ∧ mc v ≤ i := by
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ (c:ℕ) from c.pos)
          rcases j with _|j
          · exact ⟨s,h.snd,by rw [ONote.repr,hj]; simp,mcs⟩
          · refine ⟨.oadd a ⟨j+1,Nat.succ_pos j⟩ s,ONote.NF.oadd na _ h.snd',?_,?_⟩
            · change ω^a.repr*((c:ℕ):O)+s.repr = ω^a.repr+(ω^a.repr*((j+1:ℕ):O)+s.repr); rw [hj,Nat.cast_add 1,mul_add,Nat.cast_one,mul_one,add_assoc]
            · simp only [mc,PNat.mk_coe]; omega
        rw [E] at lt ⊢
        have lt' := (add_lt_add_iff_left _).mp lt
        have small : r < ω^a.repr+r := by
          refine lt_of_le_of_ne le_add_self fun z => ?_
          have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^a.repr) (b:=r)).mp z.symm
          rw [← opow_add_one] at this; exact this.not_gt hr
        exact (add_lt_add_iff_left _).mpr (ih r small rl lr hv lt' mv)

theorem coef_entryO (hy : y < ε₀) (l : IsSuccLimit y) (lt : v < y) (le : mcO v ≤ i) : v < mf y i := by
  have e := nt_repr (lt.trans hy)
  have := coef_entry hy l (nt v).2 (by rw [e]; exact lt) le
  rwa [e] at this

/-- **Every smaller ordinal is on the descent** as soon as the index reaches its largest coefficient. -/
theorem odown_coef (hx : x < ε₀) (l : v ≤ x) (hk : mcO v ≤ k) : ODown T0 k x v :=
  odown_of sysT hx (fun _ ly p q => ((coef_entryO (q.trans_lt hx) ly p hk).trans_le (T0_ge (q.trans_lt hx) ly k)).le) l

/-! ## The bounds with explicit numbers -/

/-- **`sum_bound` with numbers**: `terms x` iterates suffice, for all `n ≥ mc x - 2`. -/
theorem sum_bound_coef (h : x < ε₀) (he : e < ε₀) (l : x < ω^(e+1)) (hn : mcO x ≤ n+2) :
    up4 (hG chainG T0 x n) ≤ (fO T0 (3+e))^[tmO x] (up4 n) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases x0 : x = 0
    · subst x0
      have : tmO 0 = 0 := tmO_repr (o:=0) .zero
      rw [hG_zero,this]; exact le_rfl
    obtain ⟨d,r,rfl,hr,-⟩ := lead_dec x0
    have hd : d < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
    have de : d ≤ e := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt l))
    have rl : r < ω^d+r := by
      refine lt_of_le_of_ne le_add_self fun z => ?_
      have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^d) (b:=r)).mp z.symm
      rw [← opow_add_one] at this; exact this.not_gt hr
    obtain ⟨m1,m2,m3⟩ := lead_mc h hr
    have H := ih r rl (rl.trans h) (rl.trans l) (m2.trans hn)
    have hm := hG_ge (rl.trans h) n
    have um := up4_ge (hG chainG T0 r n)
    rw [hG_sum h hr,m3,iterate_succ_apply']
    have D := odown_coef (three0 he) (add_le_add_right de 3) (k:=up4 (hG chainG T0 r n)) ((mc_three hd).trans (by omega))
    exact (power_bound hd _).trans ((F_down (three0 he) D).trans (F_mono (three0 he) H))

theorem iter_index (he : e < ε₀) (hq : q ≤ m+1) : (fO T0 (3+e))^[q] m ≤ fO T0 (3+e+1) m := by
  rw [fO_succ]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hq
  rw [hd,Nat.add_comm _ d,Function.iterate_add_apply _ d]
  exact (Nat.le_add_right _ d).trans (CNam.iter_ge (F_ge (three0 he)) d _)

namespace CNam
variable {u v w p : CNam}

/-- Coefficients and number of terms of the rank of a tape, for its name. -/
theorem coef_ord (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (h : u.ord < ε₀) :
    mcO u.ord+2 ≤ P.length ∧ tmO u.ord+2 ≤ P.length := by
  have := coef_rows epsilon_jump (nt u.ord).2 w (by rw [nt_repr h]; exact r)
  exact ⟨this.1,this.2.2.2⟩

/-- `3 + v` as a name. -/
def three (v : CNam) : CNam := 3 • (1:CNam)+v
theorem ord_three (v : CNam) : (three v).ord = 3+v.ord := by rw [three,ord_add,ord_nat]; norm_cast
theorem three_inf (h : ω ≤ v.ord) : three v = v := ord_inj (by rw [ord_three,three_add h])

/-- **The run of every tape of a chain cone of rank `x`, `0 < x < ε₀`**, `e = log x`, `m = max k |P|`:
`F_e k ≤ run`, `2^(run+4) ≤ F_(3+e)^(|P|-2) (2^(m²+3m+4))` and `2^(run+4) ≤ F_(3+e+1) (2^(m²+3m+4))`, for every `k`. -/
theorem run_log_all (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (h : u.ord < ε₀) (u0 : u ≠ 0)
    (hv : v.ord = Ordinal.log ω u.ord) (k : ℕ) :
    fast v k ≤ runK 1 1 P ⟨_,r⟩ k ∧
    2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ (fast (three v))^[P.length-2] (2^(chainS (max k P.length)+4)) ∧
    2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ fast (three v+1) (2^(chainS (max k P.length)+4)) := by
  have lg : Ordinal.log ω u.ord ≤ u.ord := Ordinal.log_le_self _ _
  have he := (hv ▸ lg : v.ord ≤ u.ord).trans_lt h
  have l : u.ord < ω^(v.ord+1) := by rw [hv,← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 _
  have o3 := ord_three v
  obtain ⟨a,b⟩ := coef_ord w r h
  have big : P.length ≤ chainS (max k P.length) := by
    have : P.length ≤ max k P.length := le_max_right _ _
    unfold chainS; nlinarith
  have c := run_chain w r k
  rw [hG_T0 h (chain_le w r)] at c
  have d := sum_bound_coef (n:=chainS (max k P.length)) h he l (by omega)
  have F3 : fast (three v) = fO T0 (3+v.ord) := funext fun n => by rw [fast_T0 (by rw [o3]; exact three0 he),o3]
  have F4 : fast (three v+1) = fO T0 (3+v.ord+1) := funext fun n => by
    have : (three v+1).ord = 3+v.ord+1 := by rw [ord_add,ord_one,o3]
    rw [fast_T0 (by rw [this]; exact succ0 (three0 he)),this]
  have e1 := (up4_mono c).trans d
  have u4 := up4_ge (chainS (max k P.length))
  refine ⟨(fast_log_le h u0 hv k).trans (by rw [run_full]; exact steps_name ⟨i,w⟩ r k),?_,?_⟩
  · rw [F3]
    refine e1.trans ?_
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show tmO u.ord ≤ P.length-2 by omega)
    rw [hj,Nat.add_comm _ j,Function.iterate_add_apply _ j]
    exact (Nat.le_add_right _ j).trans (CNam.iter_ge (F_ge (three0 he)) j _)
  · rw [F4]
    exact e1.trans (iter_index he (by omega))

/-- **For `log x ≥ ω`: the same index `log x` on both sides**, no constant. `run_log` gave the last bound only from an unknown `K` on. -/
theorem run_log_inf (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (h : u.ord < ε₀) (hv : v.ord = Ordinal.log ω u.ord)
    (inf : ω ≤ v.ord) (k : ℕ) :
    fast v k ≤ runK 1 1 P ⟨_,r⟩ k ∧
    2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ (fast v)^[P.length-2] (2^(chainS (max k P.length)+4)) ∧
    2^(runK 1 1 P ⟨_,r⟩ k + 4) ≤ fast (v+1) (2^(chainS (max k P.length)+4)) := by
  have u0 : u ≠ 0 := ord_ne.mpr (omega0_pos.trans_le (inf.trans (hv ▸ Ordinal.log_le_self _ _))).ne'
  simpa only [three_inf inf] using run_log_all w r h u0 hv k

/-- With mathlib's functions, `e = log x ≥ ω`: `F'_e (k+1) ≤ run+1` and `run+4 < F'_(e+1) (2^(2^(m²+3m+4)+1))`. -/
theorem run_log_mathlib (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (h : x < ε₀) (inf : ω ≤ Ordinal.log ω x) (k : ℕ) :
    fN (Ordinal.log ω x) (k+1) ≤ runK 1 1 P ⟨_,r⟩ k + 1 ∧
    runK 1 1 P ⟨_,r⟩ k + 4 < fN (Ordinal.log ω x+1) (2^(2^(chainS (max k P.length)+4)+1)) := by
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  have lg : Ordinal.log ω u.ord ≤ u.ord := Ordinal.log_le_self _ _
  obtain ⟨v,hv⟩ := ord_onto (lg.trans_lt u.ord_lt)
  obtain ⟨a,-,b⟩ := run_log_inf w r h hv (by rw [hv]; exact inf) k
  have he : v.ord < ε₀ := by rw [hv]; exact lg.trans_lt h
  rw [← hv] at inf ⊢
  have e1 : (v+1).ord = v.ord+1 := by rw [ord_add,ord_one]
  have c := fast_between (u:=v+1) (by rw [e1]; exact succ0 he) (by rw [e1]; exact inf.trans (lt_add_one _).le) (2^(chainS (max k P.length)+4))
  rw [e1] at c
  exact ⟨(mathlib_le_fast he k).trans (Nat.add_le_add_right a 1),lt_of_lt_of_le Nat.lt_two_pow_self (b.trans c.2.2.le)⟩
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.odown_coef
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_log_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_log_mathlib
