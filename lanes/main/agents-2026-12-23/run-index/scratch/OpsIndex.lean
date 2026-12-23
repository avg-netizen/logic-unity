import LogicUnity.CrossRepo.RoadCrossRootOpsCoefFun
import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx

/-!
# CROSS-ROOT: the exact index of runs at ranks with a finite exponent

`run_log_all` gives `F_e k ≤ run` and the index `3+e` above, for ranks `x < ε₀` with `log x = e`. For finite `e ≥ 1` the index is `e+1` on both sides:
* **`CNam.run_index`**: every tape `P` of a chain cone of rank `ω^e`, `e ≥ 1`, every `k`, `m = max k |P|`: `run ≤ F_(e+1)^6 (m)` (six iterates), every step counted. `CNam.run_index_all`: for all
  ranks `x` with `log x = e`: `4·|P|` iterates.
* **`CNam.run_index_low`**: `F_(e+1) k ≤ run` for `e ≥ 2`, already if only rule 3 counts. At `e = 1` the least value is `k + 2^(k+1)`. `CNam.run_index_sharp`: no fixed number of iterates of `F_e` is enough.
* `run_chainN`: the literal tapes of rank `ω^e` run by the recursion `G_0 k = k+1`, `G_(e+1) k = G_e^[2^(k+1)] (k+d)`: with `k+1` copies in place of `2^(k+1)` and `d = 0` this is `F_e`.
The bound: between two calls of a limit tape there are at most `|P|` drops, each after a stretch of copy steps; together they cost two exponentials in `m` once, and not an exponential for each drop.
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
open RawFrozenSuffixCopy RawIsolatedProduct
variable {a b e r x y z : O} {d i j k m n t K N S : ℕ} {P Q W : Pat} {g : ℕ → ℕ}

/-! ## Ranks below ω^ω as `ω·y + n` -/

theorem ww_lt : (ω:O)^(ω:O) < ε₀ := eps0_pow (omega0_lt_epsilon 0)
theorem om_mul (hy : y < ω^(ω:O)) : ω*y < ω^(ω:O) := by
  have h := mul_lt_mul_of_pos_left hy omega0_pos
  rwa [← opow_one_add,one_add_omega0] at h
theorem om_pow (e : O) : (ω:O)*ω^e = ω^(1+e) := (opow_one_add _ _).symm
theorem om_tail (h : r < ω^(e+1)) : ω*r < ω^(1+e+1) := by
  have := mul_lt_mul_of_pos_left h (omega0_pos : (0:O) < ω)
  rwa [om_pow,← add_assoc] at this
theorem exp_fin (h : (ω:O)^e < ω^(ω:O)) : ∃ n : ℕ, e = n := lt_omega0.mp ((opow_lt_opow_iff_right one_lt_omega0).mp h)
theorem fin_comm (n : ℕ) : (1:O)+n = n+1 := by exact_mod_cast Nat.add_comm 1 n

theorem om_lim (h : y ≠ 0) : IsSuccLimit ((ω:O)*y) := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.mpr h)

/-- The sequence of `ω·(y+1)`. -/
theorem seq_succ (h : y+1 < ω^(ω:O)) (n : ℕ) : T0 (ω*(y+1)) n = ω*y+((2^(n+1) : ℕ) : O) := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    obtain ⟨e,r,eq,hr,-⟩ := lead_dec (lt_of_le_of_lt zero_le (lt_add_one y)).ne'
    have low : (ω:O)^e < ω^(ω:O) := (by rw [eq]; exact le_self_add : ω^e ≤ y+1).trans_lt h
    obtain ⟨m,rfl⟩ := exp_fin low
    rcases ord_kinds r with rfl|⟨s,rfl⟩|l
    · rw [add_zero] at eq
      have m0 : (m:O) = 0 := by
        by_contra q
        exact lim_nsucc (pow_lim (e:=(m:O)) q) ⟨y,eq.symm⟩
      rw [m0,opow_zero] at eq
      obtain rfl : y = 0 := one_inj (by rw [eq,zero_add])
      have := T0_succ (e:=0) (epsilon_pos 0) n
      rw [zero_add,opow_one,opow_zero,one_mul] at this
      rw [zero_add,mul_one,mul_zero,zero_add,this]
    · rw [← add_assoc] at eq
      obtain rfl := one_inj eq
      have sl : s < ω^(m:O)+s := by
        have : s < ω^((m:O)+1) := (lt_add_one s).trans hr
        refine lt_of_le_of_ne le_add_self fun z => ?_
        have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^(m:O)) (b:=s)).mp z.symm
        rw [← opow_add_one] at this; exact this.not_gt ‹_›
      have hs : s+1 < ω^(ω:O) := (by rw [add_assoc]; exact le_add_self : s+1 ≤ ω^(m:O)+s+1).trans_lt h
      have big := (om_mul h).trans ww_lt
      rw [add_assoc,mul_add,om_pow] at big ⊢
      rw [T0_add big (om_tail hr) (om_lim (lt_of_le_of_lt zero_le (lt_add_one s)).ne'),ih s sl hs,mul_add,om_pow,add_assoc]
    · exact absurd ⟨y,eq.symm⟩ (lim_nsucc (Ordinal.isSuccLimit_add _ l))

/-- The sequence of `ω·y` for a limit `y`. -/
theorem seq_lim (h : y < ω^(ω:O)) (l : IsSuccLimit y) (n : ℕ) : T0 (ω*y) n = ω*T0 y n := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    obtain ⟨e,r,rfl,hr,-⟩ := lead_dec (lim_ne l)
    have low : (ω:O)^e < ω^(ω:O) := (le_self_add).trans_lt h
    obtain ⟨m,rfl⟩ := exp_fin low
    by_cases r0 : r = 0
    · subst r0
      rw [add_zero] at l h ⊢
      cases m with
      | zero => rw [Nat.cast_zero] at l; exact absurd rfl (lim_exp l)
      | succ m =>
        have hm : (m:O) < ε₀ := (natCast_lt_omega0 m).trans (omega0_lt_epsilon 0)
        rw [om_pow,Nat.cast_succ,← add_assoc,T0_succ hm,T0_succ (add0 (one_lt_omega0.trans (omega0_lt_epsilon 0)) hm),← mul_assoc,om_pow]
    · have lr := lim_tail l r0
      have rl : r < ω^(m:O)+r := by
        refine lt_of_le_of_ne le_add_self fun z => ?_
        have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^(m:O)) (b:=r)).mp z.symm
        rw [← opow_add_one] at this; exact this.not_gt hr
      have big := (om_mul h).trans ww_lt
      rw [T0_add (h.trans ww_lt) hr lr,mul_add,mul_add,om_pow] at *
      rw [T0_add big (om_tail hr) (om_lim r0),ih r rl (le_add_self.trans_lt h) lr]

/-- In a chain cone the sequence is `T0`. -/
theorem seq_T0 (h : x < ε₀) (hx : x ≤ ceilingAt (stage εF i)) (l : IsSuccLimit x) (n : ℕ) : coneSeq (family epsStep i) x n = T0 x n := by
  obtain ⟨u,rfl⟩ := CNam.ord_onto (hx.trans_lt (by
    obtain ⟨P,w,r⟩ := realize_of_le_rank (rootAt epsilon_jump i).2 le_rfl
    rw [← CNam.ord_ofTape (.path w) r]; exact CNam.ord_lt _))
  have k := (u.kindC_spec .limit).mpr l
  rw [CNam.coneSeq_fs i hx k n]; exact CNam.fs_mathlib h k n

/-! ## The run between two calls -/

/-- One stretch of copy steps and one drop. -/
def oneDrop (m : ℕ) : ℕ := chainS m+1
/-- Everything up to the next call of a limit tape. -/
def toCall (m : ℕ) : ℕ := oneDrop^[m+1] m
/-- One call and everything up to the next one. -/
def callStep (m : ℕ) : ℕ := toCall (callB 1 m)

theorem oneDrop_mono : Monotone oneDrop := fun _ _ l => Nat.succ_le_succ (chainS_mono l)
theorem lt_oneDrop (m : ℕ) : m < oneDrop m := by unfold oneDrop chainS; nlinarith
theorem drops_mono (l : m ≤ n) (h : j ≤ k) : oneDrop^[j] m ≤ oneDrop^[k] n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm j d,Function.iterate_add_apply _ d j]
  exact ((oneDrop_mono.iterate j) l).trans ((Nat.le_add_right _ d).trans (CNam.iter_ge lt_oneDrop d _))
theorem toCall_mono : Monotone toCall := fun _ _ l => drops_mono l (Nat.succ_le_succ l)
theorem callStep_mono : Monotone callStep := fun _ _ l => toCall_mono (callB_mono l)
theorem le_callB (m : ℕ) : m ≤ callB 1 m := by unfold callB; omega
theorem le_callStep (m : ℕ) : m ≤ callStep m :=
  (le_callB m).trans ((Nat.le_add_right _ _).trans (CNam.iter_ge lt_oneDrop _ _))

/-- **The run with one charge for each call**: rank `ω·y + n`, `y < ω^ω`. -/
theorem run_fin (hy : y < ω^(ω:O)) (w : Reaches (family epsStep i) P) (ex : ω*y+(n:O) = x) (r : HasRankRaw P x) (hk : k ≤ m) (hP : P.length ≤ m) :
    runK 1 1 P ⟨x,r⟩ k ≤ hG callStep T0 y (oneDrop^[n+1] m) := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  induction y using WellFoundedLT.induction generalizing P n k m x with
  | ind y ihy =>
  induction n using Nat.strong_induction_on generalizing P k m x with
  | _ n ihn =>
  have y0 : y < ε₀ := hy.trans ww_lt
  have B := fun v => hG_both (g:=callStep) sysT callStep_mono le_callStep (x:=v)
  obtain ⟨c1,c2⟩ := stretch_chain w ⟨x,r⟩
  obtain ⟨cs,g,q⟩ := stopT_spec ⟨x,r⟩ r
  rw [run_stretch ⟨x,r⟩ k,iterate_succ_apply]
  have a : k+1*stretch P ⟨x,r⟩ + 1 ≤ oneDrop m := by unfold oneDrop chainS; nlinarith
  have b : (stopT P ⟨x,r⟩).length + 1 ≤ oneDrop m := by
    have := Nat.mul_le_mul hP hP
    unfold oneDrop chainS; omega
  generalize k+1*stretch P ⟨x,r⟩ = K at a ⊢
  generalize oneDrop m = S at a b ⊢
  have key : ∀ (N : Pat) (rN : Ranked N), Raw.case N ≠ .M ∧ Raw.case N ≠ .del → Reaches (family epsStep i) N → HasRankRaw N x → N.length+1 ≤ S →
      runK 1 1 N rN K ≤ hG callStep T0 y (oneDrop^[n] S) := by
    intro N rN cs wN q b
    have hN := h.reached wN
    have up : ∀ j, S ≤ oneDrop^[j] S := fun j => (Nat.le_add_right _ _).trans (CNam.iter_ge lt_oneDrop j S)
    cases c : Raw.case N with
    | M => exact absurd c cs.1
    | del => exact absurd c cs.2
    | zero =>
      have x0 := hasRankRaw_unique q (.zero c)
      rw [x0] at ex
      have yz : y = 0 := by
        by_contra z
        have := (mul_pos omega0_pos (pos_iff_ne_zero.mpr z)).trans_le (le_self_add (a:=ω*y) (b:=(n:O)))
        exact this.ne' ex
      subst yz
      rw [(run_zero rN c K).2,hG_zero]
      exact (Nat.le_succ K).trans (a.trans (up n))
    | successor =>
      have e : rawStep N 0 = some N.dropLast := by simp [rawStep,c]
      obtain ⟨z,rz⟩ := (hN.child e).ranked
      obtain rfl := hasRankRaw_unique q (.succ c rz)
      cases n with
      | zero =>
        rw [Nat.cast_zero,add_zero] at ex
        have yz : y ≠ 0 := by rintro rfl; rw [mul_zero] at ex; exact (lt_of_le_of_lt zero_le (lt_add_one z)).ne ex
        exact absurd ⟨z,ex⟩ (lim_nsucc (om_lim yz))
      | succ n =>
        rw [Nat.cast_succ,← add_assoc] at ex
        obtain rfl := one_inj ex
        rw [(run_next rN ⟨_,rz⟩ (by rw [c]; decide) (rstep_succ c K)).2]
        exact ihn n (Nat.lt_succ_self n) (wN.trans (.call ⟨0,e⟩)) rfl rz a (by rw [List.length_dropLast]; omega)
    | limit =>
      have lx := limit_rank hN c q
      obtain rfl : n = 0 := by
        cases n with
        | zero => rfl
        | succ n => exact absurd ⟨ω*y+(n:O),by rw [← ex,Nat.cast_succ,add_assoc]⟩ (lim_nsucc lx)
      rw [Nat.cast_zero,add_zero] at ex
      subst ex
      obtain ⟨Q,e,rQ,l⟩ := cone_call h wN c q K
      rw [seq_T0 ((om_mul hy).trans ww_lt) ((literal_rank_spectrum rR).mp ⟨N,wN,q⟩) lx] at rQ
      have wQ := wN.trans (.call ⟨K,e⟩)
      have rows := call_rows c e
      have p := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : K+1 ≤ S+1)) (by omega : N.length+1 ≤ S+1)
      have q1 : Q.length ≤ callB 1 S := by unfold callB; omega
      have q2 : K+1 ≤ callB 1 S := by unfold callB; omega
      have q3 : 2^(K+1) ≤ callB 1 S := by
        have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : K+1 ≤ S+1)
        have : 2^(S+1)*1 ≤ 2^(S+1)*(S+1) := Nat.mul_le_mul_left _ (by omega)
        unfold callB; omega
      rw [(run_next rN ⟨_,rQ⟩ (by rw [c]; decide) (rstep_lim c e)).2,Function.iterate_zero_apply]
      rcases ord_kinds y with rfl|⟨v,rfl⟩|ly
      · rw [mul_zero] at lx; exact absurd rfl (lim_ne lx)
      · rw [seq_succ hy] at rQ
        have lv := lt_add_one v
        rw [hG_succ]
        have H := ihy v lv (lv.trans hy) wQ rfl rQ q2 q1
        exact H.trans ((B v (lv.trans y0)).1 (drops_mono le_rfl (Nat.succ_le_succ q3)))
      · rw [seq_lim hy ly] at rQ
        have lK := sysT.lt y0 ly K
        have lS := sysT.lt y0 ly S
        have H := ihy _ lK (lK.trans hy) (n:=0) (m:=callB 1 S) wQ (by rw [Nat.cast_zero,add_zero]) rQ q2 q1
        rw [hG_limit ly lS]
        have e0 : runK 1 1 Q ⟨_,rQ⟩ (K+1) ≤ hG callStep T0 (T0 y K) (oneDrop^[0+1] (callB 1 S)) := H
        refine e0.trans (((B _ (lK.trans y0)).1 (drops_mono le_rfl (Nat.succ_le_succ (Nat.zero_le (callB 1 S))))).trans ?_)
        refine (B _ (lS.trans y0)).2 _ _ ?_
        have := odown_seq (j:=0) (k:=callStep S) sysT y0 ly (n:=K) (y:=T0 y S) (by simpa using (sysT.mono y0 ly).monotone (by omega : K ≤ S)) lS (Nat.zero_le _)
        change ODown T0 (callStep S) _ _
        simpa using this
  exact key _ _ cs (w.trans g) q b

/-! ## The step against `F_2` -/

/-- `F_(i+2)` as a function on numbers. -/
noncomputable def FF (i : ℕ) : ℕ → ℕ := fO T0 ((i+2 : ℕ) : O)
theorem fin0 (i : ℕ) : (i:O) < ε₀ := (natCast_lt_omega0 i).trans (omega0_lt_epsilon 0)
theorem FF_ge (i n : ℕ) : n < FF i n := F_ge (fin0 _) n
theorem FF_mono (i : ℕ) : Monotone (FF i) := F_mono (fin0 _)
theorem FF_succ (i n : ℕ) : FF (i+1) n = (FF i)^[n+1] n := by
  unfold FF; rw [show ((i+1+2 : ℕ):O) = ((i+2:ℕ):O)+1 by norm_cast]; exact fO_succ _
theorem FF_zero (n : ℕ) : FF 0 n + 1 = 2^(n+1)*(n+1) := by unfold FF; rw [Nat.zero_add]; exact_mod_cast fO_two (s:=T0) n
theorem FF_le_iter (p : 1 ≤ q) (i n : ℕ) : FF i n ≤ (FF i)^[q] n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_comm 1 d,Function.iterate_add_apply _ d 1]
  exact (Nat.le_add_right _ d).trans (CNam.iter_ge (FF_ge i) d _)
theorem FF_iter (h : j ≤ k) (l : m ≤ n) (i : ℕ) : (FF i)^[j] m ≤ (FF i)^[k] n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm j d,Function.iterate_add_apply _ d j]
  exact (((FF_mono i).iterate j) l).trans ((Nat.le_add_right _ d).trans (CNam.iter_ge (FF_ge i) d _))
theorem FF_up (h : i ≤ j) (n : ℕ) : FF i n ≤ FF j n := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih => rw [Nat.succ_eq_add_one,FF_succ]; exact ih.trans (FF_le_iter (Nat.succ_le_succ (Nat.zero_le _)) j n)
theorem FF_up_iter (h : i ≤ j) (k n : ℕ) : (FF i)^[k] n ≤ (FF j)^[k] n := (FF_mono i).iterate_le_of_le (FF_up h) k n

theorem drops_bound (j m : ℕ) : oneDrop^[j] m + 2 ≤ (m+2)^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',pow_succ,pow_mul]
    generalize oneDrop^[j] m = z at ih ⊢
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    unfold oneDrop chainS; nlinarith
/-- **Everything between two calls costs two iterates of `F_2`.** -/
theorem toCall_FF (m : ℕ) : toCall m ≤ (FF 0)^[2] m := by
  have a := drops_bound (m+1) m
  have b : (m+2)^(2^(m+1)) ≤ 2^(FF 0 m+1) := by
    have : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left this _).trans (le_of_eq ?_)
    rw [← pow_mul,FF_zero,Nat.mul_comm]
  have c := FF_zero (FF 0 m)
  have d := FF_ge 0 m
  have : 2^(FF 0 m+1)*1 ≤ 2^(FF 0 m+1)*(FF 0 m+1) := Nat.mul_le_mul_left _ (by omega)
  change toCall m ≤ FF 0 (FF 0 m)
  unfold toCall; omega
theorem callB_FF (h : 1 ≤ m) : callB 1 m ≤ (FF 0)^[2] m := by
  have a := FF_zero m
  have c := FF_zero (FF 0 m)
  have p : 4 ≤ 2^(m+1) := by obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; have := Nat.one_le_two_pow (n:=d); rw [show 1+d+1 = d+2 by omega,pow_add]; omega
  have q : 4*(m+1) ≤ 2^(m+1)*(m+1) := Nat.mul_le_mul_right _ p
  have r : 2*(FF 0 m+1) ≤ 2^(FF 0 m+1)*(FF 0 m+1) := Nat.mul_le_mul_right _ (by rw [pow_succ]; have := Nat.one_le_two_pow (n:=FF 0 m); omega)
  change callB 1 m ≤ FF 0 (FF 0 m)
  unfold callB; omega
theorem callStep_FF (h : 1 ≤ m) : callStep m ≤ (FF 0)^[4] m := by
  have a := callB_FF h
  have b := toCall_FF (callB 1 m)
  refine b.trans ?_
  rw [show 4 = 2+2 from rfl,Function.iterate_add_apply]
  exact ((FF_mono 0).iterate 2) a

theorem hG_low (h : x < ε₀) (n : ℕ) : n ≤ hG callStep T0 x n := by
  induction x using WellFoundedLT.induction generalizing n with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|l
    · rw [hG_zero]
    · rw [hG_succ]; exact (le_callStep n).trans (ih y (lt_add_one y) ((lt_add_one y).trans h) _)
    · have a := sysT.lt h l n
      rw [hG_limit l a]; exact (le_callStep n).trans (ih _ a (a.trans h) _)

/-- **At `ω^i`: four iterates of `F_(i+2)`.** -/
theorem power_FF (i : ℕ) (p : 1 ≤ n) : hG callStep T0 (ω^(i:O)) n ≤ (FF i)^[4] n := by
  induction i generalizing n with
  | zero =>
    rw [Nat.cast_zero,opow_zero,show (1:O) = 0+1 from (zero_add _).symm,hG_succ,hG_zero]
    exact callStep_FF p
  | succ i ih =>
    rw [Nat.cast_succ,hG_power (fin0 i)]
    have it : ∀ j m, 1 ≤ m → (hG callStep T0 (ω^(i:O)))^[j] m ≤ (FF i)^[4*j] m := by
      intro j
      induction j with
      | zero => exact fun _ _ => le_rfl
      | succ j jh =>
        intro m hm
        have l1 := hG_low (eps0_pow (fin0 i)) m
        rw [iterate_succ_apply,Nat.mul_succ,Function.iterate_add_apply]
        exact (jh _ (hm.trans l1)).trans (((FF_mono i).iterate _) (ih hm))
    have s := it (2^(n+1)) _ (p.trans (le_callStep n))
    have t := (callStep_FF p).trans (FF_up_iter (Nat.zero_le i) 4 n)
    refine (s.trans (((FF_mono i).iterate _) t)).trans ?_
    rw [← Function.iterate_add_apply]
    -- the number of iterates is below `F_2 (F_2 n)`
    have e1 := FF_zero n
    have e2 := FF_zero (FF 0 n)
    have z4 : 4 ≤ 2^(n+1) := by obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p; have := Nat.one_le_two_pow (n:=d); rw [show 1+d+1 = d+2 by omega,pow_add]; omega
    have z2 : 2^(n+1)*2 ≤ 2^(n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
    have big : 4*2^(n+1)+4 ≤ FF 0 (FF 0 n) := by
      have f : FF 0 n + 1 ≤ 2^(FF 0 n) := Nat.lt_two_pow_self
      have g : 2^(FF 0 n+1)*(FF 0 n+1) = 2*(2^(FF 0 n)*(FF 0 n+1)) := by rw [pow_succ]; ring
      have g2 : (FF 0 n+1)*(FF 0 n+1) ≤ 2^(FF 0 n)*(FF 0 n+1) := Nat.mul_le_mul_right _ f
      generalize FF 0 n = v at *
      generalize 2^(n+1) = z at *
      nlinarith
    have up2 : FF 0 (FF 0 n) ≤ (FF (i+1))^[2] n := FF_up_iter (Nat.zero_le (i+1)) 2 n
    have ge2 : n ≤ (FF (i+1))^[2] n := (Nat.le_add_right _ _).trans (CNam.iter_ge (FF_ge _) 2 n)
    refine (FF_iter (i:=i) (k:=(FF (i+1))^[2] n+1) (by omega) ge2).trans ?_
    rw [← FF_succ,← iterate_succ_apply' (FF (i+1)) 2 n]
    exact FF_iter (by omega) le_rfl _

/-- Below `ω^(i+1)`: four iterates for each term. -/
theorem rank_FF (h : y < ω^((i:O)+1)) (p : 1 ≤ N) : hG callStep T0 y N ≤ (FF i)^[4*tmO y] N := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    by_cases y0 : y = 0
    · subst y0
      have : tmO 0 = 0 := tmO_repr (o:=0) .zero
      rw [hG_zero,this]; exact le_rfl
    have he := h.trans (eps0_pow (succ0 (fin0 i)))
    obtain ⟨d,r,rfl,hr,-⟩ := lead_dec y0
    have di : d ≤ i := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt h))
    obtain ⟨c,rfl⟩ := lt_omega0.mp (di.trans_lt (natCast_lt_omega0 i))
    have rl : r < ω^(c:O)+r := by
      refine lt_of_le_of_ne le_add_self fun z => ?_
      have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^(c:O)) (b:=r)).mp z.symm
      rw [← opow_add_one] at this; exact this.not_gt hr
    have H := ih r rl (rl.trans h)
    have low := hG_low (rl.trans he) N
    rw [hG_sum he hr,(lead_mc he hr).2.2,Nat.mul_succ,Nat.add_comm _ 4,Function.iterate_add_apply]
    refine (power_FF c (p.trans low)).trans ((FF_up_iter (by exact_mod_cast di) 4 _).trans (((FF_mono i).iterate 4) H))

/-- The number of terms of `ω·y + n`. -/
theorem terms_om (hy : y < ω^(ω:O)) (n : ℕ) : tmO (ω*y+(n:O)) = tmO y+n := by
  have z : tmO 0 = 0 := tmO_repr (o:=0) .zero
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    by_cases y0 : y = 0
    · subst y0
      clear ih
      rw [mul_zero,zero_add,z,Nat.zero_add]
      induction n with
      | zero => rw [Nat.cast_zero,z]
      | succ n jh =>
        have h1 : (ω:O)^(0:O)+(n:O) < ε₀ := by rw [opow_zero]; exact add0 (one_lt_omega0.trans (omega0_lt_epsilon 0)) (fin0 n)
        have := (lead_mc h1 (by rw [zero_add,opow_one]; exact natCast_lt_omega0 n)).2.2
        rw [opow_zero] at this
        rw [show ((n+1:ℕ):O) = 1+(n:O) by exact_mod_cast Nat.add_comm n 1,this,jh]
    obtain ⟨d,r,rfl,hr,-⟩ := lead_dec y0
    obtain ⟨c,rfl⟩ := exp_fin (le_self_add.trans_lt hy)
    have rl : r < ω^(c:O)+r := by
      refine lt_of_le_of_ne le_add_self fun z => ?_
      have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^(c:O)) (b:=r)).mp z.symm
      rw [← opow_add_one] at this; exact this.not_gt hr
    have tail : ω*r+(n:O) < ω^(1+(c:O)+1) := isPrincipal_add_omega0_opow _ (om_tail hr) ((natCast_lt_omega0 n).trans_le (by
      nth_rw 1 [← opow_one (ω:O)]
      exact opow_le_opow_right omega0_pos (by rw [add_assoc]; exact le_self_add)))
    have big : ω^(1+(c:O))+(ω*r+(n:O)) < ε₀ := by
      rw [← add_assoc,← om_pow,← mul_add]; exact add0 ((om_mul hy).trans ww_lt) (fin0 n)
    rw [mul_add,om_pow,add_assoc,(lead_mc big tail).2.2,ih r rl (rl.trans hy),(lead_mc (hy.trans ww_lt) hr).2.2]
    omega

/-- Every ordinal below ω^ω is `ω·y + n`, and `y < ω^i` if it is below `ω^(i+1)`. -/
theorem om_div (h : x < ω^(ω:O)) : ∃ (y : O) (n : ℕ), x = ω*y+(n:O) ∧ y < ω^(ω:O) ∧ ∀ i : ℕ, x < ω^((i:O)+1) → y < ω^(i:O) := by
  obtain ⟨n,hn⟩ := lt_omega0.mp (mod_lt x omega0_ne_zero)
  have e : x = ω*(x/ω)+(n:O) := by rw [← hn,div_add_mod]
  refine ⟨x/ω,n,e,(div_le_of_le_mul (le_mul_right x omega0_pos)).trans_lt h,fun i hi => ?_⟩
  rw [← fin_comm,← om_pow] at hi
  exact (lt_mul_iff_div_lt omega0_ne_zero).mp hi

namespace CNam
variable {u v p : CNam}

theorem fast_FF (i : ℕ) : fast ((i+2) • (1:CNam)) = FF i := funext fun n => by
  have : ((i+2) • (1:CNam)).ord = ((i+2 : ℕ) : O) := ord_nat _
  rw [fast_T0 (by rw [this]; exact fin0 _),this]; rfl

/-! ## The runs -/

/-- **Upper bound at rank `ω^e`, `e = i+1 ≥ 1`**: six iterates of `F_(e+1)` at `m = max k |P|`. Every step counts. -/
theorem run_index (w : Reaches (family epsStep j) P) (r : HasRankRaw P (ω^((i+1 : ℕ):O))) (k : ℕ) :
    runK 1 1 P ⟨_,r⟩ k ≤ (fast ((i+2) • (1:CNam)))^[6] (max k P.length) := by
  have ex : ω*ω^(i:O)+((0:ℕ):O) = ω^((i+1 : ℕ):O) := by rw [Nat.cast_zero,add_zero,om_pow,fin_comm]; norm_cast
  have two := ((rootAt epsilon_jump j).1.reached w).valid.starts.length_le
  have p : 1 ≤ max k P.length := (by decide : 1 ≤ base.length).trans (two.trans (le_max_right _ _))
  have a := run_fin (m:=max k P.length) ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 i)) w ex r (le_max_left _ _) (le_max_right _ _)
  have b : oneDrop^[0+1] (max k P.length) ≤ (FF i)^[2] (max k P.length) :=
    (drops_mono le_rfl (by omega)).trans ((toCall_FF _).trans (FF_up_iter (Nat.zero_le i) 2 _))
  have c := power_FF i (n:=oneDrop^[0+1] (max k P.length)) (p.trans (lt_oneDrop _).le)
  rw [fast_FF,show 6 = 4+2 from rfl,Function.iterate_add_apply]
  exact a.trans (c.trans (((FF_mono i).iterate 4) b))

/-- **Upper bound at every rank below `ω^(e+1)`, `e = i+1 ≥ 1`**: `4·|P|` iterates of `F_(e+1)`, and `F_(e+2)` at `4·m`. -/
theorem run_index_all (w : Reaches (family epsStep j) P) (r : HasRankRaw P x) (h : x < ω^((i+2 : ℕ):O)) (k : ℕ) :
    runK 1 1 P ⟨_,r⟩ k ≤ (fast ((i+2) • (1:CNam)))^[4*P.length] (max k P.length) ∧ runK 1 1 P ⟨_,r⟩ k ≤ fast ((i+3) • (1:CNam)) (4*max k P.length) := by
  obtain ⟨y,n,ex,hy,H⟩ := om_div (h.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)))
  have hi := H (i+1) (by convert h using 2; norm_cast)
  have two := ((rootAt epsilon_jump j).1.reached w).valid.starts.length_le
  have p : 1 ≤ max k P.length := (by decide : 1 ≤ base.length).trans (two.trans (le_max_right _ _))
  have hx : x < ε₀ := h.trans (eps0_pow (fin0 _))
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  have t := (coef_ord w r hx).2
  rw [ex,terms_om hy] at t
  have a := run_fin (m:=max k P.length) hy w ex.symm r (le_max_left _ _) (le_max_right _ _)
  have b : oneDrop^[n+1] (max k P.length) ≤ (FF i)^[2] (max k P.length) :=
    (drops_mono le_rfl (by have := le_max_right k P.length; omega)).trans ((toCall_FF _).trans (FF_up_iter (Nat.zero_le i) 2 _))
  have c := rank_FF (i:=i) (N:=oneDrop^[n+1] (max k P.length)) (by convert hi using 2; norm_cast) (p.trans ((Nat.le_add_right _ _).trans (CNam.iter_ge lt_oneDrop _ _)))
  have d : runK 1 1 P ⟨_,r⟩ k ≤ (FF i)^[4*tmO y+2] (max k P.length) := by
    rw [Function.iterate_add_apply]; exact a.trans (c.trans (((FF_mono i).iterate _) b))
  have m2 : P.length ≤ max k P.length := le_max_right _ _
  rw [fast_FF,show i+3 = (i+1)+2 from rfl,fast_FF,FF_succ]
  exact ⟨d.trans (FF_iter (by omega) le_rfl i),d.trans (FF_iter (by omega) (by omega) i)⟩

/-! ## The bound from below -/

theorem hPow_ge (e n : ℕ) : n ≤ hPow e n := by rw [← hardy_powW]; exact le_hardy _ n
theorem hPow_mono (e : ℕ) : Monotone (hPow e) := by rw [← hardy_powW]; exact (hardy_strict _).monotone
theorem hPow_one (n : ℕ) : hPow 1 n = n+2^(n+1) := by rw [← hardy_powW]; exact (congrArg (hardy · n) rfl).trans (hardy_omega n)

/-- **`F_(e+1) ≤ H_(ω^e)`** for finite `e = i+2 ≥ 2`, at every argument. -/
theorem index_pow (i n : ℕ) : FF (i+1) n ≤ hPow (i+2) n := by
  have more : ∀ {f : ℕ → ℕ} (_ : ∀ n, n ≤ f n) {j k : ℕ} (_ : j ≤ k) (n : ℕ), f^[j] n ≤ f^[k] n := by
    intro f hf j k h n
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm j d,Function.iterate_add_apply _ d j]
    exact Function.id_le_iterate_of_id_le hf d _
  induction i generalizing n with
  | zero =>
    have two : ∀ m, FF 0 m ≤ (hPow 1)^[2] m := fun m => by
      have e := FF_zero m
      change FF 0 m ≤ hPow 1 (hPow 1 m)
      rw [hPow_one,hPow_one]
      have a : m+1 ≤ 2^(2^(m+1)) := (Nat.lt_two_pow_self (n:=m)).trans_le (Nat.pow_le_pow_right (by omega) ((Nat.le_succ m).trans (Nat.lt_two_pow_self (n:=m+1)).le))
      have b : 2^(m+2^(m+1)+1) = 2^(m+1)*2^(2^(m+1)) := by rw [← pow_add]; congr 1; omega
      have := Nat.mul_le_mul_left (2^(m+1)) a
      calc FF 0 m ≤ 2^(m+1)*(m+1) := by rw [← e]; exact Nat.le_succ _
        _ ≤ 2^(m+2^(m+1)+1) := this.trans_eq b.symm
        _ ≤ _ := Nat.le_add_left _ _
    rw [FF_succ,hPow]
    refine ((FF_mono 0).iterate_le_of_le two (n+1) n).trans ?_
    rw [← Function.iterate_mul]
    refine more (hPow_ge 1) ?_ n
    have := Nat.lt_two_pow_self (n:=n)
    rw [pow_succ]; omega
  | succ i ih =>
    rw [FF_succ,hPow]
    exact ((FF_mono _).iterate_le_of_le ih (n+1) n).trans (more (hPow_ge _) (Nat.lt_two_pow_self (n:=n+1)).le n)

/-- **Lower bound at every rank `x` with `log x = e`**: `F_(e+1) k ≤ run` for `e = i+2 ≥ 2`, and `k + 2^(k+1) ≤ run` for `e = 1`; already when only rule 3 counts,
and hence when every step counts. -/
theorem run_index_low (w : Reaches (family epsStep j) P) (r : HasRankRaw P x) (k : ℕ) :
    (∀ i : ℕ, ω^((i+2 : ℕ):O) ≤ x → x < ω^((i+3 : ℕ):O) → fast ((i+3) • (1:CNam)) k ≤ runK 0 0 P ⟨_,r⟩ k) ∧
    (ω ≤ x → x < ω^(2:O) → k+2^(k+1) ≤ runK 0 0 P ⟨_,r⟩ k) ∧ runK 0 0 P ⟨_,r⟩ k ≤ runK 1 1 P ⟨_,r⟩ k := by
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  have key : ∀ e : ℕ, ω^(e:O) ≤ u.ord → u.ord < ω^((e:O)+1) → hPow e k ≤ hardy u k := by
    intro e a b
    have u0 : u ≠ 0 := ord_ne.mpr ((opow_pos _ omega0_pos).trans_le a).ne'
    obtain ⟨d,p,v,hp,rfl,hv,ip,q⟩ := name_dec u0
    have : d = e := by
      rw [ord_add,hp] at a b
      refine le_antisymm (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt b))) ?_
      exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (a.trans_lt
        (isPrincipal_add_omega0_opow (d+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one d)) hv)))
    obtain rfl : p = powW e := ord_inj (by rw [hp,ord_powW,this])
    rw [hardy_add q,hardy_powW]
    exact hPow_mono e (le_hardy v k)
  rw [run_name ⟨j,w⟩ r]
  refine ⟨fun i a b => ?_,fun a b => ?_,?_⟩
  · rw [show i+3 = (i+1)+2 from rfl,fast_FF]
    exact (index_pow i k).trans (key (i+2) a (by convert b using 2; norm_cast))
  · rw [← hPow_one]
    exact key 1 (by rwa [Nat.cast_one,opow_one]) (by rwa [Nat.cast_one,one_add_one_eq_two])
  · rw [run_full]; exact steps_name ⟨j,w⟩ r k
/-- **So the index `e` is not enough**, `e = i+2`: no fixed number `q` of iterates of `F_e` bounds the runs from `k ≥ q`. -/
theorem run_index_sharp (w : Reaches (family epsStep j) P) (r : HasRankRaw P (ω^((i+2 : ℕ):O))) (h : q ≤ k) :
    (fast ((i+2) • (1:CNam)))^[q] k < runK 0 0 P ⟨_,r⟩ k := by
  refine lt_of_lt_of_le ?_ ((run_index_low w r k).1 i le_rfl ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.lt_succ_self _)))
  rw [show i+3 = (i+1)+2 from rfl,fast_FF,fast_FF,FF_succ,iterate_succ_apply']
  exact (FF_iter h le_rfl i).trans_lt (FF_ge i _)
end CNam

/-! ## The literal tapes -/

/-- The run of the literal tape of rank `ω^e`; rule 4 raises the counter by `d`. -/
def runPow (d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k+1
  | e+1, k => (runPow d e)^[2^(k+1)] (k+d)

theorem chain_ptr (e : ℕ) : stem ++ chainN (e+1) = omegaPointer (Above.leaf++chainN e) := by
  have l : slot (chainN e) = 4+e := by rw [slot,List.length_append,chainN_len,show stem.length = 3 from rfl]; omega
  rw [← CNam.initial_omega,chainN_succ,initial,l]

/-- **The runs of the literal tapes, exactly**, for every way of counting. -/
theorem run_chainN (e : ℕ) (r : Ranked (stem++chainN e)) (k : ℕ) : runK t d (stem++chainN e) r k = runPow d e k := by
  induction e generalizing k with
  | zero => exact run_stem r k
  | succ e ih =>
    have h := chain_root e
    have r' : Ranked (omegaPointer (Above.leaf++chainN e)) := chain_ptr e ▸ r
    have a : runK t d (stem++chainN (e+1)) r k = runK t d (omegaPointer (Above.leaf++chainN e)) r' k := by congr 1; exact chain_ptr e
    rw [a,run_pointer (D:=Above.leaf++chainN e) (by rw [List.length_append]; exact Nat.add_pos_left (by decide) _) h.valid h.stable (chain_iso e) ⟨_,chain_rank e⟩ r' k,runPow]
    congr 2; exact funext fun m => ih ⟨_,chain_rank e⟩ m
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_index
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_index_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_index_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_index_sharp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_chainN
