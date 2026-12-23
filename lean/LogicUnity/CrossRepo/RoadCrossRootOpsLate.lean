import LogicUnity.CrossRepo.RoadCrossRootOpsNote

/-!
# CROSS-ROOT: the shift of the index

* `lateN : ONote → ℕ`, a program with values 0 and 1: it is 1 when the path of last exponents reaches some `T·ω` with `T = 1, ω, ω^ω, …`.
* `S0 x n`: entry `2^(n+1) - 1 + lateN` of mathlib's sequence at `x`; `E0`: the same when `x` itself is tested too.
* **`tower_law`**: with `t_0 = 0`, `t_(m+1) = ω^(t_m)`: at a limit `t_m + s`, `s ≤ ω^(t_m)`, `E0` steps in `s`. This is how a power layer over a tower steps.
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
variable {a b c d e r s t v x y : O} {i j k m n : ℕ}

/-! ## Towers and the shift, as programs on notations -/

/-- `0, 1, ω, ω^ω, …` -/
def isTow : ONote → Bool
  | .zero => true
  | .oadd a m b => m == 1 && b == .zero && isTow a
/-- `T·ω` for `T = 1, ω, ω^ω, …` -/
def whole : ONote → Bool
  | .zero => false
  | .oadd a m b => m == 1 && b == .zero && (match a.fundamentalSequence with | .inl (some a') => isTow a' | _ => false)
/-- **The shift of the index**: 1 when the path of last exponents reaches some `T·ω`, `T` a tower. -/
def lateN : ONote → ℕ
  | .zero => 0
  | .oadd a _ b => if b = .zero then (if whole a then 1 else lateN a) else lateN b

noncomputable def tt : ℕ → O
  | 0 => 0
  | m+1 => ω^tt m

theorem isTow_iff : ∀ {o : ONote}, o.NF → (isTow o = true ↔ ∃ m, o.repr = tt m)
  | .zero,_ => ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | .oadd a m b,h => by
    have ia := isTow_iff h.fst
    constructor
    · intro t
      simp only [isTow,Bool.and_eq_true,beq_iff_eq] at t
      obtain ⟨⟨rfl,rfl⟩,t⟩ := t
      obtain ⟨k,e⟩ := ia.mp t
      exact ⟨k+1,by simp [ONote.repr,e,tt]⟩
    · rintro ⟨k,e⟩
      cases k with
      | zero => exact absurd e (lt_of_lt_of_le (opow_pos _ omega0_pos) (ONote.omega0_le_oadd a m b)).ne'
      | succ k =>
        have l := ONote.omega0_le_oadd a m b
        have ak : a.repr = tt k := by
          refine le_antisymm ((opow_le_opow_iff_right one_lt_omega0).mp (l.trans_eq e)) (Order.lt_add_one_iff.mp ?_)
          refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_eq_of_lt (e.symm : (ω:O)^tt k = _) ?_)
          exact (ONote.NF.below_of_lt (lt_add_one a.repr) h).repr_lt
        have N : (ONote.oadd a 1 0).NF := by haveI := h.fst; infer_instance
        haveI := h; haveI := N
        have E : ONote.oadd a m b = .oadd a 1 0 := ONote.repr_inj.mp (by rw [e,tt,← ak]; simp [ONote.repr])
        injection E with _ e2 e3
        subst e2 e3
        simp only [isTow,ia.mpr ⟨k,ak⟩]; rfl

/-! ## The same on ordinals -/

noncomputable def wh (x : O) : Bool := whole (nt x).1
noncomputable def lt0 (x : O) : ℕ := lateN (nt x).1

theorem nt_pow (h : e < ε₀) : (nt (ω^e)).1 = .oadd (nt e).1 1 0 := by
  haveI := (nt e).2
  have N : (ONote.oadd (nt e).1 1 0).NF := inferInstance
  have E : (ω:O)^e = (ONote.oadd (nt e).1 1 0).repr := by simp [ONote.repr,nt_repr h]
  rw [E,nt_eq N]

theorem lt0_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (r0 : r ≠ 0) : lt0 (ω^e+r) = lt0 r := by
  obtain ⟨a,m,b,q,w⟩ := nt_add h hr r0
  rcases w with ⟨-,w⟩|w
  · rw [lt0,lt0,q,w]; rfl
  · rw [lt0,lt0,q,w]; rfl
theorem lt0_pow (h : e < ε₀) : lt0 (ω^e) = if wh e then 1 else lt0 e := by rw [lt0,nt_pow h]; rfl

theorem fs_succ_of (h : x+1 < ε₀) : ∃ a : ONote, (nt (x+1)).1.fundamentalSequence = .inl (some a) ∧ a.repr = x ∧ a.NF := by
  have p := (nt (x+1)).1.fundamentalSequence_has_prop
  rcases q : (nt (x+1)).1.fundamentalSequence with (_|a)|f
  · have := congrArg ONote.repr (ent_zero q); rw [nt_repr h] at this; simp at this
  · rw [q] at p
    have := p.1; rw [nt_repr h,Order.succ_eq_add_one] at this
    exact ⟨a,rfl,(one_inj this).symm,p.2 (nt (x+1)).2⟩
  · rw [q] at p; have := p.1; rw [nt_repr h] at this; exact absurd ⟨x,rfl⟩ (lim_nsucc this)

theorem late_succ : ∀ {o a : ONote}, o.fundamentalSequence = .inl (some a) → lateN o = 0 ∧ whole o = false
  | .zero,_,h => by cases h
  | .oadd a m b,_,h => by
    rcases hb : b.fundamentalSequence with (_|b')|f
    · obtain rfl := ent_zero hb
      have a0 : a = 0 := by
        rw [ONote.fundamentalSequence,hb] at h
        rcases ha : a.fundamentalSequence with (_|a')|f
        · exact ent_zero ha
        all_goals rcases q : m.natPred with _|k <;> rw [ha,q] at h <;> cases h
      subst a0
      exact ⟨rfl,by simp only [whole]; exact Bool.and_false _⟩
    · have b0 : b ≠ .zero := by rintro rfl; cases hb
      refine ⟨by rw [lateN,if_neg b0]; exact (late_succ hb).1,?_⟩
      simp only [whole]; rw [beq_false_of_ne b0]; simp
    · rw [ONote.fundamentalSequence,hb] at h; cases h

theorem lt0_succ (h : x+1 < ε₀) : lt0 (x+1) = 0 ∧ wh (x+1) = false := by
  obtain ⟨a,q,-⟩ := fs_succ_of h; exact late_succ q

theorem wh_iff (h : x < ε₀) : wh x = true ↔ ∃ m, x = ω^(tt m+1) := by
  have er := nt_repr h
  have nx := (nt x).2
  constructor
  · intro w
    rw [wh] at w
    rcases q : (nt x).1 with _|⟨a,m,b⟩
    · rw [q] at w; cases w
    rw [q] at w er nx
    simp only [whole,Bool.and_eq_true,beq_iff_eq] at w
    obtain ⟨⟨rfl,rfl⟩,w⟩ := w
    have p := a.fundamentalSequence_has_prop
    rcases ha : a.fundamentalSequence with (_|a')|f <;> rw [ha] at w p
    · cases w
    · obtain ⟨k,e⟩ := (isTow_iff (p.2 nx.fst)).mp w
      refine ⟨k,?_⟩
      rw [← er,← e,← Order.succ_eq_add_one,← p.1]; simp [ONote.repr]
    · cases w
  · rintro ⟨m,rfl⟩
    have h' := eps0_of_pow h
    obtain ⟨a,q,e,N⟩ := fs_succ_of h'
    rw [wh,nt_pow h']
    simp only [whole,q,(isTow_iff N).mpr ⟨m,e⟩]; rfl

/-! ## The shifted sequences -/

/-- Entry `2^(n+1) - 1`, or the next one if the shift is 1. -/
noncomputable def S0 (x : O) (n : ℕ) : O := mf x (2^(n+1)-1+lt0 x)
/-- The same for an exponent that is itself an exponent. -/
noncomputable def E0 (x : O) (n : ℕ) : O := mf x (2^(n+1)-1+if wh x then 1 else lt0 x)

theorem two_sub (n : ℕ) : 2^(n+1)-1+1 = 2^(n+1) := Nat.sub_add_cancel Nat.one_le_two_pow

theorem S0_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (l : IsSuccLimit r) (n : ℕ) : S0 (ω^e+r) n = ω^e + S0 r n := by
  rw [S0,S0,lt0_add h hr (lim_ne l),mf_add h hr l]
theorem S0_succ (h : e < ε₀) (n : ℕ) : S0 (ω^(e+1)) n = ω^e*((2^(n+1) : ℕ) : O) := by
  have h1 := succ0 h
  rw [S0,lt0_pow h1,(lt0_succ h1).2,(lt0_succ h1).1,mf_succ h]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero,two_sub]
theorem S0_pow (h : e < ε₀) (l : IsSuccLimit e) (n : ℕ) : S0 (ω^e) n = ω^E0 e n := by
  rw [S0,lt0_pow h,mf_pow h l,E0]

theorem tt_lt : ∀ m, tt m < ε₀
  | 0 => epsilon_pos 0
  | m+1 => eps0_pow (tt_lt m)
theorem tt_mono : StrictMono tt := strictMono_nat_of_lt_succ fun m => lt_pow0 (tt_lt m)

theorem absorb_pow (h : a < b) (k : ℕ) (hk : k ≠ 0) (x : O) : ω^a + (ω^b*(k:O)+x) = ω^b*(k:O)+x := by
  rw [← add_assoc]; congr 1
  refine Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr h) ?_
  exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero hk)

theorem S0_pos (h : x < ε₀) (l : IsSuccLimit x) (n : ℕ) : 0 < S0 x n := by
  refine lt_of_le_of_lt zero_le ((mf_props h l).2.1 (show 0 < _ from ?_))
  have := Nat.lt_two_pow_self (n:=n+1); omega

/-- **The rule for the exponents of exponents**: a limit `t_m + s` with `s ≤ ω^(t_m)` steps in `s`. -/
theorem tower_law : ∀ (m : ℕ) {s : O}, IsSuccLimit s → s ≤ ω^tt m → ∀ n, E0 (tt m+s) n = tt m + S0 s n
  | 0,s,l,u,n => by
    rw [tt,opow_zero] at u
    rcases ord_kinds s with rfl|⟨y,rfl⟩|_
    · exact absurd rfl (lim_ne l)
    · exact absurd ⟨y,rfl⟩ (lim_nsucc l)
    · exact absurd ((Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit l)).trans_le u) (lt_irrefl _)
  | m+1,s,l,u,n => by
    have ht := tt_lt (m+1)
    have hs : s < ε₀ := u.trans_lt (eps0_pow ht)
    have hts : tt (m+1)+s < ε₀ := add0 ht hs
    obtain ⟨a,r,rfl,hr,-⟩ := lead_dec (lim_ne l)
    have ha : a < ε₀ := eps0_of_pow (le_self_add.trans_lt hs)
    rcases le_or_gt a (tt m) with q|q
    · -- the tower is a proper first part
      have small : ω^a+r < ω^(tt m+1) := by
        refine lt_of_lt_of_le ?_ (opow_le_opow_right omega0_pos (add_le_add_left q 1))
        exact isPrincipal_add_omega0_opow (a+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one a)) hr
      have nw : wh (tt (m+1)+(ω^a+r)) = false := by
        rw [Bool.eq_false_iff]; intro w
        obtain ⟨k,e⟩ := (wh_iff hts).mp w
        have lo : tt (m+1) < ω^(tt k+1) := by rw [← e]; exact lt_add_of_pos_right _ (lt_of_le_of_ne zero_le (lim_ne l).symm)
        have hi : ω^(tt k+1) < (ω:O)^(tt m+1) := by
          rw [← e]; exact isPrincipal_add_omega0_opow (tt m+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)) small
        have lo := (opow_lt_opow_iff_right one_lt_omega0).mp (lo : (ω:O)^tt m < _)
        have hi := (opow_lt_opow_iff_right one_lt_omega0).mp hi
        exact absurd (Order.lt_add_one_iff.mp hi) (not_le.mpr lo)
      have := S0_add (e:=tt m) hts small l n
      rw [E0,nw]; exact this
    · -- the tower is absorbed
      have ab : ∀ x, tt (m+1)+(ω^a+x) = ω^a+x := fun x => by simpa [tt] using absorb_pow q 1 one_ne_zero x
      rw [ab]
      by_cases r0 : r = 0
      · subst r0
        rw [add_zero] at *
        have am : a ≤ tt (m+1) := (opow_le_opow_iff_right one_lt_omega0).mp u
        rcases ord_kinds a with rfl|⟨b,rfl⟩|la
        · exact absurd rfl (lim_exp l)
        · have hb : b < ε₀ := (lt_add_one b).trans ha
          rw [S0_succ hb]
          rcases (Order.lt_add_one_iff.mp q).eq_or_lt with rfl|q
          · rw [E0,(wh_iff hs).mpr ⟨m,rfl⟩,mf_succ hb,if_pos rfl,two_sub,tt]
            rw [Nat.add_comm (2^(n+1)) 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one]
          · have nw : wh (ω^(b+1)) = false := by
              rw [Bool.eq_false_iff]; intro w
              obtain ⟨k,e⟩ := (wh_iff hs).mp w
              have e := one_inj ((opow_right_inj one_lt_omega0).mp e)
              rw [e] at q
              have b2 : b < tt (m+1) := (lt_add_one b).trans_le am
              rw [e] at b2
              have := tt_mono.lt_iff_lt.mp q; have := tt_mono.lt_iff_lt.mp b2; omega
            have := S0_succ hb n
            rw [E0,nw]
            have w : mf (ω^(b+1)) (2^(n+1)-1+lt0 (ω^(b+1))) = ω^b*((2^(n+1) : ℕ) : O) := this
            simp only [Bool.false_eq_true,if_false]
            rw [w]
            simpa [tt] using (absorb_pow q (2^(n+1)) (by positivity) 0).symm
        · have nw : wh (ω^a) = false := by
            rw [Bool.eq_false_iff]; intro w
            obtain ⟨k,e⟩ := (wh_iff hs).mp w
            exact lim_nsucc la ⟨_,(opow_right_inj one_lt_omega0).mp e⟩
          have up : tt m < E0 a n := by
            have e := Ordinal.add_sub_cancel_of_le q.le
            have d0 : a-tt m ≠ 0 := by intro z; rw [z,add_zero] at e; exact q.ne e
            have ld := lim_tail (e ▸ la) d0
            have hd : a-tt m ≤ ω^tt m := (Ordinal.sub_le_self _ _).trans am
            have := tower_law m ld hd n
            rw [e] at this
            rw [this]; exact lt_add_of_pos_right _ (S0_pos ((Ordinal.sub_le_self _ _).trans_lt ha) ld n)
          have := S0_pow ha la n
          rw [E0,nw]
          have w : mf (ω^a) (2^(n+1)-1+lt0 (ω^a)) = ω^E0 a n := this
          simp only [Bool.false_eq_true,if_false]
          rw [w,this]
          simpa [tt] using (absorb_pow up 1 one_ne_zero 0).symm
      · have lr := lim_tail l r0
        have nw : wh (ω^a+r) = false := by
          rw [Bool.eq_false_iff]; intro w
          obtain ⟨k,e⟩ := (wh_iff hs).mp w
          have lo : (ω:O)^a < ω^(tt k+1) := by rw [← e]; exact lt_add_of_pos_right _ (lt_of_le_of_ne zero_le (Ne.symm r0))
          have hi : ω^(tt k+1) < (ω:O)^(a+1) := by
            rw [← e]; exact isPrincipal_add_omega0_opow (a+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)) hr
          have lo := (opow_lt_opow_iff_right one_lt_omega0).mp lo
          have hi := (opow_lt_opow_iff_right one_lt_omega0).mp hi
          exact absurd (Order.lt_add_one_iff.mp hi) (not_le.mpr lo)
        have := S0_add hs hr lr n
        rw [E0,nw]
        have w : mf (ω^a+r) (2^(n+1)-1+lt0 (ω^a+r)) = ω^a + S0 r n := this
        simp only [Bool.false_eq_true,if_false]
        rw [w,this,ab]

theorem tt_succ (h : 1 ≤ m) : IsSuccLimit (tt (m+1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tower_law
