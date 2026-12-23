import LogicUnity.CrossRepo.RoadCrossRootOpsNoteLaw

/-!
# CROSS-ROOT: `fast` and `ONote.fastGrowing`

`F'` is mathlib's function (`i` iterates at successors, `F'_x 0 = 0` there), `F` that of the names (`n+1` iterates). For all names `u < ε₀` and all `n`:

* **`CNam.mathlib_le_fast`**: `F'_u (n+1) ≤ F_u n + 1`. `CNam.fast_finite`: equality for finite `u`.
* **`CNam.fast_le_mathlib`**: `2^(F_u n + 1) ≤ F'_(1+u) (2^(n+1))`. **`CNam.fast_between`**, `CNam.fast_note`: for `u ≥ ω` the index is `u` on both sides.
* `CNam.fast_omega_ge`: `F'_ω (2^(n+1) - 2) ≤ F_ω n` for `n ≥ 1`: at ω an exponential change of the argument is needed.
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
variable {a b c d e r s x y z v : O} {i j k m n : ℕ}

/-! ## mathlib's function on ordinals -/

/-- `ONote.fastGrowing` at the notation of `x`. -/
noncomputable def fN (x : O) : ℕ → ℕ := ONote.fastGrowing (nt x).1
theorem fN_repr {o : ONote} (N : o.NF) : fN o.repr = ONote.fastGrowing o := by rw [fN,nt_eq N]
theorem nt_zero : (nt 0).1 = 0 := nt_eq (o:=0) ONote.NF.zero
theorem fN_zero (n : ℕ) : fN 0 n = n+1 := by rw [fN,nt_zero,ONote.fastGrowing_zero]
theorem fN_succ (h : x < ε₀) (n : ℕ) : fN (x+1) n = (fN x)^[n] n := by
  obtain ⟨a,q,e,N⟩ := fs_succ_of (succ0 h)
  rw [fN,ONote.fastGrowing_succ _ q,← e,fN_repr N]
theorem fN_limit (h : x < ε₀) (l : IsSuccLimit x) (n : ℕ) : fN x n = fN (mf x n) n := by
  obtain ⟨f,q⟩ := ent_lim (o:=(nt x).1) (by rwa [nt_repr h])
  have p := (nt x).1.fundamentalSequence_has_prop
  rw [q] at p
  rw [mf,ent_inr q,fN,ONote.fastGrowing_limit _ q,fN_repr ((p.2.1 n).2.2 (nt x).2)]

theorem iter_grow {f : ℕ → ℕ} (h : ∀ n, 1 ≤ n → n < f n) : ∀ k n, 1 ≤ n → n+k ≤ f^[k] n
  | 0,_,_ => le_rfl
  | k+1,n,l => by
    rw [iterate_succ_apply']
    have a := iter_grow h k n l
    have := h (f^[k] n) (by omega)
    omega

theorem iter_strict {f : ℕ → ℕ} (h : ∀ n, 1 ≤ n → n < f n) (m : ∀ a b, 1 ≤ a → a < b → f a < f b) : ∀ k a b, 1 ≤ a → a < b → f^[k] a < f^[k] b
  | 0,_,_,_,l => l
  | k+1,a,b,o,l => by
    rw [iterate_succ_apply,iterate_succ_apply]
    exact iter_strict h m k _ _ (by have := h a o; omega) (m a b o l)

/-- **Larger than the argument, strictly increasing, and monotone along the descent**, for arguments from 1 on. -/
theorem fN_both (hx : x < ε₀) : (∀ n, 1 ≤ n → n < fN x n) ∧ (∀ a b, 1 ≤ a → a < b → fN x a < fN x b) ∧ ∀ v k, 1 ≤ k → ODown mf k x v → fN v k ≤ fN x k := by
  have h := sys0
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · refine ⟨fun n _ => by rw [fN_zero]; omega,fun a b _ l => by rw [fN_zero,fN_zero]; omega,fun v n _ w => ?_⟩
      rw [le_antisymm (w.le h hx) zero_le]
    · have a := lt_add_one y
      have hy := a.trans hx
      obtain ⟨g,t,r⟩ := ih y a hy
      refine ⟨fun n o => ?_,fun a b o l => ?_,fun v n o w => ?_⟩
      · rw [fN_succ hy]; have := iter_grow g n n o; omega
      · rw [fN_succ hy,fN_succ hy]
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt l
        have q := iter_strict g t a a (a+d+1) o l
        rw [show a+d+1 = d+1+a by omega,Function.iterate_add_apply]
        rw [show a+d+1 = d+1+a by omega] at q
        have := iter_grow g (d+1) ((fN y)^[a] (d+1+a)) (by omega)
        omega
      · rcases w.cases_head with rfl|⟨c,e|⟨l,_⟩,w⟩
        · exact le_rfl
        · obtain rfl := one_inj e
          obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' o
          rw [fN_succ hy,iterate_succ_apply]
          have := iter_grow g n (fN y (n+1)) (by have := g (n+1) o; omega)
          exact (r v _ o w).trans (by omega)
        · exact absurd ⟨y,rfl⟩ (lim_nsucc l)
    · have a := h.lt hx lx
      have i := fun n => ih _ (a n) ((a n).trans hx)
      have st : ∀ n, 1 ≤ n → fN x n < fN x (n+1) := fun n o => by
        rw [fN_limit hx lx,fN_limit hx lx]
        refine ((i n).2.1 _ _ o (Nat.lt_succ_self n)).trans_le ((i (n+1)).2.2 _ _ (by omega) ?_)
        have := odown_seq (j:=0) (k:=n+1) h hx lx (n:=n) (by simpa using (h.mono hx lx).monotone (Nat.le_succ n)) (a (n+1)) (Nat.zero_le _)
        simpa using this
      refine ⟨fun n o => by rw [fN_limit hx lx]; exact (i n).1 n o,fun a b o l => ?_,fun v n o w => ?_⟩
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt l
        clear l
        induction d with
        | zero => exact st a o
        | succ d jh => exact jh.trans (st _ (by omega))
      · rcases w.cases_head with rfl|⟨c,e|⟨_,rfl⟩,w⟩
        · exact le_rfl
        · exact absurd ⟨c,e⟩ (lim_nsucc lx)
        · rw [fN_limit hx lx]; exact (i n).2.2 v n o w
theorem fN_le (hx : x < ε₀) (o : 1 ≤ m) (l : m ≤ n) : fN x m ≤ fN x n := by
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  · exact ((fN_both hx).2.1 m n o l).le

namespace CNam
variable {u v w p : CNam}

theorem idx_le (n σ : ℕ) : n+1 ≤ 2^(n+1)-1+σ := by have := Nat.lt_two_pow_self (n:=n+1); omega

/-- Between two entries of mathlib's sequence the descent of names, with any index, passes through the lower one. -/
theorem down_entry (h : x < ε₀) (l : IsSuccLimit x) (hv : v.ord = mf x i) (hw : w.ord = mf x j) (ij : i ≤ j) (n : ℕ) : Down n w v := by
  have wx : w.ord < x := by rw [hw]; exact sys0.lt h l j
  refine down_of (fun y a b => ?_) (le_ord.mpr (by rw [hv,hw]; exact (sys0.mono h l).monotone ij))
  have yx : y.ord < x := (le_ord.mp b).trans_lt wx
  have hy := yx.trans h
  cases k : y.kindC with
  | zero => rw [zero_iff.mp k] at a; exact absurd a (not_lt.mpr (zero_le' _))
  | succ =>
    obtain ⟨z,rfl⟩ := succ_iff.mp k
    rw [fs_succ]; exact lt_succ.mp a
  | limit =>
    have ly := (y.kindC_spec _).mp k
    rw [le_ord,fs_mathlib hy k,hv]
    exact (sys0.bach h l ly (hv ▸ lt_ord.mp a) yx).trans ((sys0.mono hy ly).monotone (Nat.zero_le _))

/-- **Lower bound**: `F'_u (n+1) ≤ F_u n + 1` for every name below ε₀. -/
theorem mathlib_le_fast (h : u.ord < ε₀) (n : ℕ) : fN u.ord (n+1) ≤ fast u n + 1 := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [ord_zero,fN_zero,fast_zero]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      have hv := (lt_ord.mp a).trans h
      rw [ord_add,ord_one,fN_succ hv,fast_succ]
      have : ∀ i m, (fN v.ord)^[i] (m+1) ≤ (fast v)^[i] m + 1 := by
        intro i
        induction i with
        | zero => exact fun _ => le_rfl
        | succ i jh =>
          intro m
          rw [iterate_succ_apply',iterate_succ_apply']
          have := iter_grow (fN_both hv).1 i (m+1) (by omega)
          exact (fN_le hv (by omega) (jh m)).trans (ih v a hv _)
      exact this (n+1) n
    | limit =>
      have l := (u.kindC_spec _).mp k
      have q := sys0.lt h l (n+1)
      obtain ⟨v,hv⟩ := ord_onto (q.trans u.ord_lt)
      have vu : v < u := lt_ord.mpr (by rw [hv]; exact q)
      rw [fN_limit h l,fast_limit k,← hv]
      refine (ih v vu (by rw [hv]; exact q.trans h) n).trans (Nat.add_le_add_right (fast_down ?_) 1)
      exact down_entry h l hv (fs_mathlib h k n) (idx_le n _) n

/-- **For finite indices the two hierarchies are the same up to a shift by 1**: `F_i n + 1 = F'_i (n+1)`. -/
theorem fast_finite (i : ℕ) (n : ℕ) : fast (i • (1:CNam)) n + 1 = fN (i:O) (n+1) := by
  induction i generalizing n with
  | zero => rw [zero_nsmul,fast_zero,Nat.cast_zero,fN_zero]
  | succ i ih =>
    have hi : (i:O) < ε₀ := (natCast_lt_omega0 i).trans (omega0_lt_epsilon 0)
    rw [succ_nsmul,fast_succ,Nat.cast_succ,fN_succ hi]
    have : ∀ j m, (fast (i • (1:CNam)))^[j] m + 1 = (fN (i:O))^[j] (m+1) := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j jh => intro m; rw [iterate_succ_apply',iterate_succ_apply',← jh,ih]
    exact this (n+1) n

theorem sh0_omega : sh0 ω = 0 := by
  have := sh0_pow (e:=1) (one_lt_omega0.trans (omega0_lt_epsilon 0))
  rw [opow_one] at this
  rw [this,show (1:O) = 0+1 from (zero_add _).symm]
  exact (lt0_succ (succ0 (epsilon_pos 0))).1

/-- One more than the entry is still below the next entry. -/
theorem one_down (h : x < ε₀) (l : IsSuccLimit x) (n : ℕ) : ODown mf (2^(n+1)) x (1+mf x (2^(n+1)-1+sh0 x)) := by
  set j := 2^(n+1)-1+sh0 x with hj
  have N1 := Nat.one_le_two_pow (n:=n+1)
  have N2 : 2 ≤ 2^(n+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=n); omega
  have jN : j ≤ 2^(n+1) := by have := sh0_le x; omega
  rcases le_or_gt ω (mf x j) with q|q
  · rw [show (1:O)+mf x j = mf x j by simpa using natCast_add_of_omega0_le q 1]
    exact odown_step sys0 h l jN
  · obtain ⟨c,hc⟩ := lt_omega0.mp q
    have s0 : sh0 x = 0 := by
      rcases (omega0_le_of_isSuccLimit l).eq_or_lt with w|w
      · rw [← w]; exact sh0_omega
      · have b := sys0.bach h l isSuccLimit_omega0 q w
        have m0 : mf (ω:O) 0 = 1 := by
          have := mf_succ (epsilon_pos 0) 0
          rwa [zero_add,opow_one,opow_zero,one_mul,Nat.cast_one] at this
        rw [m0] at b
        by_contra ne
        have j2 : 2 ≤ j := by have := sh0_le x; omega
        have c0 := (sys0.mono h l) (show 0 < 1 by omega)
        have c1 := (sys0.mono h l) (show 1 < j by omega)
        have : (1:O) ≤ mf x 1 := Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le c0)
        exact absurd (this.trans_lt c1) (not_lt.mpr b)
    have e : (1:O)+mf x j = mf x j+((1:ℕ):O) := by rw [hc]; exact_mod_cast Nat.add_comm 1 c
    rw [e]
    have j1 : j+1 = 2^(n+1) := by omega
    refine .head (.inr ⟨l,rfl⟩) (odown_seq sys0 h l ?_ (sys0.lt h l _) N1)
    rw [← j1]; exact seq_gap sys0 h l j 1

/-- **Upper bound**: `2^(F_u n + 1) ≤ F'_(1+u) (2^(n+1))` for every name below ε₀. -/
theorem fast_le_mathlib (h : u.ord < ε₀) (n : ℕ) : 2^(fast u n+1) ≤ fN (1+u.ord) (2^(n+1)) := by
  have one0 : (1:O) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon 0)
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      have : ∀ i m, (fN 0)^[i] m = m+i := by
        intro i; induction i with
        | zero => exact fun _ => rfl
        | succ i jh => intro m; rw [iterate_succ_apply',jh,fN_zero]; omega
      rw [fast_zero,ord_zero,add_zero,show (1:O) = 0+1 from (zero_add _).symm,fN_succ (epsilon_pos 0),this,pow_succ 2 (n+1)]
      omega
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      have hv := (lt_ord.mp a).trans h
      have h1 := add0 one0 hv
      have g := (fN_both h1).1
      rw [ord_add,ord_one,← add_assoc,fN_succ h1,fast_succ]
      have : ∀ i m, 2^((fast v)^[i] m+1) ≤ (fN (1+v.ord))^[i] (2^(m+1)) := by
        intro i
        induction i with
        | zero => exact fun _ => le_rfl
        | succ i jh =>
          intro m
          rw [iterate_succ_apply',iterate_succ_apply']
          exact (ih v a hv _).trans (fN_le h1 Nat.one_le_two_pow (jh m))
      refine (this (n+1) n).trans ?_
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n:=n+1)).le
      have p := Nat.one_le_two_pow (n:=n+1)
      generalize 2^(n+1) = N at *
      subst hd
      rw [Nat.add_comm (n+1) d,Function.iterate_add_apply _ d (n+1)]
      have q := iter_grow g (n+1) (d+(n+1)) (by omega)
      have := iter_grow g d ((fN (1+v.ord))^[n+1] (d+(n+1))) (by omega)
      omega
    | limit =>
      have l := (u.kindC_spec _).mp k
      have q := fs_lt (limit_iff.mp k).1 n
      have hq := (lt_ord.mp q).trans h
      rw [fast_limit k]
      refine (ih _ q hq n).trans ?_
      rw [show (1:O)+u.ord = u.ord by simpa using natCast_add_of_omega0_le (omega0_le_of_isSuccLimit l) 1,fs_mathlib h k]
      exact (fN_both h).2.2 _ _ Nat.one_le_two_pow (one_down h l n)

/-- **From ω on the index is the same**: `F'_u (n+1) - 1 ≤ F_u n < F'_u (2^(n+1))`. -/
theorem fast_between (h : u.ord < ε₀) (inf : ω ≤ u.ord) (n : ℕ) : fN u.ord (n+1) ≤ fast u n + 1 ∧ 2^(fast u n+1) ≤ fN u.ord (2^(n+1)) ∧ fast u n < fN u.ord (2^(n+1)) := by
  have a := fast_le_mathlib h n
  rw [show (1:O)+u.ord = u.ord by simpa using natCast_add_of_omega0_le inf 1] at a
  exact ⟨mathlib_le_fast h n,a,lt_of_lt_of_le (by have := Nat.lt_two_pow_self (n:=fast u n+1); omega) a⟩

/-- The same with mathlib's function at a notation and the program `ofN`. -/
theorem fast_note {o : ONote} (N : o.NF) (inf : ω ≤ o.repr) (n : ℕ) :
    ONote.fastGrowing o (n+1) ≤ fast (ofN o) n + 1 ∧ 2^(fast (ofN o) n+1) ≤ ONote.fastGrowing o (2^(n+1)) := by
  have e := ord_ofN N
  have := fast_between (u:=ofN o) (by rw [e]; exact note_lt ⟨o,N⟩) (by rw [e]; exact inf) n
  rw [e,fN_repr N] at this
  exact ⟨this.1,this.2.1⟩

/-- **An exponential argument is needed at ω**: `F'_ω (2^(n+1) - 2) ≤ F_ω n`. -/
theorem fast_omega_ge (p : 1 ≤ n) : fN ω (2^(n+1)-2) ≤ fast (1:CNam).mulW n := by
  have e0 := omega0_lt_epsilon 0
  have hf : ∀ i : ℕ, (i:O) < ε₀ := fun i => (natCast_lt_omega0 i).trans e0
  have mo : ∀ i, mf (ω:O) i = ((i+1 : ℕ):O) := fun i => by
    have := mf_succ (epsilon_pos 0) i
    rwa [zero_add,opow_one,opow_zero,one_mul] at this
  have dn : ∀ (d i k : ℕ), ODown mf k ((i+d : ℕ):O) (i:O) := by
    intro d i k
    induction d with
    | zero => exact .refl
    | succ d ih => exact .head (.inl (by rw [← Nat.add_assoc,Nat.cast_succ])) ih
  have N4 : 2*n+2 ≤ 2^(n+1) := by have := Nat.lt_two_pow_self (n:=n); rw [pow_succ]; omega
  rw [fN_limit e0 isSuccLimit_omega0,mo,fast_limit (kind_mulW indec_one.1),fs_mulW_indec indec_one]
  have f := fast_finite (2^(n+1)) n
  obtain ⟨M,hM⟩ : ∃ M, 2^(n+1) = M+3+1 := ⟨2^(n+1)-4,by omega⟩
  rw [hM] at f ⊢
  have hm := hf (M+3)
  rw [Nat.cast_succ (M+3),fN_succ hm] at f
  have big : 2^(n+1)*(n+1) ≤ fN ((M+3 : ℕ):O) (n+1) := by
    have a := (fN_both hm).2.2 ((2:ℕ):O) (n+1) (by omega) (by have := dn (M+1) 2 (n+1); rwa [show 2+(M+1) = M+3 by omega] at this)
    refine le_trans (le_of_eq ?_) a
    have : ((2:ℕ):O) = (ONote.ofNat 2).repr := by simp
    rw [this,fN_repr inferInstance]
    exact (congrFun ONote.fastGrowing_two (n+1)).symm
  rw [show M+3+1-2 = M+2 by omega]
  change fN ((M+3 : ℕ):O) (M+2) ≤ _
  have g := (fN_both hm).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' p
  rw [iterate_succ_apply,iterate_succ_apply'] at f
  have a := iter_grow g n (fN ((M+3 : ℕ):O) (n+1+1)) (by have := g (n+1+1) (by omega); omega)
  have : M+3 ≤ (fN ((M+3 : ℕ):O))^[n] (fN ((M+3 : ℕ):O) (n+1+1)) := by
    have : 2^(n+1+1)*1 ≤ 2^(n+1+1)*(n+1+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have := (fN_both hm).2.1 (M+2) _ (by omega) (lt_of_lt_of_le (Nat.lt_succ_self _) this)
  omega
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fast_between
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fast_omega_ge
