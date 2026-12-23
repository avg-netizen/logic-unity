import LogicUnity.CrossRepo.RoadCrossRootBasesPlay

/-!
# Multisets where at most `b` points are put back

* **`IsRk.cutB`**: for `b ≥ 2` the rank is the natural sum of the `fB b (rank)`, `fB b (ω·q + n) = ω^q·b^n + (1 + b + … + b^(n-1))` (`fB_eq`); so `b^x` plus a number. At limits it does not depend on `b` (`fB_limit_eq`).
* `IsRk.cutB_one`: for `b = 1` the natural sum of the `1 + rank`.
* On tapes: `cutB_call`, `cutB_drop`, `cutB_fin`, `cutB_tape`, `cutB_ex`.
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
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open CNam

variable {x y z u v : O} {b n m : ℕ}

/-! ## Natural sums with finite remainders -/

theorem hsum_nat (x : O) (n : ℕ) : hsum x (n:O) = x+n := by
  induction n with
  | zero => rw [Nat.cast_zero,hsum_zero,add_zero]
  | succ n ih => rw [Nat.cast_succ,← hsum_one (n:O),← hsum_assoc,ih,hsum_one,hsum_one,add_assoc]
theorem add_le_hsum (x y : O) : x+y ≤ hsum x y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    refine le_of_forall_lt fun c l => ?_
    rcases lt_or_ge c x with g|g
    · exact g.trans_le ((hsum_zero x).symm.le.trans (hsum_mono le_rfl zero_le))
    · obtain ⟨d,rfl⟩ := exists_add_of_le g
      have l := (add_lt_add_iff_left x).mp l
      exact (ih d l).trans_lt (hsum_right l)
/-- `ω^e·m + r` and `ω^e·n + s` with numbers `m`, `n`, `r`, `s`. -/
theorem hsum_pow_nat (e : O) (he : e ≠ 0) (m n r s : ℕ) : hsum (ω^e*(m:O)+(r:O)) (ω^e*(n:O)+(s:O)) = ω^e*((m+n : ℕ):O)+((r+s : ℕ):O) := by
  have low : ∀ r : ℕ, (r:O) < ω^e := fun r => (natCast_lt_omega0 r).trans_le (Ordinal.left_le_opow _ (pos_iff_ne_zero.mpr he))
  refine le_antisymm ?_ ?_
  · have := hsum_digits (hsum_pow e) _ _ m n r s (low r) (low s) rfl rfl
    rwa [hsum_nat (r:O) s,← Nat.cast_add] at this
  · rw [← hsum_nat _ r,← hsum_nat _ s,hsum_assoc,← hsum_assoc (r:O),hsum_comm (r:O),hsum_assoc (ω^e*(n:O)),← hsum_assoc,hsum_nat (r:O) s,← Nat.cast_add r s,hsum_nat]
    refine add_le_add_left ?_ _
    rw [Nat.cast_add,mul_add]; exact add_le_hsum _ _

/-! ## At most `b` points put back -/

/-- `1 + b + b² + … ` with `n` terms. -/
def rep1 (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*rep1 b n+1
/-- The finite part `n` of `x = ω·q + n`. -/
noncomputable def finN (x : O) : ℕ := (lt_omega0.mp (Ordinal.mod_lt x omega0_ne_zero)).choose
theorem finN_spec (x : O) : ((finN x : ℕ) : O) = x%ω := (lt_omega0.mp (Ordinal.mod_lt x omega0_ne_zero)).choose_spec.symm
theorem split_fin (x : O) : ∃ q : O, x = ω*q+(finN x : ℕ) := ⟨x/ω,by rw [finN_spec]; exact (Ordinal.div_add_mod x ω).symm⟩
theorem finN_add (q : O) (n : ℕ) : finN (ω*q+n) = n := by
  have := finN_spec (ω*q+n)
  rw [Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt (natCast_lt_omega0 n)] at this
  exact_mod_cast this
/-- **The rank with at most `b ≥ 2` points put back**: `b^x`, the ordinal power, plus the number `1 + b + … + b^(n-1)`, where `x = ω·q + n`. -/
noncomputable def fB (b : ℕ) (x : O) : O := (b:O)^x + (rep1 b (finN x) : ℕ)

theorem nat_opow_omega (hb : 2 ≤ b) (q : O) (n : ℕ) : (b:O)^(ω*q+n) = ω^q*((b^n : ℕ):O) := by
  have h1 : (1:O) < b := by exact_mod_cast hb
  rw [opow_add,opow_mul,Ordinal.opow_omega0 h1 (natCast_lt_omega0 b),opow_natCast,Ordinal.natCast_pow]
/-- **In Cantor normal form**: `f(ω·q + n) = ω^q·b^n + (1 + b + … + b^(n-1))`. -/
theorem fB_eq (hb : 2 ≤ b) (q : O) (n : ℕ) : fB b (ω*q+n) = ω^q*((b^n : ℕ):O)+(rep1 b n : ℕ) := by rw [fB,finN_add,nat_opow_omega hb]
theorem fB_fin (hb : 2 ≤ b) (n : ℕ) : fB b n = ((b^n+rep1 b n : ℕ) : O) := by
  have := fB_eq hb 0 n
  rwa [mul_zero,zero_add,opow_zero,one_mul,← Nat.cast_add] at this

theorem msum_rep (e : O) (he : e ≠ 0) (B r : ℕ) : ∀ m, msum (Multiset.replicate m (ω^e*(B:O)+(r:O))) = ω^e*((m*B : ℕ):O)+((m*r : ℕ):O)
  | 0 => by simp [msum_zero]
  | m+1 => by rw [Multiset.replicate_succ,msum_cons,msum_rep e he B r m,hsum_pow_nat e he,Nat.succ_mul,Nat.succ_mul,Nat.add_comm B,Nat.add_comm r]
theorem msum_rep_nat (c : ℕ) : ∀ m, msum (Multiset.replicate m (c:O)) = ((m*c : ℕ):O)
  | 0 => by simp [msum_zero]
  | m+1 => by rw [Multiset.replicate_succ,msum_cons,msum_rep_nat c m,hsum_nat,← Nat.cast_add,Nat.succ_mul,Nat.add_comm c]

/-- **The recursion at successors**: `f(x+1)` is the natural sum of `b` copies of `f(x)`, plus 1. -/
theorem fB_succ (hb : 2 ≤ b) (x : O) : fB b (x+1) = msum (Multiset.replicate b (fB b x))+1 := by
  obtain ⟨q,hx⟩ := split_fin x
  generalize finN x = n at hx
  subst hx
  have e : ω*q+(n:O)+1 = ω*q+((n+1 : ℕ):O) := by rw [Nat.cast_succ,add_assoc]
  by_cases q0 : q = 0
  · subst q0
    rw [e,mul_zero,zero_add,zero_add,fB_fin hb,fB_fin hb,msum_rep_nat]
    have : b^(n+1)+rep1 b (n+1) = b*(b^n+rep1 b n)+1 := by rw [rep1,pow_succ]; ring
    rw [this,Nat.cast_succ]
  · rw [e,fB_eq hb,fB_eq hb,msum_rep q q0,rep1,pow_succ,Nat.mul_comm b (b^n),Nat.cast_succ (b*rep1 b n),add_assoc]

theorem rep1_lt (hb : 2 ≤ b) : ∀ n, rep1 b n < b^n
  | 0 => by simp [rep1]
  | n+1 => by
    have := rep1_lt hb n
    rw [rep1,pow_succ]
    have : b*rep1 b n+b ≤ b*b^n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b this
    rw [Nat.mul_comm b (b^n)] at this; omega
theorem fB_ge (b : ℕ) (x : O) : (b:O)^x ≤ fB b x := le_self_add
theorem fB_lt_next (hb : 2 ≤ b) (x : O) : fB b x < (b:O)^(x+1) := by
  obtain ⟨q,hx⟩ := split_fin x
  have r := rep1_lt hb (finN x)
  have p : ((b^finN x : ℕ):O) ≤ (b:O)^x := by
    rw [Ordinal.natCast_pow,← opow_natCast]; refine opow_le_opow_right (by exact_mod_cast (by omega : 0 < b)) ?_
    nth_rw 2 [hx]; exact le_add_self
  calc fB b x < (b:O)^x+(b:O)^x := by unfold fB; gcongr; exact (Nat.cast_lt.mpr r).trans_le p
    _ = (b:O)^x*2 := (Ordinal.mul_two _).symm
    _ ≤ (b:O)^x*b := by gcongr; exact_mod_cast hb
    _ = (b:O)^(x+1) := by rw [← Order.succ_eq_add_one,opow_succ]
theorem fB_mono (hb : 2 ≤ b) : StrictMono (fB b) := fun x y l =>
  (fB_lt_next hb x).trans_le ((opow_le_opow_right (by exact_mod_cast (by omega : 0 < b)) (Order.add_one_le_of_lt l)).trans (fB_ge b y))
theorem fB_limit (b : ℕ) (h : IsSuccLimit x) : fB b x = (b:O)^x := by
  obtain ⟨q,hx⟩ := split_fin x
  cases hn : finN x with
  | zero => rw [fB,hn]; simp [rep1]
  | succ n =>
    rw [hn,Nat.cast_succ,← add_assoc] at hx
    rw [hx] at h
    exact absurd (Order.succ_eq_add_one (ω*q+(n:O))) (h.isSuccPrelimit.succ_ne _)
/-- At limits `ω·q` the rank is `ω^q`, for every `b ≥ 2`. -/
theorem fB_limit_eq (hb : 2 ≤ b) (q : O) : fB b (ω*q) = ω^q := by
  have := fB_eq hb q 0
  simpa [rep1] using this

variable {S : Type} {r : S → S → Prop} {C : S → Prop} {f : S → O}

/-- **One step of a multiset, at most `b` points put back**: `p` is taken away, and at most `b` points come in its place, each of them one step below `p`. Also none may come back, for every `p`. -/
inductive CutB (b : ℕ) (r : S → S → Prop) : Multiset S → Multiset S → Prop
  | mk {p : S} (k m : Multiset S) : k.card ≤ b → (∀ q ∈ k, r q p) → CutB b r (k+m) (p ::ₘ m)

theorem msum_le_rep {c : O} : ∀ {k : Multiset O} {b : ℕ}, k.card ≤ b → (∀ x ∈ k, x ≤ c) → msum k ≤ msum (Multiset.replicate b c) := by
  intro k
  induction k using Multiset.induction with
  | empty => exact fun _ _ => zero_le
  | cons x k ih =>
    intro b h m
    rw [Multiset.card_cons] at h
    obtain ⟨b,rfl⟩ : ∃ b', b = b'+1 := ⟨b-1,by omega⟩
    rw [msum_cons,Multiset.replicate_succ,msum_cons]
    exact hsum_mono (m x (Multiset.mem_cons_self _ _)) (ih (by omega) fun y i => m y (Multiset.mem_cons_of_mem i))

/-- The general form: `F` gives the rank of one point if `F(x)` is the least ordinal above all natural sums of `b` copies of `F(y)`, `y < x`. -/
theorem IsRk.cutB_of (h : IsRk r C f) (b : ℕ) (F : O → O) (mono : Monotone F) (up : ∀ y x, y < x → msum (Multiset.replicate b (F y)) < F x) (pos : ∀ x, 0 < F x)
    (co : ∀ x z, z < F x → z = 0 ∨ ∃ y < x, z ≤ msum (Multiset.replicate b (F y))) :
    IsRk (CutB b r) (fun m => ∀ p ∈ m, C p) (fun m => msum (m.map fun p => F (f p))) where
  cl := by
    rintro _ _ a ⟨k,m,-,e⟩ q i
    rcases Multiset.mem_add.mp i with i|i
    · exact h.cl (a _ (Multiset.mem_cons_self _ _)) (e q i)
    · exact a _ (Multiset.mem_cons_of_mem i)
  lt := by
    rintro p _ a ⟨k,m,cb,e⟩
    rename_i p
    simp only [Multiset.map_add,Multiset.map_cons,msum_add,msum_cons]
    refine hsum_left ?_
    have cp := a p (Multiset.mem_cons_self _ _)
    by_cases k0 : k = 0
    · rw [k0,Multiset.map_zero,msum_zero]; exact pos _
    obtain ⟨q,mq,best⟩ : ∃ q ∈ k, ∀ w ∈ k, f w ≤ f q := by
      obtain ⟨q0,m0⟩ := Multiset.exists_mem_of_ne_zero k0
      classical
      obtain ⟨q,mq,best⟩ := k.toFinset.exists_max_image f ⟨q0,Multiset.mem_toFinset.mpr m0⟩
      exact ⟨q,Multiset.mem_toFinset.mp mq,fun w i => best w (Multiset.mem_toFinset.mpr i)⟩
    refine (msum_le_rep (c:=F (f q)) (b:=b) (by rwa [Multiset.card_map]) fun x i => ?_).trans_lt (up _ _ (h.lt cp (e q mq)))
    obtain ⟨w,j,rfl⟩ := Multiset.mem_map.mp i
    exact mono (best w j)
  co := by
    intro m z a i
    have key : ∀ {m : Multiset S} {z : O}, z < msum (m.map fun p => F (f p)) → ∃ p n, m = p ::ₘ n ∧ ∃ u < F (f p), z ≤ hsum u (msum (n.map fun p => F (f p))) := by
      intro m
      induction m using Multiset.induction with
      | empty => intro z l; exact absurd l (not_lt.mpr zero_le)
      | cons p m ih =>
        intro z h
        rw [Multiset.map_cons,msum_cons] at h
        rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
        · exact ⟨p,m,rfl,u,h,e⟩
        · obtain ⟨q,n,rfl,u,i,j⟩ := ih h
          refine ⟨q,p ::ₘ n,Multiset.cons_swap _ _ _,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
          rw [Multiset.map_cons,msum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]
    obtain ⟨p,n,rfl,u,j,e⟩ := key i
    have cp := a p (Multiset.mem_cons_self _ _)
    suffices ∃ k : Multiset S, k.card ≤ b ∧ (∀ q ∈ k, r q p) ∧ u ≤ msum (k.map fun p => F (f p)) by
      obtain ⟨k,c,b,l⟩ := this
      exact ⟨_,.mk k n c b,by simp only [Multiset.map_add,msum_add]; exact e.trans (hsum_mono l le_rfl)⟩
    rcases co _ _ j with rfl|⟨y,l,g⟩
    · exact ⟨0,by simp,by simp,zero_le⟩
    obtain ⟨q,s,l⟩ := h.co cp l
    refine ⟨Multiset.replicate b q,by simp,fun x i => by rw [Multiset.eq_of_mem_replicate i]; exact s,g.trans ?_⟩
    rw [Multiset.map_replicate]
    exact msum_le_rep (by simp) fun x i => by
      rw [Multiset.eq_of_mem_replicate i]
      exact (mono l).trans (by
        have : F (f q) ∈ Multiset.replicate b (F (f q)) := Multiset.mem_replicate.mpr ⟨by rintro rfl; simp at i,rfl⟩
        exact le_rfl)

/-- **At most `b ≥ 2` points put back: the rank is the natural sum of the `f(rank)`**, `f(ω·q + n) = ω^q·b^n + (1 + b + … + b^(n-1))`. -/
theorem IsRk.cutB (h : IsRk r C f) (hb : 2 ≤ b) : IsRk (CutB b r) (fun m => ∀ p ∈ m, C p) (fun m => msum (m.map fun p => fB b (f p))) := by
  have next : ∀ y x, y < x → msum (Multiset.replicate b (fB b y)) < fB b x := fun y x l => by
    have a : fB b (y+1) ≤ fB b x := (fB_mono hb).monotone (Order.add_one_le_of_lt l)
    rw [fB_succ hb] at a
    exact (Order.lt_add_one_iff.mpr le_rfl).trans_le a
  refine h.cutB_of b (fB b) (fB_mono hb).monotone next (fun x => (Ordinal.opow_pos _ (by exact_mod_cast (by omega : 0 < b))).trans_le (fB_ge b x)) fun x z l => ?_
  rcases Ordinal.zero_or_succ_or_isSuccLimit x with rfl|⟨y,rfl⟩|lim
  · left
    have := fB_fin hb 0
    rw [Nat.cast_zero] at this
    rw [this] at l; simpa [rep1] using l
  · right
    rw [Order.succ_eq_add_one,fB_succ hb] at l
    exact ⟨y,Order.lt_succ y,Order.lt_add_one_iff.mp l⟩
  · right
    rw [fB_limit b lim] at l
    obtain ⟨y,g,l⟩ := (Ordinal.lt_opow_of_isSuccLimit (by exact_mod_cast (by omega : b ≠ 0)) lim).mp l
    refine ⟨y,g,l.le.trans ((fB_ge b y).trans ?_)⟩
    obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1,by omega⟩
    rw [Multiset.replicate_succ,msum_cons]
    exact (hsum_zero _).symm.le.trans (hsum_mono le_rfl zero_le)

/-- **At most one point put back**: the natural sum of the `1 + rank`. The 1 counts the step that takes away a point of rank 0. -/
theorem IsRk.cutB_one (h : IsRk r C f) : IsRk (CutB 1 r) (fun m => ∀ p ∈ m, C p) (fun m => msum (m.map fun p => 1+f p)) := by
  have one : ∀ y : O, msum (Multiset.replicate 1 y) = y := fun y => by rw [Multiset.replicate_one,msum_one]
  refine h.cutB_of 1 (fun x => 1+x) (fun x y l => by simpa using l) (fun y x l => by rw [one]; simpa using l) (fun x => lt_of_lt_of_le zero_lt_one le_self_add) fun x z l => ?_
  simp only [one]
  rcases lt_or_ge z 1 with g|g
  · exact .inl (Order.lt_one_iff.mp g)
  · obtain ⟨y,rfl⟩ := exists_add_of_le g
    exact .inr ⟨y,(add_lt_add_iff_left 1).mp l,le_rfl⟩

/-! ## On tapes -/

theorem cutB_call (hb : 2 ≤ b) (m : Multiset Pat) (h : ∀ P ∈ m, Root P) : ∃ a : Acc (CutB b CallS) m, a.rank = msum (m.map fun P => fB b (rkT P)) := (call_rk.cutB hb).rank m h
theorem cutB_drop (hb : 2 ≤ b) (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutB b DropS) m, a.rank = msum (m.map fun P => fB b (rkT P)) := (drop_rk.cutB hb).rank m h
theorem cutB_call_one (m : Multiset Pat) (h : ∀ P ∈ m, Root P) : ∃ a : Acc (CutB 1 CallS) m, a.rank = msum (m.map fun P => 1+rkT P) := call_rk.cutB_one.rank m h
/-- **One tape of finite rank `n`**: the number `1 + b + … + b^n`. -/
theorem cutB_fin {P : Pat} (hb : 2 ≤ b) (h : Root P) (r : HasRankRaw P (n:O)) : ∃ a : Acc (CutB b CallS) {P}, a.rank = (rep1 b (n+1) : ℕ) := by
  obtain ⟨a,e⟩ := cutB_call hb {P} fun Q m => by rw [Multiset.mem_singleton.mp m]; exact h
  have t : ∀ n, b^n+rep1 b n = rep1 b (n+1) := by
    intro n
    induction n with
    | zero => simp [rep1]
    | succ n ih =>
      have e : rep1 b (n+1+1) = b*rep1 b (n+1)+1 := rfl
      have e2 : rep1 b (n+1) = b*rep1 b n+1 := rfl
      have e3 : b*rep1 b (n+1) = b^n*b+b*rep1 b n := by rw [← ih]; ring
      rw [pow_succ]; omega
  exact ⟨a,by rw [e,Multiset.map_singleton,msum_one,rkT_eq r,fB_fin hb,t]⟩
/-- **One tape of rank `ω·q + n`**; for `n = 0` the number `b` does not matter. -/
theorem cutB_tape {P : Pat} (hb : 2 ≤ b) (h : Root P) (q : O) (r : HasRankRaw P (ω*q+n)) :
    ∃ a : Acc (CutB b CallS) {P}, a.rank = ω^q*((b^n : ℕ):O)+(rep1 b n : ℕ) := by
  obtain ⟨a,e⟩ := cutB_call hb {P} fun Q m => by rw [Multiset.mem_singleton.mp m]; exact h
  exact ⟨a,by rw [e,Multiset.map_singleton,msum_one,rkT_eq r,fB_eq hb]⟩
/-- Examples: `stem` (rank 1), two copies: 3; the tape of rank ω: ω for every `b ≥ 2`; the tape of rank ω+1: `ω·b + 1`. -/
theorem cutB_ex (hb : 2 ≤ b) : (∃ a : Acc (CutB 2 CallS) {stem}, a.rank = 3) ∧ (∃ a : Acc (CutB b CallS) {tapW}, a.rank = ω) ∧ ∃ a : Acc (CutB b CallS) {tapW1}, a.rank = ω*b+1 := by
  have a : rawStep wwT 0 = some ((rawStep wwT 0).getD []) := by decide
  have c : rawStep ((rawStep wwT 0).getD []) 0 = some ((rawStep ((rawStep wwT 0).getD []) 0).getD []) := by decide
  have rr := (rootAt epsilon_jump 0).1.reached (((wwT_reach 0).trans (.call ⟨0,a⟩)).trans (.call ⟨0,c⟩))
  have r1 : Root tapW1 := rr.reached (reach_pre rr (by decide) (by decide))
  have rw' : Root tapW := r1.reached (reach_pre r1 (by decide) (by decide))
  have rs : Root stem := rw'.reached (reach_pre rw' (by decide) (by decide))
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,e⟩ := cutB_fin (n:=1) le_rfl rs (by simpa using small_ranks.1)
    exact ⟨a,by rw [e]; norm_num [rep1]⟩
  · obtain ⟨a,e⟩ := cutB_tape (n:=0) hb rw' 1 (by simpa using small_ranks.2.2.1)
    exact ⟨a,by rw [e]; simp [rep1]⟩
  · obtain ⟨a,e⟩ := cutB_tape (n:=1) hb r1 1 (by simpa using small_ranks.2.2.2.1)
    exact ⟨a,by rw [e]; simp [rep1]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
