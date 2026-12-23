import LogicUnity.CrossRepo.RoadCrossRootOpsNsum

/-!
# Laws of the natural sum on ordinals

`hsum` (`RoadCrossRootOpsNsum`) is the recursion of the natural sum on all ordinals. Here, for all ordinals:
* strictly monotone in both arguments, commutative, associative, `hsum x 0 = x`, `hsum x 1 = x+1`; `lt_hsum`: what lies below a natural sum;
* **`hsum_pow`**: the ordinals below `ω^e` are closed under `hsum`;
* **`msum`**: the natural sum of a finite multiset; `msum_lt_pow`: finitely many ordinals below `ω^e` have a natural sum below `ω^e`.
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

variable {x y z u v w a b : O}

theorem hsum_left (h : u < x) : hsum u y < hsum x y := (hsum_le_iff.mp le_rfl).1 u h
theorem hsum_right (h : v < y) : hsum x v < hsum x y := (hsum_le_iff.mp le_rfl).2 v h
theorem hsum_mono (h : u ≤ x) (k : v ≤ y) : hsum u v ≤ hsum x y := by
  refine le_trans (b:=hsum x v) ?_ ?_
  · rcases h.eq_or_lt with rfl|h
    exacts [le_rfl,(hsum_left h).le]
  · rcases k.eq_or_lt with rfl|k
    exacts [le_rfl,(hsum_right k).le]

/-- Below a natural sum. -/
theorem lt_hsum : z < hsum x y ↔ (∃ u < x, z ≤ hsum u y) ∨ ∃ v < y, z ≤ hsum x v := by
  rw [← not_le,hsum_le_iff]; push Not
  constructor
  · intro h
    by_cases k : ∀ u < x, hsum u y < z
    · exact .inr (h k)
    · push Not at k; exact .inl k
  · rintro (⟨u,l,e⟩|h) k
    · exact absurd (k u l) (not_lt.mpr e)
    · exact h

theorem hsum_comm (x y : O) : hsum x y = hsum y x := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ih =>
    induction y using WellFoundedLT.induction with
    | ind y jh =>
      refine eq_of_forall_ge_iff fun z => ?_
      rw [hsum_le_iff,hsum_le_iff,and_comm]
      exact and_congr (forall₂_congr fun v l => by rw [jh v l]) (forall₂_congr fun u l => by rw [ih u l])

theorem hsum_zero (x : O) : hsum x 0 = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff]
    constructor
    · rintro ⟨h,-⟩; exact le_of_forall_lt fun u l => by have := h u l; rwa [ih u l] at this
    · exact fun h => ⟨fun u l => by rw [ih u l]; exact l.trans_le h,fun v l => absurd l (not_lt.mpr zero_le)⟩
theorem zero_hsum (x : O) : hsum 0 x = x := by rw [hsum_comm,hsum_zero]

theorem hsum_assoc (x y z : O) : hsum (hsum x y) z = hsum x (hsum y z) := by
  induction x using WellFoundedLT.induction generalizing y z with
  | ind x ih =>
  induction y using WellFoundedLT.induction generalizing z with
  | ind y jh =>
  induction z using WellFoundedLT.induction with
  | ind z kh =>
    apply le_antisymm
    · refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => by rw [kh v l]; exact hsum_right (hsum_right l)⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono e le_rfl).trans_lt (by rw [ih a l]; exact hsum_left l)
      · exact (hsum_mono e le_rfl).trans_lt (by rw [jh a l]; exact hsum_right (hsum_left l))
    · refine hsum_le_iff.mpr ⟨fun u l => by rw [← ih u l]; exact hsum_left (hsum_left l),fun v l => ?_⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← jh a l]; exact hsum_left (hsum_right l))
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← kh a l]; exact hsum_right l)

theorem hsum_one (x : O) : hsum x 1 = x+1 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff,Order.add_one_le_iff]
    constructor
    · rintro ⟨-,h⟩; have := h 0 zero_lt_one; rwa [hsum_zero] at this
    · refine fun h => ⟨fun u l => by rw [ih u l]; exact (Order.add_one_le_of_lt l).trans_lt h,fun v l => ?_⟩
      obtain rfl := Order.lt_one_iff.mp l
      rwa [hsum_zero]

/-- Digits at `ω^d` add, as an upper bound, if the ordinals below `ω^d` are closed. -/
theorem hsum_digits (cl : ∀ r s : O, r < ω^w → s < ω^w → hsum r s < ω^w) : ∀ (x y : O) (m n : ℕ) (r s : O), r < ω^w → s < ω^w →
    x = ω^w*(m:O)+r → y = ω^w*(n:O)+s → hsum x y ≤ ω^w*((m+n : ℕ):O)+hsum r s := by
  have pp : (0:O) < ω^w := Ordinal.opow_pos _ omega0_pos
  have lower : ∀ (m : ℕ) (r u : O), r < ω^w → u < ω^w*(m:O)+r → ∃ (m' : ℕ) (r' : O), r' < ω^w ∧ u = ω^w*(m':O)+r' ∧ (m' < m ∨ m' = m ∧ r' < r) := by
    intro m r u hr hu
    have q : u/ω^w < ω := by
      refine (Ordinal.lt_mul_iff_div_lt pp.ne').mp (hu.trans ?_)
      calc ω^w*(m:O)+r < ω^w*(m:O)+ω^w := by gcongr
        _ = ω^w*((m+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
        _ < ω^w*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) pp
    obtain ⟨m',e⟩ := lt_omega0.mp q
    have d := Ordinal.div_add_mod u (ω^w)
    rw [e] at d
    refine ⟨m',u%ω^w,Ordinal.mod_lt _ pp.ne',d.symm,?_⟩
    rcases lt_trichotomy m' m with h|h|h
    · exact .inl h
    · subst h; rw [← d] at hu; exact .inr ⟨rfl,by simpa using hu⟩
    · exfalso
      have : ω^w*((m+1 : ℕ):O) ≤ u := by
        rw [← d]
        exact (mul_le_mul_right (by exact_mod_cast h) _).trans le_self_add
      rw [Nat.cast_succ,mul_add_one] at this
      exact absurd (this.trans_lt hu) (not_lt.mpr (by gcongr))
  have up : ∀ (m m' n : ℕ) (r r' s : O), r < ω^w → r' < ω^w → s < ω^w → (m' < m ∨ m' = m ∧ r' < r) →
      ω^w*((m'+n : ℕ):O)+hsum r' s < ω^w*((m+n : ℕ):O)+hsum r s := by
    intro m m' n r r' s _ hr' hs h
    rcases h with h|⟨rfl,h⟩
    · calc _ < ω^w*((m'+n : ℕ):O)+ω^w := by gcongr; exact cl _ _ hr' hs
        _ = ω^w*((m'+n+1 : ℕ):O) := by rw [Nat.cast_succ (m'+n),mul_add_one]
        _ ≤ ω^w*((m+n : ℕ):O) := mul_le_mul_right (by exact_mod_cast (by omega)) _
        _ ≤ _ := le_self_add
    · gcongr; exact hsum_left h
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro y
  induction y using WellFoundedLT.induction with
  | ind y jh =>
    intro m n r s hr hs ex ey
    refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => ?_⟩
    · obtain ⟨m',r',h',e,c⟩ := lower m r u hr (ex ▸ l)
      exact (ih u l y m' n r' s h' hs e ey).trans_lt (up m m' n r r' s hr h' hs c)
    · obtain ⟨n',s',h',e,c⟩ := lower n s v hs (ey ▸ l)
      have := up n n' m s s' r hs h' hr c
      rw [hsum_comm s' r,hsum_comm s r,Nat.add_comm n' m,Nat.add_comm n m] at this
      exact (jh v l m n' r s' hr h' ex e).trans_lt this

/-- **The ordinals below a power of ω are closed under the natural sum.** -/
theorem hsum_pow (e : O) : ∀ x y : O, x < ω^e → y < ω^e → hsum x y < ω^e := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro x y hx hy
    by_cases z : e = 0
    · subst z
      rw [opow_zero,Order.lt_one_iff] at hx hy ⊢
      subst hx hy; exact hsum_zero 0
    obtain ⟨c,hc,m,hm⟩ := (lt_omega0_opow z).mp hx
    obtain ⟨d,hd,n,hn⟩ := (lt_omega0_opow z).mp hy
    have g : max c d < e := max_lt hc hd
    have p1 := hm.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_left c d)) (m:O))
    have p2 := hn.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_right c d)) (n:O))
    have q := hsum_digits (ih _ g) _ _ m n 0 0 (Ordinal.opow_pos _ omega0_pos) (Ordinal.opow_pos _ omega0_pos) rfl rfl
    rw [hsum_zero,add_zero,add_zero,add_zero] at q
    refine ((hsum_mono p1.le p2.le).trans q).trans_lt ?_
    exact (lt_omega0_opow z).mpr ⟨max c d,g,m+n+1,mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self _) (Ordinal.opow_pos _ omega0_pos)⟩

instance : LeftCommutative hsum := ⟨fun a b c => by rw [← hsum_assoc,hsum_comm a b,hsum_assoc]⟩

/-- **The natural sum of finitely many ordinals.** -/
noncomputable def msum (s : Multiset O) : O := s.foldr hsum 0

theorem msum_zero : msum 0 = 0 := rfl
theorem msum_cons (x : O) (s : Multiset O) : msum (x ::ₘ s) = hsum x (msum s) := Multiset.foldr_cons _ _ _ _
theorem msum_one (x : O) : msum {x} = x := by rw [← Multiset.cons_zero,msum_cons,msum_zero,hsum_zero]
theorem msum_add (s t : Multiset O) : msum (s+t) = hsum (msum s) (msum t) := by
  induction s using Multiset.induction with
  | empty => rw [zero_add,msum_zero,zero_hsum]
  | cons x s ih => rw [Multiset.cons_add,msum_cons,msum_cons,ih,hsum_assoc]

/-- Below a power of ω: finitely many summands below it. -/
theorem msum_lt_pow (e : O) (s : Multiset O) (h : ∀ x ∈ s, x < ω^e) : msum s < ω^e := by
  induction s using Multiset.induction with
  | empty => exact Ordinal.opow_pos _ omega0_pos
  | cons x s ih =>
    rw [msum_cons]
    exact hsum_pow e _ _ (h x (Multiset.mem_cons_self _ _)) (ih fun y m => h y (Multiset.mem_cons_of_mem m))

theorem replicate_ge (x : O) (n : ℕ) : x*(n:O) ≤ msum (Multiset.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,msum_cons,hsum_comm,Nat.cast_succ,mul_add_one]
    refine (add_le_add_left ih x).trans ?_
    have : ∀ y z : O, y+z ≤ hsum y z := by
      intro y z
      induction z using WellFoundedLT.induction with
      | ind z jh =>
        refine le_of_forall_lt fun c l => ?_
        rcases lt_or_ge c y with g|g
        · exact g.trans_le ((hsum_zero y).symm.le.trans (hsum_mono le_rfl zero_le))
        · obtain ⟨d,rfl⟩ := exists_add_of_le g
          have l := (add_lt_add_iff_left y).mp l
          exact (jh d l).trans_lt (hsum_right l)
    exact this _ _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
