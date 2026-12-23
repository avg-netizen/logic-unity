import LogicUnity.CrossRepo.RoadCrossRootHighLaw

/-!
# CROSS-ROOT: bounds for actions of every type

`RL j F x`: the action `F` adds at least `x`, where `x` adds closings at the first type and multiplies by
`ω^x` at each higher type; it is stated together with its value at the words `a 0, a 1, ...` that stand
outside. `RU j F x`: at most `x`. Closing multiplies `x` by `ω` at every type.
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
variable {k j : ℕ} {f g u : O → O} {x y z e : O}

theorem sup_const (x : O) : (⨆ _ : ℕ, x) = x :=
  le_antisymm (Ordinal.iSup_le fun _ => le_rfl) (Ordinal.le_iSup (fun _ : ℕ => x) 0)

theorem sup_add (e : O) (x : ℕ → O) : e+(⨆ n, x n) = ⨆ n, (e+x n) :=
  (isNormal_add_right e).map_iSup bddAbove_of_small
theorem sup_pow (x : O) (hx : 0 < x) (y : ℕ → O) : x*(ω:O)^(⨆ n, y n) = ⨆ n, x*(ω:O)^(y n) := by
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact (isNormal_mul_right hx).map_iSup bddAbove_of_small
theorem sup_mul (y : O) : (⨆ n : ℕ, y*((2^(n+1) : ℕ) : O)) = y*ω := by
  have q := sup_steps 0 y
  simpa only [zero_add] using q

theorem pow_pos (hx : 0 < x) : 0 < x*(ω:O)^y := mul_pos hx (opow_pos _ omega0_pos)

section
variable (h : O → O) (a : ℕ → O → O)

/-- At least. -/
def RL : (j : ℕ) → Sem (j+2) → O → Prop
  | 0, F, x => (∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ r, powF h (e+x) r ≤ F u r) ∧
      ∀ r, powF h x r ≤ F (a 0) r
  | j+1, F, y => (∀ (T : Sem (j+2)) (x : O), 0 < x → RL j T x → RL j (F T) (x*(ω:O)^y)) ∧
      ∃ y', y ≤ 1+y' ∧ RL j (F (upw (j+1) (a (j+1)))) ((ω:O)^y')

/-- Adds nothing, but completes the word. -/
def RW : (j : ℕ) → Sem (j+2) → Prop
  | 0, F => (∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ r, powF h e r ≤ F u r) ∧
      ∀ r, powF h 0 r ≤ F (a 0) r
  | j+1, F => (∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → RL h a j (F T) x) ∧ (∀ T : Sem (j+2), RW j T → RW j (F T)) ∧
      RW j (F (upw (j+1) (a (j+1))))

/-- At most. -/
def RU : (j : ℕ) → Sem (j+2) → O → Prop
  | 0, F, x => Upp h F x
  | j+1, F, y => ∀ (T : Sem (j+2)) (x : O), 1 ≤ x → RU j T x → RU j (F T) (x*(ω:O)^y)
end

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

/-! ### Lower bounds -/

theorem RL.mono : ∀ {j : ℕ} {F : Sem (j+2)} {x y : O}, x ≤ y → RL h a j F y → RL h a j F x
  | 0, F, x, y, l, ⟨p,q⟩ => ⟨fun u e hu r => (powF_le m i ((add_le_add_iff_left e).mpr l) r).trans (p u e hu r),
      fun r => (powF_le m i l r).trans (q r)⟩
  | j+1, F, x, y, l, ⟨p,y',l',q⟩ => ⟨fun T z hz hT => (p T z hz hT).mono
      (mul_le_mul_right (opow_le_opow_right omega0_pos l) z),y',l.trans l',q⟩

theorem RL.sup : ∀ {j : ℕ} {F : ℕ → Sem (j+2)} {x : ℕ → O}, (∀ n, RL h a j (F n) (x n)) →
    RL h a j (supS F) (⨆ n, x n)
  | 0, F, x, q => by
    refine ⟨fun u e hu r => ?_,fun r => ?_⟩
    · rw [sup_add,powF_sup m i]
      exact Ordinal.iSup_le fun n => ((q n).1 u e hu r).trans
        (Ordinal.le_iSup (fun n => (F n u r : O)) n)
    · rw [powF_sup m i]
      exact Ordinal.iSup_le fun n => ((q n).2 r).trans (Ordinal.le_iSup (fun n => (F n (a 0) r : O)) n)
  | j+1, F, x, q => by
    choose p y' l b using q
    refine ⟨fun T z hz hT => ?_,⨆ n, y' n,Ordinal.iSup_le fun n => (l n).trans
      ((add_le_add_iff_left 1).mpr (Ordinal.le_iSup y' n)),?_⟩
    · rw [sup_pow z hz]
      exact RL.sup (F:=fun n => F n T) fun n => p n T z hz hT
    · have e := sup_pow 1 zero_lt_one y'
      simp only [one_mul] at e
      rw [e]
      exact RL.sup (F:=fun n => F n (upw (j+1) (a (j+1)))) b

omit m i in
theorem RL.iter {F : Sem (j+3)} {T : Sem (j+2)} (q : RL h a (j+1) F y) (hx : 0 < x) (t : RL h a j T x) :
    ∀ n : ℕ, RL h a j (F^[n] T) (x*(ω:O)^(y*(n:O)))
  | 0 => by rw [Nat.cast_zero,mul_zero,opow_zero,mul_one]; exact t
  | n+1 => by
    have p := q.1 _ _ (pow_pos hx) (q.iter hx t n)
    rw [mul_assoc,← opow_add,← mul_add_one,← Nat.cast_succ] at p
    rw [Function.iterate_succ_apply']
    exact p

omit m i in
/-- The iterates from the second on, for the closing over an outer word. -/
theorem sup_tail (y : O) : y*ω ≤ ⨆ n : ℕ, y*((2^(n+1)-1 : ℕ) : O) := by
  rw [← sup_mul]
  refine Ordinal.iSup_le fun n => le_trans ?_
    (Ordinal.le_iSup (fun n : ℕ => y*((2^(n+1)-1 : ℕ) : O)) (n+1))
  refine mul_le_mul_right (Nat.cast_le.mpr ?_) y
  have := pow_succ 2 (n+1)
  have := Nat.one_le_two_pow (n:=n+1)
  omega

theorem RL.star : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, RL h a j F x → RL h a j (limS F) (x*ω)
  | 0, F, x, q => by
    have it : ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ (n : ℕ) r,
        powF h (e+x*(n:O)) r ≤ (F^[n] u : O → O) r := fun u e hu n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,add_zero]; exact hu
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
        exact q.1 _ _ ih
    refine ⟨fun u e hu r => ?_,fun r => ?_⟩
    · rw [← sup_steps,powF_sup m i]
      exact Ordinal.iSup_le fun n => (it u e hu _ r).trans
        (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] u : O → O) r : O)) n)
    · refine (powF_le m i (sup_tail x) r).trans ?_
      rw [powF_sup m i]
      refine Ordinal.iSup_le fun n => ?_
      refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] (a 0) : O → O) r : O)) n)
      have p := it (F (a 0)) x q.2 (2^(n+1)-1) r
      rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow] at p
      exact (powF_le m i le_add_self r).trans p
  | j+1, F, y, q => by
    refine ⟨fun T z hz hT => ?_,y*ω,le_add_self,?_⟩
    · rw [← sup_mul,sup_pow z hz]
      exact RL.sup m i (F:=fun n => F^[2^(n+1)] T) fun n => q.iter hz hT _
    · obtain ⟨y',_,b⟩ := q.2
      refine RL.mono m i (opow_le_opow_right omega0_pos (sup_tail y)) ?_
      have e := sup_pow 1 zero_lt_one fun n : ℕ => y*((2^(n+1)-1 : ℕ) : O)
      simp only [one_mul] at e
      rw [e]
      refine RL.sup m i (F:=fun n => F^[2^(n+1)] (upw (j+1) (a (j+1)))) fun n => ?_
      have p := q.iter (opow_pos y' omega0_pos) b (2^(n+1)-1)
      rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow] at p
      exact p.mono m i (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr (opow_pos y' omega0_pos)))

omit m i in
theorem RL.word {G : O → O} (ig : ∀ r, r ≤ G r) : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, RL h a j F x →
    RL h a j (fun T => upw j G ∘ F T : Sem (j+2)) x
  | 0, F, x, q => ⟨fun u e hu r => (q.1 u e hu r).trans (ig _),fun r => (q.2 r).trans (ig _)⟩
  | j+1, F, y, ⟨p,y',l,b⟩ => ⟨fun T z hz hT => RL.word ig (p T z hz hT),y',l,RL.word ig b⟩

/-- Closing all outer starts adds one. -/
theorem RL.zv : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, 0 < x → RL h a j F x → RL h a j (Gen.zv (j+1) F) (x+1)
  | 0, F, x, _, q => by
    refine ⟨fun u e hu r => ?_,fun r => ?_⟩
    · rw [← add_assoc,powF_succ m i]
      exact limF_le (powF_nice m i _).1 (q.1 u e hu) r
    · rw [powF_succ m i]
      exact limF_le (powF_nice m i _).1 q.2 r
  | j+1, F, y, _, ⟨p,y',l,b⟩ => by
    refine ⟨fun T z hz hT => ?_,y'+1,by rw [← add_assoc]; exact add_le_add_left l 1,?_⟩
    · have s := (p T z hz hT).star m i
      rw [opow_add,opow_one,← mul_assoc]
      exact (RL.zv (mul_pos (pow_pos hz) omega0_pos) s).mono m i le_self_add
    · have s := b.star m i
      rw [opow_add,opow_one]
      exact (RL.zv (mul_pos (opow_pos _ omega0_pos) omega0_pos) s).mono m i le_self_add

theorem RW.sup : ∀ {j : ℕ} {F : ℕ → Sem (j+2)}, (∀ n, RW h a j (F n)) → RW h a j (supS F)
  | 0, F, q => ⟨fun u e hu r => ((q 0).1 u e hu r).trans (Ordinal.le_iSup (fun n => (F n u r : O)) 0),
      fun r => ((q 0).2 r).trans (Ordinal.le_iSup (fun n => (F n (a 0) r : O)) 0)⟩
  | j+1, F, q => ⟨fun T x hx hT => by
        have p := RL.sup m i (F:=fun n => F n T) (x:=fun _ => x) fun n => (q n).1 T x hx hT
        rwa [sup_const] at p,
      fun T hT => RW.sup (F:=fun n => F n T) fun n => (q n).2.1 T hT,
      RW.sup (F:=fun n => F n (upw (j+1) (a (j+1)))) fun n => (q n).2.2⟩

theorem RW.star : ∀ {j : ℕ} {F : Sem (j+2)}, RW h a j F → RW h a j (limS F)
  | 0, F, q => by
    have it : ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ (n : ℕ) r,
        powF h e r ≤ (F^[n] u : O → O) r := fun u e hu n => by
      induction n with
      | zero => exact hu
      | succ n ih => rw [Function.iterate_succ_apply']; exact q.1 _ _ ih
    refine ⟨fun u e hu r => (it u e hu _ r).trans
      (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] u : O → O) r : O)) 0),fun r => ?_⟩
    have p := it (F (a 0)) 0 q.2 (2^(0+1)-1) r
    rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow] at p
    exact p.trans (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] (a 0) : O → O) r : O)) 0)
  | j+1, F, q => by
    have i1 : ∀ T x, 0 < x → RL h a j T x → ∀ n : ℕ, RL h a j (F^[n] T) x := fun T x hx hT n => by
      induction n with
      | zero => exact hT
      | succ n ih => rw [Function.iterate_succ_apply']; exact q.1 _ _ hx ih
    have i2 : ∀ T, RW h a j T → ∀ n : ℕ, RW h a j (F^[n] T) := fun T hT n => by
      induction n with
      | zero => exact hT
      | succ n ih => rw [Function.iterate_succ_apply']; exact q.2.1 _ ih
    refine ⟨fun T x hx hT => ?_,fun T hT => RW.sup m i (F:=fun n => F^[2^(n+1)] T) fun n => i2 T hT _,
      RW.sup m i (F:=fun n => F^[2^(n+1)] (upw (j+1) (a (j+1)))) fun n => ?_⟩
    · have p := RL.sup m i (F:=fun n => F^[2^(n+1)] T) (x:=fun _ => x) fun n => i1 T x hx hT _
      rwa [sup_const] at p
    · have p := i2 _ q.2.2 (2^(n+1)-1)
      rwa [← Function.iterate_succ_apply,Nat.succ_eq_add_one,
        Nat.sub_add_cancel Nat.one_le_two_pow] at p

/-- After the first closings the action adds one. -/
theorem RW.zv : ∀ {j : ℕ} {F : Sem (j+2)}, RW h a j F → RL h a j (Gen.zv (j+1) F) 1
  | 0, F, q => by
    refine ⟨fun u e hu r => ?_,fun r => ?_⟩
    · rw [powF_succ m i]
      exact limF_le (powF_nice m i _).1 (q.1 u e hu) r
    · rw [← zero_add (1:O),powF_succ m i]
      exact limF_le (powF_nice m i _).1 q.2 r
  | j+1, F, q => by
    refine ⟨fun T z hz hT => ?_,0,by rw [add_zero],?_⟩
    · rw [opow_one]
      exact ((q.1 T z hz hT).star m i |>.zv m i (mul_pos hz omega0_pos)).mono m i le_self_add
    · rw [opow_zero]
      exact RW.zv (q.2.2.star m i)

omit m i in
theorem RW.word {G : O → O} (ig : ∀ r, r ≤ G r) : ∀ {j : ℕ} {F : Sem (j+2)}, RW h a j F →
    RW h a j (fun T => upw j G ∘ F T : Sem (j+2))
  | 0, F, q => ⟨fun u e hu r => (q.1 u e hu r).trans (ig _),fun r => (q.2 r).trans (ig _)⟩
  | j+1, F, q => ⟨fun T z hz hT => RL.word ig (q.1 T z hz hT),fun T hT => RW.word ig (q.2.1 T hT),
      RW.word ig q.2.2⟩

omit m i in
theorem upw_comp (f g : O → O) : ∀ k, (fun x => upw k f (upw k g x) : Sem (k+1)) = upw k (f ∘ g)
  | 0 => rfl
  | k+1 => by
    funext T x
    exact congrFun (upw_comp f g k) (T x)

/-- The words up to `j`. -/
def wds (a : ℕ → O → O) : ℕ → O → O
  | 0 => a 0
  | j+1 => a (j+1) ∘ wds a j

omit m i in
/-- A word that completes `h`. -/
theorem RW.words (ia : ∀ j r, r ≤ a j r) : ∀ {j : ℕ} {G : O → O}, (∀ r, r ≤ G r) → (∀ r, h r ≤ G (wds a j r)) →
    RW h a j (upw (j+1) G)
  | 0, G, ig, c => ⟨fun u e hu r => (hu r).trans (ig _),fun r => by rw [powF_zero]; exact c r⟩
  | j+1, G, ig, c => by
    refine ⟨fun T x _ hT => RL.word ig hT,fun T hT => RW.word ig hT,?_⟩
    have e := upw_comp G (a (j+1)) (j+1)
    change RW h a j (fun x => upw (j+1) G (upw (j+1) (a (j+1)) x))
    rw [e]
    exact RW.words ia (fun r => (ia (j+1) r).trans (ig _)) c

/-! ### Upper bounds -/

theorem RU.mono : ∀ {j : ℕ} {F : Sem (j+2)} {x y : O}, x ≤ y → RU h j F x → RU h j F y
  | 0, F, x, y, l, q => fun e u mu hu => ⟨(q e u mu hu).1,fun r => ((q e u mu hu).2 r).trans
      (powF_le m i ((add_le_add_iff_left e).mpr l) r)⟩
  | j+1, F, x, y, l, q => fun T z hz hT => (q T z hz hT).mono
      (mul_le_mul_right (opow_le_opow_right omega0_pos l) z)

omit m i in
theorem RU.sup : ∀ {j : ℕ} {F : ℕ → Sem (j+2)} {x : O}, (∀ n, RU h j (F n) x) → RU h j (supS F) x
  | 0, F, x, q => fun e u mu hu => ⟨fun _ _ l => Ordinal.iSup_le fun n => ((q n e u mu hu).1 l).trans
      (Ordinal.le_iSup (fun n => (F n u _ : O)) n),fun r => Ordinal.iSup_le fun n => (q n e u mu hu).2 r⟩
  | j+1, F, x, q => fun T z hz hT => RU.sup (F:=fun n => F n T) fun n => q n T z hz hT

theorem one_pow (hx : 1 ≤ x) : 1 ≤ x*(ω:O)^y :=
  Order.one_le_iff_pos.mpr (pow_pos (Order.one_le_iff_pos.mp hx))

theorem RU.star : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, RU h j F x → RU h j (limS F) (x*ω)
  | 0, F, x, q => Upp.star m i q
  | j+1, F, y, q => fun T z hz hT => by
    refine RU.sup (F:=fun n => F^[2^(n+1)] T) fun n => ?_
    have it : ∀ n : ℕ, RU h j (F^[n] T) (z*(ω:O)^(y*(n:O))) := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,opow_zero,mul_one]; exact hT
      | succ n ih =>
        have p := q _ _ (one_pow m i hz) ih
        rw [mul_assoc,← opow_add,← mul_add_one,← Nat.cast_succ] at p
        rw [Function.iterate_succ_apply']
        exact p
    exact (it _).mono m i (mul_le_mul_right (opow_le_opow_right omega0_pos
      (mul_le_mul_right (natCast_lt_omega0 _).le y)) z)

omit m i in
theorem two_le (hx : 1 ≤ x) : x+2 ≤ x*ω := by
  have t : (2:O) ≤ x*2 := le_mul_of_one_le_left zero_le hx
  calc x+2 ≤ x+x*2 := (add_le_add_iff_left x).mpr t
    _ = x*(1+2) := by rw [mul_add,mul_one]
    _ ≤ x*ω := mul_le_mul_right (by
      have : (1:O)+2 = ((3:ℕ):O) := by norm_num
      rw [this]; exact (natCast_lt_omega0 3).le) x

theorem RU.word {G : O → O} (mg : Monotone G) (gh : ∀ r, G r ≤ h r) : ∀ {j : ℕ} {F : Sem (j+2)} {x : O},
    RU h j F x → RU h j (fun T => upw j G ∘ F T : Sem (j+2)) (x+1)
  | 0, F, x, q => Upp.word m i q mg gh
  | j+1, F, y, q => fun T z hz hT => by
    have p := one_pow (y:=y) m i hz
    refine (RU.word mg gh (q T z hz hT)).mono m i ?_
    rw [opow_add,opow_one,← mul_assoc]
    exact ((add_le_add_iff_left _).mpr one_le_two).trans (two_le p)

theorem RU.alone {G : O → O} (mg : Monotone G) (gh : ∀ r, G r ≤ h r) : ∀ {j : ℕ},
    RU h j (upw (j+1) G) 1
  | 0 => by
    have q := Upp.word m i upp_id mg gh
    rwa [zero_add] at q
  | j+1 => fun T z hz hT => by
    refine (RU.word m i mg gh hT).mono m i ?_
    rw [opow_one]
    exact ((add_le_add_iff_left _).mpr one_le_two).trans (two_le hz)

theorem RU.zv : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, RU h j F x → RU h j (Gen.zv (j+1) F) (x+2)
  | 0, F, x, q => RU.mono m i ((add_le_add_iff_left x).mpr one_le_two) (Upp.clo m i q)
  | j+1, F, y, q => fun T z hz hT => by
    have p := one_pow (y:=y) m i hz
    have s := (q T z hz hT).star m i
    refine (RU.zv s).mono m i ?_
    have w : 1 ≤ z*(ω:O)^y*ω := p.trans ((two_le p).trans' le_self_add)
    refine (two_le w).trans_eq ?_
    rw [show (2:O) = 1+1 from one_add_one_eq_two.symm,← add_assoc,opow_add,opow_add,opow_one,
      ← mul_assoc,← mul_assoc]
end

/-! ### The value -/

/-- The action after `n` copies. -/
noncomputable def xiF {k : ℕ} (A : Sem (k+1)) (g : O → O) : ℕ → Sem (k+1)
  | 0 => A
  | n+1 => zv k (limS (fun x => upw k g (xiF A g n x)))

noncomputable def hiE : ℕ → O
  | 0 => 1
  | n+1 => (hiE n+1)*ω+2

theorem hiE_lt : ∀ n : ℕ, hiE n < (ω:O)^((2*n+1 : ℕ):O)
  | 0 => by
    rw [hiE,Nat.mul_zero,Nat.zero_add,Nat.cast_one,opow_one]
    exact one_lt_omega0
  | n+1 => by
    have h := hiE_lt n
    have s : ∀ {a : O} (k : ℕ), 0 < k → a < (ω:O)^(k:O) → a+1 < (ω:O)^(k:O) := fun k hk ha =>
      (isPrincipal_add_omega0_opow _) ha (one_lt_opow.mpr ⟨one_lt_omega0,by exact_mod_cast hk.ne'⟩)
    have h1 := s (2*n+1) (Nat.succ_pos _) h
    rw [hiE,show 2*(n+1)+1 = (2*n+1)+1+1 by ring,show (2:O) = 1+1 from one_add_one_eq_two.symm,
      ← add_assoc]
    refine s _ (Nat.succ_pos _) (s _ (Nat.succ_pos _) ?_)
    rw [Nat.cast_succ (2*n+1+1),opow_add,opow_one,Nat.cast_succ (2*n+1),opow_add,opow_one]
    refine (mul_le_mul_left h1.le ω).trans_lt ?_
    exact lt_mul_of_one_lt_right (mul_pos (opow_pos _ omega0_pos) omega0_pos) one_lt_omega0

/-- Apply an action of type `k` to the words outside. -/
noncomputable def dnF (a : ℕ → O → O) : (k : ℕ) → Sem (k+1) → O → O
  | 0, F => F
  | k+1, F => dnF a k (F (upw k (a k)))

/-- `ω^ω^...^y`, with `N` powers. -/
noncomputable def twr : ℕ → O → O
  | 0, y => y
  | N+1, y => twr N ((ω:O)^y)

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

theorem dn_low : ∀ {N : ℕ} {F : Sem (N+2)} {y : O}, ω ≤ y → RL h a N F y →
    ∀ r, powF h (twr N y) r ≤ dnF a (N+1) F r
  | 0, F, y, _, q => q.2
  | N+1, F, y, l, ⟨_,y',l',b⟩ => by
    have w : ω ≤ y' := by
      by_contra q
      obtain ⟨n,rfl⟩ := lt_omega0.mp (not_le.mp q)
      have : (1:O)+(n:O) < ω := by exact_mod_cast natCast_lt_omega0 (1+n)
      exact absurd (l.trans l') (not_le.mpr this)
    rw [Ordinal.one_add_of_omega0_le w] at l'
    refine dn_low (F:=F (upw (N+1) (a (N+1)))) (y:=(ω:O)^y) (l.trans (right_le_opow y one_lt_omega0)) ?_
    exact b.mono m i (opow_le_opow_right omega0_pos l')

theorem dn_upp (ma : ∀ j, Monotone (a j)) (ah : ∀ j r, a j r ≤ h r) : ∀ {N : ℕ} {F : Sem (N+2)} {y : O},
    RU h N F y → ∀ r, dnF a (N+1) F r ≤ powF h (twr N y) r
  | 0, F, y, q => fun r => by
    have p := (q 0 (a 0) (ma 0) (fun r => by rw [powF_zero]; exact ah 0 r)).2 r
    rwa [zero_add] at p
  | N+1, F, y, q => by
    refine dn_upp ma ah (F:=F (upw (N+1) (a (N+1)))) (y:=(ω:O)^y) ?_
    have p := q _ 1 le_rfl (RU.alone m i (ma (N+1)) (ah (N+1)))
    rwa [one_mul] at p

variable {g : O → O} {N : ℕ}

theorem xi_low (ig : ∀ r, r ≤ g r) (ia : ∀ j r, r ≤ a j r) (c : ∀ r, h r ≤ g (wds a (N+1) r)) :
    ∀ n : ℕ, RL h a N (xiF (k:=N+1) (upw (N+1) (a (N+1))) g (n+1)) (lowE (n+1))
  | 0 => by
    have w := RW.words (h:=h) (a:=a) ia (j:=N) (G:=g ∘ a (N+1)) (fun r => (ia _ r).trans (ig _)) c
    rw [← upw_comp] at w
    have q := (w.star m i).zv m i
    have e : lowE (0+1) = 1 := by rw [lowE,lowE,zero_mul]; exact zero_add 1
    rw [e]
    exact q
  | n+1 => by
    have q := (xi_low ig ia c n).word ig
    have p : 0 < lowE (n+1) := (opow_pos _ omega0_pos).trans_le (lowE_ge n)
    exact (q.star m i).zv m i (mul_pos p omega0_pos)

theorem xi_upp (mg : Monotone g) (gh : ∀ r, g r ≤ h r) (ma : ∀ j, Monotone (a j))
    (ah : ∀ j r, a j r ≤ h r) : ∀ n : ℕ, RU h N (xiF (k:=N+1) (upw (N+1) (a (N+1))) g n) (hiE n)
  | 0 => RU.alone m i (ma _) (ah _)
  | n+1 => (((xi_upp mg gh ma ah n).word m i mg gh).star m i).zv m i

/-- **The value at depth `N+2`.** -/
theorem high_value (ig : ∀ r, r ≤ g r) (ia : ∀ j r, r ≤ a j r) (c : ∀ r, h r ≤ g (wds a (N+1) r))
    (mg : Monotone g) (gh : ∀ r, g r ≤ h r) (ma : ∀ j, Monotone (a j)) (ah : ∀ j r, a j r ≤ h r) :
    dnF a (N+1) (supS fun n => xiF (k:=N+1) (upw (N+1) (a (N+1))) g (2^(n+1))) =
      powF h (twr N ((ω:O)^(ω:O))) := by
  funext r
  refine le_antisymm (dn_upp m i ma ah (RU.sup fun n => (xi_upp m i mg gh ma ah _).mono m i
    ((hiE_lt _).le.trans (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le))) r) ?_
  refine dn_low m i (right_le_opow _ one_lt_omega0) (RL.mono m i ?_ (RL.sup m i (x:=fun n => lowE (2^(n+1))) fun n => ?_)) r
  · refine ((isNormal_opow one_lt_omega0).le_iff_forall_le isSuccLimit_omega0).mpr fun y hy => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hy
    refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => lowE (2^(n+1))) n)
    obtain ⟨t,ht⟩ : ∃ t, 2^(n+1) = t+1 := ⟨2^(n+1)-1,(Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    rw [ht]
    refine le_trans (opow_le_opow_right omega0_pos (Nat.cast_le.mpr ?_)) (lowE_ge t)
    have := Nat.lt_two_pow_self (n:=n+1)
    omega
  · obtain ⟨t,ht⟩ : ∃ t, 2^(n+1) = t+1 := ⟨2^(n+1)-1,(Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    rw [ht]
    exact xi_low m i ig ia c t
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
