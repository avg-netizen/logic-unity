import LogicUnity.CrossRepo.O7Gain2HowardCap

/-! Exact higher test for the K′ children. The required operation is to
find the first epsilon source reaching each double-power bill. -/
namespace LogicUnity.CrossRepo.O7Gain2
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O3Gain2Bound (N parent_good child_good)
open LogicUnity.CrossRepo.Gain2KPrimeProduct (r)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot KP_lim)
open LogicUnity.CrossRepo.RawNumericLeaves (value value_eq value_rank)
open LogicUnity.CrossRepo.DeepRequests (Cursor)
open LogicUnity.CrossRepo.O4Gain2OpAction (Read)
open LogicUnity.CrossRepo.Gain2KPrimeRetained (iterLx)
open scoped Ordinal
variable {a b x : O}

def Test (i : ℕ) (a : O) : Prop := E a ∧ Hit a (bill i a)

theorem tower_test (i : ℕ) : Test i (towerMinimum 2) := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  exact ⟨e,down h ((bill_code i).low e (ep e)) (bill_lt_bandTower e i).le⟩

theorem test_exists (i : ℕ) : ∃ a, IsLeast {a | Test i a} a := by
  obtain ⟨x,h,H⟩ := wellFounded_lt.has_min {a | Test i a} ⟨_,tower_test i⟩
  exact ⟨x,h,fun y hy => not_lt.mp (H y hy)⟩

noncomputable def liftBill (i : ℕ) : O := (test_exists i).choose

theorem liftBill_least (i : ℕ) : IsLeast {a | Test i a} (liftBill i) := (test_exists i).choose_spec

theorem liftBill_strict : StrictMono liftBill := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨e,h⟩ := (liftBill_least (i+1)).1
  obtain ⟨b,eb,_,_,ba,hb⟩ := reflect (bill_code i) e (ep e) h (bill_inc e i) 0 (ep e)
  exact ((liftBill_least i).2 ⟨eb,hb⟩).trans_lt ba

theorem below_lift : N < liftBill 1 := by
  obtain ⟨e,h⟩ := (liftBill_least 0).1
  exact (O3Gain2Bound.N_least.2 (uniform e 0 h)).trans_lt (liftBill_strict Nat.zero_lt_one)

/-- Simpler cofinal targets, with explicit band syntax for continuity. -/
noncomputable def stage (i : ℕ) (a : O) := (ω:O)^ω^R (key i) a

theorem stage_le (e : E a) (i : ℕ) : stage i a ≤ bill i a := by
  have l : R (key i) a ≤ depth (i+1) a := (keyMono e (Nat.le_succ _)).trans
    (le_add_self.trans le_add_self)
  exact ((isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone l)).trans
    (le_add_self.trans le_add_self)

theorem bill_lt_stage (e : E a) (i : ℕ) : bill i a < stage (i+2) a := by
  have l (j : ℕ) (h : j ≤ i+1) : depth j a < R (key (i+2)) a := by
    have lt : R (key j) a < R (key (i+2)) a := by
      rw [key_step e (i+1)]
      exact (keyMono e h).trans_lt (by simpa using
        (isNormal_mul_right (bpos (key (i+1)) a)).strictMono (big e))
    have pr : IsPrincipal (·+·) (R (key (i+2)) a) := isPrincipal_add_omega0_opow _
    have al := ((key_scale j).low e (ep e)).trans_lt lt
    exact pr (pr al al) (pair_lt pr lt)
  have pr : IsPrincipal (·+·) (stage (i+2) a) := isPrincipal_add_omega0_opow _
  have l0 := l 0 (Nat.zero_le _)
  have sm : a < stage (i+2) a := by
    simpa only [e] using! double_lt (((depth_code 0).low e (ep e)).trans_lt l0)
  exact pr (pr (pr sm sm) (pair_lt pr (double_lt l0))) (pair_lt pr (double_lt (l _ le_rfl)))

private noncomputable def up (t : BandTerm) : BandTerm := .node t 1 (.old 0)
private noncomputable def syntaxFor (i : ℕ) : BandTerm :=
  up (up (up (.node .root (i+2) (.old 0))))

private theorem up_spec (e : E a) {t : BandTerm} (v : t.Valid a) (l : a < t.val a) :
    (up t).Valid a ∧ a < (up t).val a ∧ (up t).val a = (ω:O)^t.val a := by
  have eq : (up t).val a = (ω:O)^t.val a := by simp [up,BandTerm.val]
  have h := e.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono l)
  exact ⟨⟨v,ep e,l.le,Nat.one_pos,opow_pos _ omega0_pos,h.trans_eq eq.symm⟩,h.trans_eq eq.symm,eq⟩

private theorem syntax_spec (e : E a) (i : ℕ) : (syntaxFor i).Valid a ∧
    a < (syntaxFor i).val a ∧ (syntaxFor i).val a = stage i a := by
  let t := BandTerm.node .root (i+2) (.old 0)
  have eq : t.val a = key i a := by
    have l : ((i+2:ℕ):O) = 1+((i:O)+1) := by rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add]; congr 1; omega
    change (ω:O)^a * ((i+2:ℕ):O) + 0 = _
    rw [e,l,add_zero,mul_add,mul_one]; rfl
  have lt : a < t.val a := by
    rw [eq]; exact lt_add_of_pos_right _ (mul_pos (ep e) (zero_lt_one.trans_le le_add_self))
  have v : t.Valid a := ⟨trivial,ep e,le_rfl,Nat.succ_pos _,opow_pos _ omega0_pos,lt⟩
  obtain ⟨v1,h1,e1⟩ := up_spec e v lt
  obtain ⟨v2,h2,e2⟩ := up_spec e v1 h1
  obtain ⟨v3,h3,e3⟩ := up_spec e v2 h2
  exact ⟨v3,h3,by rw [syntaxFor,e3,e2,e1,eq]; rfl⟩

theorem all_tests_iff (e : E a) : (∀ i, Test i a) ↔ Hit a (bandTower a 2) := by
  refine ⟨fun h => ?_,fun h i => ⟨e,down h ((bill_code i).low e (ep e))
    (bill_lt_bandTower e i).le⟩⟩
  have co (x) (hx : x < bandTower a 2) : ∃ i, x < bill i a := by
    rw [←bill_sup e] at hx; exact Ordinal.lt_iSup_iff.mp hx
  refine rowOne_right_at_limit hQ le_rfl (((bill_code 0).low e (ep e)).trans_lt
    (bill_lt_bandTower e 0)) ?_ ?_
  · intro x hx
    obtain ⟨i,hi⟩ := co x hx
    exact ⟨_,bill_lt_bandTower e i,hi⟩
  · intro x ax hx
    obtain ⟨i,hi⟩ := co x hx
    exact down (h i).2 ax hi.le

theorem liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2 := by
  let s := ⨆ i, liftBill i
  have lt (i : ℕ) : liftBill i < s := (liftBill_strict (Nat.lt_succ_self i)).trans_le
    (Ordinal.le_iSup liftBill (i+1))
  have es : E s := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    unfold s
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun i => (liftBill_least i).1.1.le.trans (lt i).le
  refine le_antisymm (Ordinal.iSup_le fun i => (liftBill_least i).2 (tower_test i))
    ((towerMinimum_least 2).2 ⟨es,(all_tests_iff es).mp ?_⟩)
  intro i
  refine ⟨es,down (b := stage (i+2) s) ?_ ((bill_code i).low es (ep es)) (bill_lt_stage es i).le⟩
  obtain ⟨v,_,eq⟩ := syntax_spec es (i+2)
  rw [←eq]
  apply rowOne_of_cofinal_bandTerms hQ es v (by exact trivial)
  intro x hx
  obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp hx
  let m := max j (i+2)
  obtain ⟨em,hm⟩ := (liftBill_least m).1
  obtain ⟨vm,low,ev⟩ := syntax_spec em (i+2)
  refine ⟨_,lt m,hj.trans_le (liftBill_strict.monotone (le_max_left _ _)),em,vm,down hm low.le ?_⟩
  rw [ev]
  exact (stage_le em _).trans ((strictMono_nat_of_lt_succ (fun k => bill_inc em k)).monotone
    (le_max_right j (i+2)))

open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.TrackA (Delta)
open LogicUnity.CrossRepo.Gain2CalibNest (H)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop)
open LogicUnity.CrossRepo.O5Gain2NextEps (jump)

/-- Arbitrarily many nested point heads and sequential applications,
with a fresh finite spine length allowed at each head. -/
inductive Heads : Transformer → Prop
  | base : Heads Delta
  | head (j : ℕ) {S} : Heads S → Heads (H j S (fun _ => 0))

inductive Stack : Op → Prop
  | base : Stack kfop
  | push {S g} : Heads S → Stack g → Stack (S g)

theorem heads_rate {S} (d : Heads S) : ∃ t, Scale 0 t ∧ Rate 0 t S ∧
    ∀ {a}, E a → t a < a^ω := by
  induction d with
  | base => exact ⟨id,seed 0,delta (seed 0),fun e => epsilon_lt_omega_power e⟩
  | head j _ ih =>
    obtain ⟨t,v,r,l⟩ := ih
    exact ⟨_,append v (j+1) zero_le,headRate j zero_le v r,
      fun e => principal e (l e) (pair_lt (principal e) (key_lt e _))⟩

theorem stack_code {g} (d : Stack g) : ∃ F, Code 0 F ∧ Pays 0 F g ∧
    ∀ {a}, E a → F a < stage 2 a := by
  induction d with
  | base => exact ⟨_,fee_code 0,kf_cost,fun e => le_self_add.trans_lt (bill_lt_stage e 0)⟩
  | push u _ ih =>
    obtain ⟨F,f,s,l⟩ := ih
    obtain ⟨t,v,r,b⟩ := heads_rate u
    refine ⟨_,code f v zero_le,r le_rfl f s,fun {a} e => ?_⟩
    have pr : IsPrincipal (·+·) (stage 2 a) := isPrincipal_add_omega0_opow _
    have lo : a*ω ≤ R (key 2) a := by
      have eq : R (key 0) a = a*a := by
        simp only [key,R,TransfinitePowers.kx,Nat.cast_zero,zero_add,mul_one,opow_add,e]
      exact (mul_le_mul_right (omega_lt_of_epsilon e).le a).trans (eq.ge.trans (keyMono e (Nat.zero_le _)))
    have top : a^ω ≤ (ω:O)^R (key 2) a := by
      rw [epsilon_omega_power_as_power e]; exact (isNormal_opow one_lt_omega0).monotone lo
    exact pr (l e) (pair_lt pr ((isNormal_opow one_lt_omega0).strictMono ((b e).trans_le top)))

theorem stacks_bounded {g} (d : Stack g) (ha : Test 2 a) (xa : x < a) : g x < a := by
  obtain ⟨F,f,s,l⟩ := stack_code d
  exact s ha.1 (ep ha.1) (down ha.2 (f.low ha.1 (ep ha.1))
    ((l ha.1).le.trans (stage_le ha.1 2))) x xa

/-- A common bound even for arbitrary suprema of these stacks at N,
followed by the entire O5 jump construction. -/
theorem stack_barrier {ι : Type*} [Small.{0} ι] {g : ι → Op} (d : ∀ i, Stack (g i)) :
    (⨆ j : ℕ, jump^[j] (⨆ i, g i N)) < liftBill 3 ∧ liftBill 3 < towerMinimum 2 := by
  obtain ⟨e,h⟩ := (liftBill_least 3).1
  have n := below_lift.trans (liftBill_strict (show 1 < 2 by omega))
  have l : (⨆ i, g i N) ≤ liftBill 2 := Ordinal.iSup_le fun i =>
    (stacks_bounded (d i) (liftBill_least 2).1 n).le
  exact ⟨jump_cap e h (l.trans_lt (liftBill_strict (by omega))),
    (liftBill_strict (show 3 < 4 by omega)).trans_le ((liftBill_least 4).2 (tower_test 4))⟩

theorem parent_eq : r KPRoot = ⨆ m : ℕ, r (child (2^(m+1))) := by
  have hb : Cursor.root.Bounded := by
    have h3 := Cursor.root.start_ge
    refine ⟨?_,by simp [Cursor.root]⟩
    change 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧
      0 < Cursor.root.start
    omega
  obtain ⟨hk,hE⟩ := KP_lim.raw Cursor.root hb
  rw [← DeepRequests.Block.rows_eq] at hk
  refine value_eq (.lim _ (fun m => (child (2^(m+1))).rows) hk ?_ ?_)
  · intro m
    rw [DeepRequests.Block.rows_eq,DeepRequests.Block.rows_eq]
    exact hE (m+1)
  · exact fun _ => value_rank (child_good _).ranked

theorem parent_cut : towerMinimum 2 ≤ r KPRoot ↔
    ∀ i, ∃ m : ℕ, liftBill i < r (child (2^(m+1))) := by
  rw [parent_eq,←liftBill_sup]
  constructor
  · intro h i
    exact Ordinal.lt_iSup_iff.mp (((liftBill_strict (Nat.lt_succ_self i)).trans_le
      (Ordinal.le_iSup liftBill (i+1))).trans_le h)
  · intro h
    exact Ordinal.iSup_le fun i => (Ordinal.lt_iSup_iff.mpr (h i)).le

theorem parent_strict_cut : towerMinimum 2 < r KPRoot ↔
    ∃ m : ℕ, ∃ x < r (child (2^(m+1))), ∀ i, liftBill i ≤ x := by
  rw [parent_eq,←liftBill_sup,Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨m,h⟩; exact ⟨m,_,h,Ordinal.le_iSup _⟩
  · rintro ⟨m,x,h,l⟩; exact ⟨m,(Ordinal.iSup_le l).trans_lt h⟩

theorem howard_cut : howardThreshold ≤ r KPRoot ↔
    ∀ k, ∃ m : ℕ, towerMinimum k < r (child (2^(m+1))) := by
  rw [parent_eq]
  exact ⟨fun h k => Ordinal.lt_iSup_iff.mp ((tower_lt_howard k).trans_le h),
    fun h => Ordinal.iSup_le fun i => (Ordinal.lt_iSup_iff.mpr (h i)).le⟩

theorem read_strict {n : ℕ} (h : Read (iterLx n) x) : x < r KPRoot := by
  have pad (k : ℕ) : Read (iterLx (n+k)) x := by
    induction k with
    | zero => exact h
    | succ k ih => exact (O5Gain2NextEps.read_jump ih).weaken (O5Gain2NextEps.iter_lt_jump x 0).le
  have d := O5Gain2NextEps.child_of_read (O5Gain2NextEps.read_jump (pad (2^n-(n+1))))
  have eq : n+(2^n-(n+1))+1 = 2^n := by have := Nat.lt_two_pow_self (n := n); omega
  rw [eq] at d
  have st : Gain2StrictDesc.Step0 KPRoot (child (2^n)) := .lim n KP_lim
  exact (O5Gain2NextEps.iter_lt_jump x 0).trans_le (d.trans (parent_good.1.down (.single st)).2)

theorem read_target (h : ∀ i, ∃ n, Read (iterLx n) (liftBill i)) :
    towerMinimum 2 ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 := by
  refine ⟨?_,parent_good.2⟩
  rw [←liftBill_sup]
  refine Ordinal.iSup_le fun i => ?_
  obtain ⟨n,hn⟩ := h i
  exact (read_strict hn).le

theorem read_one_target {n} (h : Read (iterLx n) (towerMinimum 2)) :
    towerMinimum 2 < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 := ⟨read_strict h,parent_good.2⟩

#print axioms read_strict
#print axioms read_one_target
#print axioms stage_le
#print axioms bill_lt_stage

#print axioms heads_rate
#print axioms stack_code
#print axioms stacks_bounded
#print axioms stack_barrier
#print axioms parent_eq
#print axioms parent_cut
#print axioms parent_strict_cut
#print axioms howard_cut
#print axioms read_target
#print axioms liftBill_least
#print axioms liftBill_strict
#print axioms below_lift
#print axioms all_tests_iff
#print axioms liftBill_sup
end LogicUnity.CrossRepo.O7Gain2
