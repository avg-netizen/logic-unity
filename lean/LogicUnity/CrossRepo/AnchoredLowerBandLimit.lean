import LogicUnity.CrossRepo.OriginalMultipleLowerLimit
import LogicUnity.CrossRepo.AnchoredUpperBandCarry

/-! Once a leading chart carries all proper finite omega bands,
the exact lower-band limit depends only on its calibrated base,
not on the particular leading exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem anchored_lower_coefficient_phase (hR : presents (·≤1) true R)
    {A : O→O} (low : ∀ {a : O}, (ω:O)^a=a → a≤A a) (d : ℕ)
    (carry : HasAnchoredUpperCarry R A d) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (A a+higherOmegaPower a d) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → u≤a →
      (R 1 a (A a+higherOmegaPower a d*(1+u)) ↔ a∈Set.range (pureStages d f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,pureStages,rangeHierarchy_zero]
      exact base ea
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have H := carry [1+q]
        (pureStage_base d hf fe q) (pureStage_eps d hf fe q)
        (fun {x} ex cx=>by
          simp only [UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,add_zero]
          exact ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans
            ((show (1+q:O)≤UpperBand.floor [1+q] from le_max_left _ _).trans cx.le)))
        ea (by simpa only [UpperBand.floor,max_eq_left zero_le] using ca)
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,←add_assoc,pureStages,rangeHierarchy_succ]
      simpa only [UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,
        add_zero,pureStages,add_assoc] using H
    · rw [pureStage_limit d hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right (A a)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have lb := low ea
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤A a+higherOmegaPower a d*(1+j) := lb.trans le_self_add
        exact (ih j ju a ea (ju.le.trans ua)).mp (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<A a+higherOmegaPower a d*u := by
          have K := M.strictMono (lim.bot_lt : (0:O)<u)
          change A a+higherOmegaPower a d*0<
            A a+higherOmegaPower a d*u at K
          rw [mul_zero,add_zero] at K
          exact lb.trans_lt K
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

theorem anchored_plus_lower_omega_range (hR : presents (·≤1) true R)
    {A : O→O} (low : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (carry : ∀ d, HasAnchoredUpperCarry R A d) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (A a) ↔ a∈Set.range f))
    (n : ℕ) : ∀ {a : O}, (ω:O)^a=a →
    (R 1 a (A a+higherOmegaPower a n) ↔ a∈Set.range (lowerOmegaPowerRange f n)) := by
  induction n with
  | zero =>
    intro a ea
    have H := carry 0 [] hf fe
      (fun {x} ex _=>by simpa only [UpperBand.eval_nil,add_zero] using base ex)
      ea (by exact epsilon_pos ea)
    simpa only [lowerOmegaPowerRange,UpperBand.eval_nil,add_zero] using H
  | succ n ih =>
    intro a ea
    let g := lowerOmegaPowerRange f n
    have hg := lowerOmegaPowerRange_base hf n
    have N := pureDiag_normal n hg
    have H := anchored_lower_coefficient_phase hR low n (carry n) hg
      (lowerOmegaPowerRange_eps hf n) ih a a ea le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step n] at H
    change R 1 a (A a+higherOmegaPower a (n+1)) ↔ a∈Set.range (deriv (pureDiag n g))
    rw [mem_range_deriv N]
    refine H.trans ⟨?_,fun fx=>⟨0,fx⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤pureDiag n g a := N.strictMono.le_apply
    exact le_antisymm (((pureStage_normal n hg a).monotone zero_le).trans_eq hi) lo

theorem anchored_plus_lower_limit (hR : presents (·≤1) true R)
    {A : O→O} (Agt : ∀ {a : O}, (ω:O)^a=a → a<A a)
    (carry : ∀ d, HasAnchoredUpperCarry R A d) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (A a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (A a+a^(ω*2)) ↔ a∈Set.range (lowerOmegaLimitRange f) := by
  let B := A a
  let M := (isNormal_add_right B).comp
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp (isNormal_add_right (ω:O)))
  have eq : (ω:O)*2=ω+ω := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,lowerOmegaLimit_range hf]
  have mon (n : ℕ) : B+higherOmegaPower a n<B+a^(ω+ω) := by
    have K := M.strictMono (natCast_lt_omega0 n)
    simpa only [higherOmegaPower,Function.comp_apply] using K
  have low : a<B := Agt ea
  constructor
  · intro reach n
    exact (anchored_plus_lower_omega_range hR (fun e=>(Agt e).le) carry hf fe base n ea).mp
      (rowOne_between hR le_rfl (low.le.trans le_self_add) (mon n).le reach)
  · intro all
    have ltA : a<B+a^(ω+ω) := low.trans_le le_self_add
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl ltA (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xa
    obtain ⟨j,jw,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xa
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jw
    exact rowOne_between hR le_rfl ax xj.le
      ((anchored_plus_lower_omega_range hR (fun e=>(Agt e).le) carry hf fe base n ea).mpr (all n))


theorem multiple_successor_plus_lower_limit (hR : presents (·≤1) true R)
    {k j : ℕ} (kp : 2≤k) (jp : 0<j) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x → (R 1 x (multipleSuccessorPower x k j) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a k j+omegaMultiplePower a 2) ↔ a∈Set.range (lowerOmegaLimitRange f) := by
  simpa only [omegaMultiplePower,Nat.cast_two] using
    anchored_plus_lower_limit hR
      (fun e=>epsilon_lt_multipleSuccessorPower e (by omega : 0<k) j)
      (multiple_successor_upper_band_carry hR kp jp) hf fe base ea

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.multiple_successor_plus_lower_limit
