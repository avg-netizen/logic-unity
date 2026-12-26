import LogicUnity.CrossRepo.CodexCrossRootLowGraph

/-!
# CROSS-ROOT. Reading indices above C

Each higher step of the above-C table either keeps the value unchanged
or lands on a fixed point of epsilon. The two remaining operations on
the bottom base add the rank of a block to the old index.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {F : O → O}

def higherBase : BaseSpec → Bool
  | .base | .eps => false
  | _ => true

def higher : EpsStep → Bool
  | .feed b _ | .emit b _ => higherBase b
  | _ => true

def higherB (f n : ℕ) : Bool :=
  if n%4 = 0 ∨ n%4 = 1 then decide (0 < f ∧ 2 ≤ (n/4).unpair.1 % 5) else true

theorem higherBase_eq (f n : ℕ) :
    higherBase (decodeBase f n) = decide (0 < f ∧ 2 ≤ n%5) := by
  cases f with
  | zero => simp [higherBase,decodeBase]
  | succ f =>
    simp only [decodeBase]
    split_ifs <;> simp only [higherBase] <;> symm
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
    · exact decide_eq_true (by omega)
    · exact decide_eq_true (by omega)

theorem higherB_eq (f n : ℕ) : higher (decodeEpsStep f n) = higherB f n := by
  simp only [higherB,decodeEpsStep]
  by_cases h : n%4 = 0
  · simp only [h,if_true,higher,higherBase_eq,true_or]
  by_cases t : n%4 = 1
  · rw [if_neg h,if_pos t,if_pos (Or.inr t)]; exact higherBase_eq _ _
  simp only [h,t,or_self,if_false]
  split_ifs <;> rfl

@[rcomp] theorem c_higherB : Computable fun p : ℕ × ℕ => higherB p.1 p.2 := by
  unfold higherB; comp

theorem fixed_sec (g : Jumps T F) (a : 0 < d) (v : x ∈ Set.range (level π F d)) :
    ε_ x = x :=
  le_antisymm ((eps_least g x).trans_eq (base_fix_of_sec π g.normal (g.eps.pos 0) a v))
    epsilon_jump.normal.strictMono.le_apply

theorem higherBase_ok {b : BaseSpec} (h : higherBase b = true)
    (ok : baseOk epsStep f b = true) :
    ∃ F, Jumps (evalBase epsStep b) F ∧ ∀ y, ε_ (F y) = F y := by
  cases b with
  | base | eps => cases h
  | attach p b =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π,t⟩ := posOk_sound epsilon_jump a
    obtain ⟨F,g⟩ := baseOk_sound epsilon_jump c
    exact ⟨_,t.atOne g,fun y => fixed_sec (π:=π) g zero_lt_one ⟨y,rfl⟩⟩
  | inscribe p V b =>
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,bv⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨π,t⟩ := posOk_sound epsilon_jump a
    obtain ⟨d,v⟩ := blockOk_sound epsilon_jump bv
    obtain ⟨F,g⟩ := baseOk_sound epsilon_jump c
    exact ⟨_,t.coefficient v g,fun y => fixed_sec (π:=π) g v.positive ⟨y,rfl⟩⟩
  | large b =>
    obtain ⟨F,g⟩ := baseOk_sound (b:=b) epsilon_jump ok
    refine ⟨_,g.large,fun y => le_antisymm ?_ epsilon_jump.normal.strictMono.le_apply⟩
    exact (eps_least g _).trans_eq ((large_mem g.normal g.eps).mp ⟨y,rfl⟩).1

theorem fromBase_fix (fixed : ∀ y, ε_ (F y) = F y) (z d : O) :
    fromBase F z d = z ∨ ε_ (fromBase F z d) = fromBase F z d := by
  rcases eq_or_ne d 0 with rfl|n
  · left; rw [fromBase,pre_zero]
  obtain ⟨y,rfl⟩ := one_add_form n
  right
  rw [fromBase,pre_add]; exact fixed _

theorem higher_ok {s : EpsStep} (h : higher s = true) (ok : stepOk epsStep f s = true)
    (b : Block U (ε_ x)) (l : 0 < U.length) :
    ∃ y, Block (evalStep epsStep U s) y ∧ (y = ε_ x ∨ ε_ y = y) := by
  have ex := omega0_opow_epsilon x
  cases s with
  | feed B n =>
    obtain ⟨F,g,t⟩ := higherBase_ok h ok
    have a := fromBase_adv g ex
    have u : Block U (fromBase F (ε_ x) 0) := by rwa [fromBase,pre_zero]
    exact ⟨_,a.feeds u l n,fromBase_fix t _ _⟩
  | emit B ds =>
    obtain ⟨hb,hd⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨F,g,t⟩ := higherBase_ok h hb
    have a := fromBase_adv g ex
    have u : Block U (fromBase F (ε_ x) 0) := by rwa [fromBase,pre_zero]
    obtain ⟨d,k,_⟩ := emit_value a ds u l (digitsOk_blocks epsilon_jump hd)
    exact ⟨_,k,fromBase_fix t _ _⟩
  | reader p B n =>
    obtain ⟨hp,hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π,t⟩ := posOk_sound epsilon_jump hp
    obtain ⟨F,g⟩ := baseOk_sound epsilon_jump hb
    refine ⟨_,t.copies g b ex l n,?_⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      rw [Function.iterate_succ_apply']
      have u : 0 < (sliding π F)^[n] (ε_ x) := (t.copies g b ex l n).positive
      exact .inr (fixed_sec (π:=π) g u (next_spec (level_normal g.normal g.eps π _) _).1.2)
  | move B n =>
    obtain ⟨F,g⟩ := baseOk_sound epsilon_jump ok
    refine ⟨_,g.axis_copies b ex l n,?_⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      rw [Function.iterate_succ_apply']
      let z := (Decreasing.ascend (firstLevel F))^[n] (ε_ x)
      exact .inr (fixed_sec (π:=z) g zero_lt_one (next_spec (level_normal g.normal g.eps z 1) z).1.2)

/-- The two bottom steps on a block with known epsilon index. -/
theorem add_feed (b : Block U (ε_ x)) (l : 0 < U.length) :
    Block (U ++ feed epsStep (slot U)) (ε_ (x+ε_ x)) := by
  have t := (fromBase_adv epsilon_jump (omega0_opow_epsilon x)).feed_rank
    (U:=U) (a:=0) (by rwa [fromBase,pre_zero]) l
  rwa [zero_add,show fromBase εF (ε_ x) 0 = ε_ x by rw [fromBase,pre_zero],
    RoadCrossRoot.JumpChain.fromBase_eps] at t

theorem add_digit (b : Block U (ε_ x)) (l : 0 < U.length) (v : Block V y) :
    Block (U ++ Product.placed epsStep V (slot U)) (ε_ (x+y)) := by
  have t := (fromBase_adv epsilon_jump (omega0_opow_epsilon x)).index v
    (U:=U) (a:=0) (by rwa [fromBase,pre_zero]) l
  rwa [zero_add,RoadCrossRoot.JumpChain.fromBase_eps] at t

end LogicUnity.CrossRepo.CodexCrossRoot
