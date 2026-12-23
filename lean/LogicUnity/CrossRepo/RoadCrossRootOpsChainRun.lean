import LogicUnity.CrossRepo.RoadCrossRootOpsStretch
import LogicUnity.CrossRepo.RoadCrossRootOpsSlowName

/-!
# CROSS-ROOT: an explicit bound for runs in the chain cones

* **`stretch_chain`**: in the cone of a chain root a stretch of rules 2 and 5 on a tape with `L` rows has at most `3L/2` steps and ends with at most `L + L²` rows.
* **`run_chain`**: if every step raises the counter by one, the run from `k` on a tape `P` of rank `x` ends at most at `H^g_x (m²+3m)` with `m = max k |P|` and the explicit step `chainG`.
* **`run_chain_fast`**, `run_chain_name`, **`steps_chain`**: for `x ≥ ω` it is below `F_x (m²+3m+4)`, the fast-growing function of the same rank. With the lower bound: `H_x k ≤ run ≤ F_x (m²+3m+4)`.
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
variable {A B N P Q R : Pat} {x y : O} {t d i j k m n L : ℕ} {u : CNam}

/-! ## Stretches in the chain cones -/

theorem stretch_zero (r : Ranked P) (c : Raw.case P ≠ .M ∧ Raw.case P ≠ .del) : stretch P r = 0 ∧ stopT P r = P := by
  have : stretch P r = 0 := (Nat.find_eq_zero _).mpr c
  exact ⟨this,tie_still c _⟩
theorem stretch_next (r : Ranked P) (q : Ranked Q) (c : Raw.case P = .M) (e : M P = some Q) : stretch P r = stretch Q q + 1 ∧ stopT P r = stopT Q q := by
  have t : tie1 P = Q := by simp only [tie1,c,e,Option.getD_some]
  have h : stretch P r = stretch Q q + 1 := by
    refine (Nat.find_eq_iff _).mpr ⟨?_,fun j l => ?_⟩
    · rw [tie,t]; exact Nat.find_spec (stop_ex q)
    · cases j with
      | zero => exact fun h => h.1 c
      | succ j => rw [tie,t]; exact Nat.find_min (stop_ex q) (by unfold stretch at l; omega)
  exact ⟨h,by change tie (stretch P r) P = _; rw [h,tie,t]; rfl⟩

open Shape in
/-- With any prices for the numbers of copied rows, the cost of the last row bounds the whole stretch. -/
theorem stretch_cost (r : HasRankRaw P x) (h : Root P) {g : ℕ → Kd} (e : P = tape g m) (G : Shape.Good g (m+1)) :
    stretch P ⟨x,r⟩ ≤ cost (fun _ => 1) g m ∧ (stopT P ⟨x,r⟩).length ≤ m + cost (fun s => s) g m := by
  have len : ∀ {P : Pat} {g : ℕ → Kd} {m : ℕ}, P = tape g m → P.length = m := fun e => by rw [e,tape_length]
  have triv : ∀ {P : Pat} (r : Ranked P) {g : ℕ → Kd} {m : ℕ}, P = tape g m → Raw.case P ≠ .M ∧ Raw.case P ≠ .del →
      stretch P r ≤ cost (fun _ => 1) g m ∧ (stopT P r).length ≤ m + cost (fun s => s) g m := fun {P} r {g m} e c => by
    obtain ⟨a,b⟩ := stretch_zero r c
    rw [a,b,len e]; exact ⟨Nat.zero_le _,Nat.le_add_right _ _⟩
  induction r generalizing g m with
  | zero c => exact triv _ e (by rw [c]; decide)
  | del c r _ => exact absurd c h.free.here
  | succ c r _ => exact triv _ e (by rw [c]; decide)
  | lim f q c a b _ => exact triv _ e (by rw [c]; decide)
  | @trans p q _ c a r ih =>
    have ec : rawStep p 0 = some q := by simp [rawStep,c,a]
    have n3 : 3 ≤ m := by
      have := h.valid.starts.length_le
      rw [len e] at this
      refine lt_of_le_of_ne this fun x => ?_
      have : Raw.case p = .zero := by
        unfold Raw.case; rw [if_pos (by rw [len e]; exact x.symm)]
      rw [this] at c; cases c
    obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
    have mv : Shape.Rule5 (g (n+1)) := by
      have L := G (n+1) (by omega) (by omega)
      have nn : copied (tape g (n+1)) ≠ none := fun z => by
        rw [← e] at z; unfold Raw.M at a; rw [z] at a; cases a
      have kd : ∀ {s l}, row g (n+1) = (s,l) → Raw.case p = if s.take 3 = [0,1,2] ∧ s.length = 6 ∧ l = 3 then .limit
          else if s.take 3 = [0,1,2] ∧ s.length = 5 then .successor else .M := fun {s l} q => by
        unfold Raw.case
        rw [e,if_neg (by simp; omega),if_neg nn,tape_succ,q,kind_concat (by simp; omega)]
      cases k : g (n+1) with
      | B => have := (law_B k).mp L; omega
      | R => rw [kd (row_R k),if_neg (by simp),if_pos (by simp)] at c; cases c
      | N a => rw [kd (row_N k),if_pos (by simp)] at c; cases c
      | _ => trivial
    obtain ⟨h',m',s,run,G',l1,l2,co⟩ := step_cost (by omega) G mv
    rw [← e] at run
    obtain rfl := Option.some.inj (a.symm.trans run)
    obtain ⟨b1,b2⟩ := ih (h.child ec) rfl G'
    obtain ⟨s1,s2⟩ := stretch_next ⟨_,.trans c a r⟩ ⟨_,r⟩ c a
    have c1 := co fun _ => 1
    have c2 := co fun s => s
    rw [s1,s2]
    exact ⟨by omega,by omega⟩

/-- **Stretches of rules 2 and 5 in the chain cones**: at most `3L/2` steps, at most `L + L²` rows at the end. -/
theorem stretch_chain (w : Reaches (family epsStep i) P) (r : Ranked P) :
    2*stretch P r ≤ 3*P.length ∧ (stopT P r).length ≤ P.length+P.length*P.length := by
  obtain ⟨x,r⟩ := r
  have h := (rootAt epsilon_jump i).1.reached w
  obtain ⟨g,m,e,G⟩ := Shape.cone_lawful w
  have l : P.length = m := by rw [e,Shape.tape_length]
  have two := h.valid.starts.length_le
  have m1 : 1 ≤ m := by rw [l] at two; exact (show 1 ≤ base.length by decide).trans two
  obtain ⟨a,b⟩ := stretch_cost r h e G
  have c1 := Shape.cost_one G m m1 (by omega)
  have c2 := Shape.cost_len G m m1 (by omega)
  rw [l]
  exact ⟨by omega,by omega⟩

/-! ## The bound -/

/-- Counter and rows after a stretch, both at most `m` before it. -/
def chainS (m : ℕ) : ℕ := m*m+3*m
theorem chainS_mono : Monotone chainS := fun a b l => by unfold chainS; nlinarith
/-- The step of the bound: one step of rule 3 or 4 and the next stretch. -/
def chainG (m : ℕ) : ℕ := chainS (2^(m+1)*(m+1)+m+1+1)

/-- **An explicit upper bound for the final counter when every step counts**, for all tapes of the chain cones. -/
theorem run_chain (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (k : ℕ) :
    runK 1 1 P ⟨x,r⟩ k ≤ hG chainG (coneSeq (family epsStep i)) x (chainS (max k P.length)) := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  refine run_upper h rR chainS_mono (fun m => by unfold chainS; nlinarith) (fun Q w q k m a b => ?_) w r k
  obtain ⟨c1,c2⟩ := stretch_chain w q
  have := Nat.mul_le_mul b b
  have big : m ≤ m*m := Nat.le_mul_self m
  unfold chainS
  constructor <;> omega

theorem chainG_le (s : O → ℕ → O) (n : ℕ) : chainG n + 4 ≤ fO s 3 (n+4) := by
  refine le_trans ?_ (fO_three (s:=s) (n:=n+4) (by omega))
  have p1 : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have p0 := Nat.two_pow_pos n
  -- `callB ≤ 8·4^n`
  have a : 2^(n+1)*(n+1)+n+1+1 ≤ 4*(2^n*2^n) := by
    have : 2^(n+1)*(n+1) ≤ 2*(2^n*2^n) := by
      rw [pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p1)
    nlinarith
  have b : chainG n + 4 ≤ 32*((2^n*2^n)*(2^n*2^n)) := by
    unfold chainG
    have := chainS_mono a
    have q : 1 ≤ 2^n*2^n := Nat.mul_pos p0 p0
    generalize 2^n*2^n = z at *
    refine (Nat.add_le_add_right this 4).trans ?_
    unfold chainS; nlinarith
  refine b.trans ?_
  calc 32*((2^n*2^n)*(2^n*2^n)) = 2^(4*n+5) := by rw [show 4*n+5 = 5+(n+n+(n+n)) by omega]; simp only [pow_add]; norm_num
    _ ≤ 2^(2^(n+4+1)) := Nat.pow_le_pow_right (by omega) (by rw [show n+4+1 = n+5 by omega,pow_add]; omega)

/-- **The run is below the fast-growing function of the same rank**, for `x ≥ ω`. -/
theorem run_chain_fast (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (inf : ω ≤ x) (k : ℕ) :
    runK 1 1 P ⟨x,r⟩ k + 4 ≤ fastT ⟨P,x,r⟩ (chainS (max k P.length) + 4) := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  rw [fastT_eq h w r]
  have := hG_fO (g:=chainG) (cone_system h rR) (c:=4) le_rfl (chainG_le _) (x:=x)
    (by rw [three_add inf]; exact (literal_rank_spectrum rR).mp ⟨P,w,r⟩) (chainS (max k P.length))
  rw [three_add inf] at this
  exact (Nat.add_le_add_right (run_chain w r k) 4).trans this

open CNam in
/-- With names: `H_u k ≤ run` and `run + 4 ≤ F_u (m²+3m+4)`, `m = max k |P|`. -/
theorem run_chain_name (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (inf : (1:CNam).mulW ≤ u) (k : ℕ) :
    hardy u k ≤ runK 1 1 P ⟨_,r⟩ k ∧ runK 1 1 P ⟨_,r⟩ k + 4 ≤ fast u (chainS (max k P.length) + 4) := by
  have l : ω ≤ u.ord := by have := le_ord.mp inf; rwa [ord_mulW,ord_one,one_mul] at this
  refine ⟨?_,by rw [← fastT_name ⟨i,w⟩ r]; exact run_chain_fast w r l k⟩
  rw [run_full]; exact steps_name ⟨i,w⟩ r k

/-- **The number of all steps** of the run from `k`. -/
theorem steps_chain (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (inf : ω ≤ x) (k : ℕ) :
    k + stepsK 1 1 P ⟨x,r⟩ k + 4 ≤ fastT ⟨P,x,r⟩ (chainS (max k P.length) + 4) := by
  rw [← run_full]; exact run_chain_fast w r inf k
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stretch_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_chain_fast
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_chain_name
