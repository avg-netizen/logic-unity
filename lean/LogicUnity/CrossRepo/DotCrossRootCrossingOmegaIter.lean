import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaClose
import LogicUnity.CrossRepo.RoadCrossRootIncOmega
import LogicUnity.CrossRepo.DotCrossRootInternalComposeOmega
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

def block (a : ℕ) : Pat := [nodeRow 0 a,nodeRow 0 (a+1),closeRow a]
def iter (H : Pat) : ℕ→Pat
  | 0 => H
  | n+1 => close (iter H n)

theorem close_block (H : Pat) : close H=H++block (off H) := by
  simp [close,host,leaf,block,off,List.append_assoc]
theorem iter_len (H : Pat) (n : ℕ) : (iter H n).length=H.length+3*n := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter,close_block];simp [block,ih];omega

theorem block_shift {a d : ℕ} (lo : 3≤a) :
    (block a).map (mapRow (sh a d))=block (a+d) := by
  simp [block,nodeRow,closeRow,mapRow,sh,show 0<a by omega,show 1<a by omega,show 2<a by omega,
    show ¬a+1<a by omega,show ¬a+2<a by omega,show ¬a+3<a by omega,
    show a+1+d=a+d+1 by omega,show a+2+d=a+d+2 by omega,show a+3+d=a+d+3 by omega]

theorem iter_copies {H : Pat} (h : Valid H) (n : ℕ) :
    iter H n=H++RawTransientClosure.copies (off H) (block (off H)) n := by
  have lo : 3≤off H := by have :=h.base_len;unfold off;omega
  induction n with
  | zero => simp [iter,RawTransientClosure.copies]
  | succ n ih =>
    rw [iter,close_block,RawTransientClosure.copies,←List.append_assoc,←ih,show (block (off H)).length=3 by rfl,block_shift lo]
    rw [show off (iter H n)=off H+3*n by simp [off,iter_len];omega]

def count (k n : ℕ) : ℕ := (k+3)*2^n-3
def gain (k n : ℕ) : ℕ := (k+3)*(2^n-1)
theorem count_ge (k n : ℕ) : 3≤(k+3)*2^n := by
  calc
    3 ≤ k+3 := by omega
    _ ≤ (k+3)*2^n := by
      have := Nat.one_le_two_pow (n:=n)
      exact Nat.le_mul_of_pos_right _ (by omega)
theorem count_zero (k : ℕ) : count k 0=k := by simp [count]
theorem count_succ (k n : ℕ) : count k (n+1)=count k n+count k n+3 := by
  have h := count_ge k n
  simp only [count,pow_succ,Nat.mul_assoc]
  rw [←Nat.mul_assoc (k+3)]
  omega
theorem count_add (k n : ℕ) : count k n+3=(k+3)*2^n := by
  unfold count
  exact Nat.sub_add_cancel (count_ge k n)
theorem gain_zero (k : ℕ) : gain k 0=0 := by simp [gain]
theorem gain_succ (k n : ℕ) : gain k (n+1)=gain k n+count k n+3 := by
  have h := count_add k n
  have pos := Nat.one_le_two_pow (n:=n)
  unfold gain
  rw [pow_succ,show 2^n*2-1=(2^n-1)+2^n by omega,Nat.mul_add,←h]
  omega

theorem iter_flat {H : Pat} {k : ℕ} (f : Flat H k) (n : ℕ) : Flat (iter H n) (count k n) := by
  induction n with
  | zero => simpa [iter,count_zero] using f
  | succ n ih => rw [iter,count_succ]; exact flat_close ih

theorem iter_rank {H : Pat} {k : ℕ} (f : Flat H k) {x : O} (r : HasRankRaw H x) (n : ℕ) :
    HasRankRaw (iter H n) (x+(gain k n:O)) := by
  induction n with
  | zero => simpa [iter,gain_zero] using r
  | succ n ih =>
    rw [iter,gain_succ,show gain k n+count k n+3=gain k n+(count k n+3) by omega,Nat.cast_add,←add_assoc]
    exact close_rank (iter_flat f n) ih

/-- The genuine non-isolated mstar-type omega pointer over any
flat-certified ranked host, not just base or a fixed finite family. -/
def crossingOmega (H : Pat) : Pat := close H++[nodeRow (off H) ((close H).length+1)]

theorem crossingOmega_valid {H : Pat} (h : Valid H) : Valid (crossingOmega H) := by
  apply valid_snoc (close_valid h)
  let a := off H
  let i := (close H).length+1
  have aa : 3≤a := by have:=h.base_len;unfold a off;omega
  have ii : a < i := by simp [a,i,off,close_block,block]
  change RowAt i (nodeRow a i)
  refine ⟨?_,by simp [nodeRow,show a≠0 by omega],?_,?_,by simp [nodeRow,StepAllowed,show a≠0 by omega]⟩
  · simp [nodeRow,show a≠0 by omega,Increasing,List.pairwise_cons,show 0<a by omega,show 1<a by omega,show 2<a by omega,
      show 0 < i by omega,show 1 < i by omega,show 2 < i by omega,ii,show a < i+1 by omega]
    all_goals omega
  · simp [nodeRow,show a≠0 by omega,fromEnd]
  · simp [nodeRow,show a≠0 by omega,fromEnd]

theorem crossingOmega_case {H : Pat} (h : Valid H) : Raw.case (crossingOmega H)=.limit := by
  obtain ⟨D,e⟩ := (close_valid h).starts
  unfold crossingOmega
  rw [←e,case_node,if_neg (by unfold off;omega)]

theorem crossingOmega_child {H : Pat} (h : Valid H) (n : ℕ) :
    E (crossingOmega H) (n+1)=some (iter H (2^(n+1))) := by
  have v := crossingOmega_valid h
  change Valid (close H++[nodeRow (off H) ((close H).length+1)]) at v
  have l : 3≤off H := by have :=h.base_len;unfold off;omega
  have fit : off H≤(close H).length := by simp [close_block,block,off]
  have step := node_step v l fit n
  change rawStep (crossingOmega H) n=_ at step
  rw [rawStep,crossingOmega_case h] at step
  change E (crossingOmega H) (n+1)=_ at step
  rw [step,iter_copies h,close_block]
  simp [off,List.take_left,List.drop_left]

theorem gain_unbounded (k n : ℕ) : n≤gain k (2^(n+1)) := by
  have p : n+1≤2^(n+1) := by have:=Nat.lt_two_pow_self (n:=n+1);omega
  have q := Nat.lt_two_pow_self (n:=2^(n+1))
  have l : n≤2^(2^(n+1))-1 := by omega
  have z : 0<k+3 := by omega
  exact l.trans (Nat.le_mul_of_pos_left _ z)

theorem crossingOmega_rank {H : Pat} {k : ℕ} (f : Flat H k) {x : O} (r : HasRankRaw H x) :
    HasRankRaw (crossingOmega H) (x+ω) := by
  have eq : (⨆ n:ℕ,x+(gain k (2^(n+1)):O))=x+ω := by
    rw [←Ordinal.iSup_add_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun m:ℕ=>x+(m:O)) (gain k (2^(n+1)))
    · apply Ordinal.iSup_le
      intro n
      have h := gain_unbounded k n
      have q : (n:O) ≤ (gain k (2^(n+1)):O) := by exact_mod_cast h
      exact (add_le_add_right q x).trans (Ordinal.le_iSup _ n)
  rw [←eq]
  exact .lim _ _ (crossingOmega_case f.valid) (crossingOmega_child f.valid) (fun n=>iter_rank f r _)

theorem mstar_eq : RoadCrossRoot.Calc.mstar=crossingOmega base := by decide
theorem mstar_exact : HasRankRaw RoadCrossRoot.Calc.mstar ω := by
  rw [mstar_eq,←zero_add ω]
  exact crossingOmega_rank Flat.root (.zero (by decide))
theorem mstar_child_exact (n : ℕ) :
    HasRankRaw (base++RawTransientClosure.copies 3 RoadCrossRoot.Calc.mrows n) ((3*(2^n-1):ℕ):O) := by
  have e := iter_copies (Flat.valid Flat.root) n
  change iter base n=base++RawTransientClosure.copies 3 RoadCrossRoot.Calc.mrows n at e
  rw [←e,←zero_add (((3*(2^n-1):ℕ):O))]
  exact iter_rank Flat.root (.zero (by decide)) n

#print axioms iter_rank
#print axioms crossingOmega_rank
#print axioms mstar_exact
#print axioms mstar_child_exact
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
