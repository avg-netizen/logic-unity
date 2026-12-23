import LogicUnity.CrossRepo.DotCrossRootJunkCertified
import LogicUnity.CrossRepo.DotCrossRootJunkStateActual
import LogicUnity.CrossRepo.RawPersistentPrefix
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawLiteralReach RawTransientClosure
open scoped Ordinal

theorem certified_copies {H B : Pat} (A : 2≤H.length) (V : Valid (H++B)) (C : Certified (H++B))
    (k : ℕ) : Certified (H++RawTransientClosure.copies (H.length+1) B k) := by
  induction k with
  | zero=>
    have Vh : Valid H := V.prefix (List.prefix_of_prefix_length_le V.starts (List.prefix_append _ _) (by change 2≤H.length;exact A)) (List.prefix_append _ _)
    simpa [RawTransientClosure.copies] using certified_prefix Vh (List.prefix_append ..) C
  | succ k IH =>
    have F:=certified_insert A V C IH
    rw [copies_len] at F
    simpa only [RawTransientClosure.copies,List.append_assoc] using F

theorem certified_step {P Q : Pat} {m : ℕ} (V : Valid P) (C : Certified P) (E : rawStep P m=some Q) : Certified Q := by
  cases K : Raw.case P with
  | zero => simp [rawStep,K] at E
  | M => exact (certified_noM V C K).elim
  | successor =>
    have H : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q from by simpa [rawStep,K] using E).2
    exact H ▸ certified_prefix (raw_call_valid V (by simp [rawStep,K] : rawStep P 0=some P.dropLast)) (List.dropLast_prefix _) C
  | del =>
    have H : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q from by simpa [rawStep,K] using E).2
    exact H ▸ certified_prefix (raw_call_valid V (by simp [rawStep,K] : rawStep P 0=some P.dropLast)) (List.dropLast_prefix _) C
  | limit =>
    obtain ⟨Y,a,rfl,A,B⟩:=limit_node V K
    let H:=Y.take (a-1)
    let D:=Y.drop (a-1)
    have F : H++D=Y := List.take_append_drop ..
    have L : H.length+1=a := by simp [H,List.length_take,Nat.min_eq_left (by omega : a-1≤Y.length)];omega
    have VY : Valid Y := by have R:=V.dropLast (by simp;omega);rwa [List.dropLast_concat] at R
    have CY := certified_prefix VY (List.prefix_append ..) C
    have Hq := node_step V A B m
    rw [E] at Hq
    obtain rfl:=Option.some.inj Hq
    have T := certified_copies (by omega : 2≤H.length) (F.symm ▸ VY) (F.symm ▸ CY) (2^(m+1))
    rw [L] at T
    exact T

theorem certified_reaches {P Q : Pat} (R : Reaches P Q) : Valid P→Certified P→Valid Q∧Certified Q := by
  induction R with
  | refl => exact fun V C=>⟨V,C⟩
  | tail _ E IH =>
    intro V C
    exact IH (raw_call_valid V E.choose_spec) (certified_step V C E.choose_spec)

theorem certified_clear {P : Pat} (V : Valid P) (C : Certified P) : Clear P := by
  intro Q R
  obtain ⟨VQ,CQ⟩:=certified_reaches R V C
  exact certified_noM VQ CQ

/-- In an M-free cone every earlier valid prefix is genuinely reached
by literal calls. Accessibility, not a bounded search, guarantees it. -/
theorem clear_prefix_reaches {P U : Pat} (V : Valid P) (C : Clear P) (H : U<+:P) (A : 2≤U.length) : Reaches P U := by
  have W := (ranked_iff_acc V).mp (clear_ranked V C)
  induction W generalizing U with
  | intro P _ IH =>
    by_cases E : U=P
    · subst U;exact .refl _
    have L : U.length<P.length := lt_of_le_of_ne H.length_le (fun k=>E (H.eq_of_length k))
    have B : U<+:P.dropLast := List.prefix_of_prefix_length_le H (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)
    have ex : ∃ Q,rawStep P 0=some Q ∧ P.dropLast<+:Q := by
      cases K : Raw.case P with
      | zero =>
        have n := LogicUnity.CrossRepo.NormalizedCoverings.case_zero_length K
        omega
      | M => exact (C P (.refl _) K).elim
      | successor => exact ⟨_,by simp [rawStep,K],List.prefix_rfl⟩
      | del => exact ⟨_,by simp [rawStep,K],List.prefix_rfl⟩
      | limit =>
        obtain ⟨Y,a,rfl,A0,B0⟩:=limit_node V K
        have r := node_step V A0 B0 0
        have e : Raw.E (Y++[nodeRow a (Y.length+1)]) 1=some (Y.take (a-1)++RawTransientClosure.copies a (Y.drop (a-1)) (2^(0+1))) := by simpa [rawStep,K] using r
        exact ⟨_,r,RawPersistentPrefix.expansion_preserves e⟩
    obtain ⟨Q,E,F⟩:=ex
    have run : StepR rawStep Q P := ⟨0,E⟩
    exact (Reaches.call run).trans (IH Q run (raw_call_valid V E) (C.call run) (B.trans F) A)

/-- A non-base row whose prefix is not M is either a genuine node
or has the static failed-copy certificate. -/
theorem nonM_row {Z : Pat} {r : Row×ℕ} (V : Valid (Z++[r])) (L : 2<(Z++[r]).length)
    (N : Raw.case (Z++[r])≠.M) : label r≠1 ∨ Blocked (Z++[r]) r := by
  cases K : Raw.case (Z++[r]) with
  | M => exact (N K).elim
  | zero => have :=LogicUnity.CrossRepo.NormalizedCoverings.case_zero_length K;omega
  | del =>
    right
    apply (blocked_iff V L).mp
    unfold Raw.case at K
    rw [if_neg (by omega)] at K
    by_contra! E
    rw [if_neg E] at K
    unfold Raw.kind at K
    rw [if_neg (by omega),List.getLast?_concat] at K
    change (if r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 then Case.limit else if r.1.take 3=[0,1,2] ∧ r.1.length=5 then Case.successor else Case.M)=Case.del at K
    split at K <;> try contradiction
    split at K <;> contradiction
  | successor =>
    left
    have W:=succ_form V K
    rw [List.dropLast_concat] at W
    have E := congrArg List.getLast? W
    rw [List.getLast?_concat,List.getLast?_concat] at E
    rw [Option.some.inj E,label_root]
    decide
  | limit =>
    left
    obtain ⟨Y,a,W,A,B⟩:=limit_node V K
    have E:=congrArg List.getLast? W
    rw [List.getLast?_concat,List.getLast?_concat] at E
    rw [Option.some.inj E,label_limit A]
    omega

def PrefixNonM (P : Pat) : Prop := ∀ n,2<n→n≤P.length→Raw.case (P.take n)≠.M

theorem certified_of_prefixNonM {P : Pat} (V : Valid P) (C : PrefixNonM P) : Certified P := by
  intro r M
  obtain ⟨i,I,E⟩:=List.getElem_of_mem M
  let j:=i+2
  have J : j<P.length := by simp at I;dsimp [j];omega
  have R : P[j]=r := by
    have Eq : (P.drop 2)[i]=P[j] := by simp [j,List.getElem_drop,Nat.add_comm]
    exact Eq.symm.trans E
  let Z := P.take j
  have T : P.take (j+1)=Z++[r] := by rw [List.take_succ_eq_append_getElem J,R]
  have len : (Z++[r]).length=j+1 := by simp [Z,List.length_take,Nat.min_eq_left J.le]
  have pre : Z++[r]<+:P := T ▸ List.take_prefix (j+1) P
  have basePre : base<+:Z++[r] := List.prefix_of_prefix_length_le V.starts pre (by rw [len];simp [base];dsimp [j];omega)
  have Vt := V.prefix basePre pre
  have notM := C (j+1) (by dsimp [j];omega) (by omega)
  rw [T] at notM
  rcases nonM_row Vt (by rw [len];dsimp [j];omega) notM with H|H
  · exact .inl H
  · obtain ⟨B,Bt⟩:=pre
    exact .inr (Bt ▸ blocked_append H B)

/-- The semantic M-free cone is decidable on valid raw tapes:
checking the finitely many literal prefixes is both necessary and sufficient. -/
theorem clear_iff_prefixNonM {P : Pat} (V : Valid P) : Clear P↔PrefixNonM P := by
  constructor
  · intro C n L H
    have pre := List.take_prefix n P
    have A : 2≤(P.take n).length := by simp [List.length_take,Nat.min_eq_left H];omega
    exact C _ (clear_prefix_reaches V C pre A)
  · exact fun C=>certified_clear V (certified_of_prefixNonM V C)

def noMOK (P : Pat) : Bool := (List.range P.length).all fun i => if 2 ≤ i then decide (Raw.case (P.take (i+1))≠.M) else true

theorem noMOK_iff_prefix (P : Pat) : noMOK P=true↔PrefixNonM P := by
  rw [noMOK,List.all_eq_true]
  constructor
  · intro H n L F
    have Q:=H (n-1) (List.mem_range.mpr (by omega))
    rw [if_pos (by omega),show n-1+1=n by omega] at Q
    exact of_decide_eq_true Q
  · intro H i M
    have L:=List.mem_range.mp M
    split
    · exact decide_eq_true (H (i+1) (by omega) (by omega))
    · rfl

theorem noMOK_iff (P : Pat) (V : Valid P) : noMOK P=true↔Clear P := (noMOK_iff_prefix P).trans (clear_iff_prefixNonM V).symm

/-- A genuine finite recognition and compilation program. The output word
is interpreted by the checked higher-order state evaluator, not by raw recursion. -/
def compileState (P : Pat) : Option Word := if OmegaLinedSeeds.patternSyntax P && noMOK P then some (colorWord P) else none

theorem compileState_sound {P : Pat} {w : Word} (E : compileState P=some w) :
    Valid P ∧ Clear P ∧ Allowed w ∧ HasRankRaw P (LogicUnity.CrossRepo.DotCrossRootJunkState.value 0 w 0) := by
  unfold compileState at E
  split at E
  · rename_i H
    obtain ⟨V,C⟩:=(Bool.and_eq_true _ _).mp H
    have VP:=valid_iff_syntax.mpr V
    have CP:=(noMOK_iff P VP).mp C
    obtain rfl:=Option.some.inj E
    exact ⟨VP,CP,colorWord_allowed VP,LogicUnity.CrossRepo.DotCrossRootJunkState.raw_exact VP CP⟩
  · contradiction

theorem compileState_complete {P : Pat} (V : Valid P) (C : Clear P) : compileState P=some (colorWord P) := by
  simp [compileState,valid_iff_syntax.mp V,(noMOK_iff P V).mpr C]

#print axioms certified_step
#print axioms clear_prefix_reaches
#print axioms clear_iff_prefixNonM
#print axioms compileState_sound
#print axioms compileState_complete
end LogicUnity.CrossRepo.DotCrossRootJunkWord
