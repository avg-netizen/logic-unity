import LogicUnity.CrossRepo.DotCrossRootJunkColor
import LogicUnity.CrossRepo.DotCrossRootJunkRank
import LogicUnity.CrossRepo.RawLiteralReach
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open RawNodeProjection RawCallOrder RawMacroLeaves RawTransientClosure RawLiteralReach
open scoped Ordinal

theorem colored_copies {a : ℕ} (A : 3≤a) (B : Pat)
    (H : ∀ r∈B,a≤fromEnd r.1 2) (k : ℕ) :
    colored (RawTransientClosure.copies a B k)=RawTransientClosure.copies a (colored B) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,RawTransientClosure.copies]
    rw [show colored (RawTransientClosure.copies a B k++B.map (mapRow (sh a (B.length*k))))=colored (RawTransientClosure.copies a B k)++(B.map (mapRow (sh a (B.length*k)))).map color from List.map_append ..]
    rw [ih,colored_len,List.map_map]
    congr 1
    simp only [colored,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact color_shift A r (H r hr)

theorem colored_E {P Q : Pat} {m : ℕ} (V : Valid P) (L : Raw.case P=.limit) (E : Raw.E P (m+1)=some Q) :
    Raw.case (colored P)=.limit ∧ Raw.E (colored P) (m+1)=some (colored Q) := by
  obtain ⟨Y,a,rfl,A,B⟩:=limit_node V L
  have len : 2<(Y++[nodeRow a (Y.length+1)]).length := by simp;omega
  have vY := V.dropLast len
  rw [List.dropLast_concat] at vY
  let U := Y.take (a-1)
  let D := Y.drop (a-1)
  have part : U++D=Y := List.take_append_drop ..
  have fit : U.length+1=a := by simp only [U,List.length_take,Nat.min_eq_left (by omega : a-1≤Y.length)];omega
  have own : ∀ r∈D,a≤fromEnd r.1 2 := by
    intro r hr
    obtain ⟨j,jb,row⟩ := List.getElem_of_mem hr
    have jp : U.length+j<(U++D).length := by simp;omega
    have eq : (U++D)[U.length+j]=r := by simp only [List.getElem_append_right (by omega : U.length≤U.length+j),Nat.add_sub_cancel_left,row]
    have old : Valid (U++D) := part ▸ vY
    have n := (old.rows (U.length+j) jp).own
    rw [eq] at n
    omega
  have step := node_step V A B m
  rw [rawStep,L,E] at step
  have eQ := Option.some.inj step
  change Q=U++RawTransientClosure.copies a D (2^(m+1)) at eQ
  have form : colored (Y++[nodeRow a (Y.length+1)])=colored Y++[nodeRow a ((colored Y).length+1)] := by
    rw [colored_snoc,color_limit A (by omega),colored_len]
  have C : Raw.case (colored (Y++[nodeRow a (Y.length+1)]))=.limit := by
    rw [form]
    obtain ⟨Z,e⟩:=(colored_valid vY).starts
    rw [←e,case_node,if_neg (by omega)]
  have run := node_step (Y:=colored Y) (a:=a) (form ▸ colored_valid V) A (by rwa [colored_len]) m
  rw [←form,rawStep,C] at run
  change Raw.E (colored (Y++[nodeRow a (Y.length+1)])) (m+1)=some ((colored Y).take (a-1)++RawTransientClosure.copies a ((colored Y).drop (a-1)) (2^(m+1))) at run
  refine ⟨C,?_⟩
  rw [run,eQ]
  have T : (colored Y).take (a-1)=colored U := by simp [colored,U,List.map_take]
  have d : (colored Y).drop (a-1)=colored D := by simp [colored,D,List.map_drop]
  rw [T,d,←colored_copies A D own]
  exact congrArg some (List.map_append ..).symm

theorem succ_form {P : Pat} (V : Valid P) (S : Raw.case P=.successor) :
    P=P.dropLast++[nodeRow 0 P.length] := by
  have L : 2<P.length := by
    have B := V.base_len
    by_contra! Q
    have E : P.length=2 := by omega
    simp [Raw.case,E] at S
  have fit : P.length-1<P.length := by omega
  let r := P[P.length-1]
  have last : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem fit]
  have R : RowAt P.length r := by convert V.rows (P.length-1) fit using 1;omega
  have shape : r.1.take 3=[0,1,2] ∧ r.1.length=5 := by
    unfold Raw.case at S
    rw [if_neg (by omega)] at S
    split at S
    · contradiction
    unfold Raw.kind at S
    rw [if_neg (by omega),last] at S
    change (if r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 then Case.limit else if r.1.take 3=[0,1,2] ∧ r.1.length=5 then Case.successor else Case.M)=Case.successor at S
    split at S
    · contradiction
    split at S
    · assumption
    · contradiction
  have whole : P=P.dropLast++[r] := (List.dropLast_append_getLast? r (by rw [last];simp)).symm
  obtain ⟨s,l⟩ := r
  change s.take 3=[0,1,2] ∧ s.length=5 at shape
  obtain ⟨T,N⟩ := shape
  have Step := R.step
  change StepAllowed s.length l at Step
  have l2 : l=2 := by rw [N] at Step;unfold StepAllowed at Step;omega
  rcases s with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨x5,s⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at N <;> try omega
  simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at T
  obtain ⟨rfl,rfl,rfl⟩:=T
  have X : x3=P.length := R.own
  have Y : x4=P.length+1 := R.next
  subst x3;subst x4;subst l
  exact whole

theorem colored_succ {P : Pat} (V : Valid P) (S : Raw.case P=.successor) : Raw.case (colored P)=.successor := by
  have F:=succ_form V S
  have L : 2<P.length := by
    have B := V.base_len
    by_contra! Q
    have E : P.length=2 := by omega
    simp [Raw.case,E] at S
  have C : colored P=colored P.dropLast++[nodeRow 0 P.length] :=
    (congrArg colored F).trans ((colored_snoc ..).trans (by rw [color_root (by omega)]))
  rw [C]
  obtain ⟨D,E⟩ := (colored_valid (V.dropLast L)).starts
  rw [←E,case_node,if_pos rfl]

theorem colored_del {P : Pat} (V : Valid P) (S : Raw.case P=.del) : Raw.case (colored P)=.del := by
  have L : 2<P.length := by
    have B := V.base_len
    by_contra! Q
    have E : P.length=2 := by omega
    simp [Raw.case,E] at S
  have fit : P.length-1<P.length := by omega
  let r := P[P.length-1]
  have R : RowAt P.length r := by convert V.rows (P.length-1) fit using 1;omega
  have last : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem fit]
  have whole : P=P.dropLast++[r] := (List.dropLast_append_getLast? r (by rw [last];simp)).symm
  have lab : label r=1 := by
    unfold label
    dsimp only
    rw [R.own]
    split
    · rename_i E
      have eq : P=P.dropLast++[nodeRow 0 P.length] := by rw [←E];exact whole
      have F:=V.dropLast L
      obtain ⟨D,Df⟩:=F.starts
      have C : Raw.case P=.successor := by rw [eq,←Df,case_node,if_pos rfl]
      rw [C] at S;contradiction
    split
    · rename_i E
      have eq : P=P.dropLast++[nodeRow (fromEnd r.1 3) P.length] := by rw [←E.2];exact whole
      have F:=V.dropLast L
      obtain ⟨D,Df⟩:=F.starts
      have C : Raw.case P=.limit := by rw [eq,←Df,case_node,if_neg (by omega : fromEnd r.1 3≠0)]
      rw [C] at S;contradiction
    · rfl
  have H : colored P=colored P.dropLast++[junkRow P.length] := by
    calc
      _ = colored P.dropLast++[color r] := (congrArg colored whole).trans (colored_snoc ..)
      _ = _ := by rw [color,R.own,if_neg (by omega),lab,tag,if_pos rfl]
  rw [H]
  exact _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_case _ _ (by rw [colored_len,List.length_dropLast];omega)

theorem colored_zero {P : Pat} (V : Valid P) (Z : Raw.case P=.zero) : Raw.case (colored P)=.zero := by
  have L := LogicUnity.CrossRepo.NormalizedCoverings.case_zero_length Z
  have E : P=base := (V.starts.eq_of_length (by simpa [base] using L.symm)).symm
  rw [E,color_base];rfl

/-- A fully exact projection of each non-transient raw step. In particular
actual deletions remain deletions, not successors. -/
theorem colored_step {P Q : Pat} {m : ℕ} (V : Valid P) (N : Raw.case P≠.M)
    (E : rawStep P m=some Q) : rawStep (colored P) m=some (colored Q) := by
  cases C : Raw.case P with
  | zero => simp [rawStep,C] at E
  | M => exact (N C).elim
  | successor =>
    have D:=colored_succ V C
    have h : m=0 ∧ P.dropLast=Q := by simpa [rawStep,C] using E
    simp [rawStep,D,h.1,←h.2,colored_dropLast]
  | del =>
    have D:=colored_del V C
    have h : m=0 ∧ P.dropLast=Q := by simpa [rawStep,C] using E
    simp [rawStep,D,h.1,←h.2,colored_dropLast]
  | limit =>
    have h : Raw.E P (m+1)=some Q := by simpa [rawStep,C] using E
    obtain ⟨D,F⟩:=colored_E V C h
    simp [rawStep,D,F]

#print axioms colored_E
#print axioms colored_succ
#print axioms colored_del
#print axioms colored_step
end LogicUnity.CrossRepo.DotCrossRootJunkWord
