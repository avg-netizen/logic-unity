import LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds
import LogicUnity.CrossRepo.PointerCoverEvaluate

namespace LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawPointerWords
open PointerCover.Stack Script DotRankWidthUpperScriptBounds
noncomputable section

def pushLetters (s : Script) (w : Word) : Script := w.foldl (fun t j=>.seq t (.say j)) s

theorem pushLetters_cons (s : Script) (p : ℕ) (w : Word) :
    pushLetters s (p::w)=pushLetters (.seq s (.say p)) w := rfl

theorem pushLetters_append (s : Script) (w t : Word) :
    pushLetters s (w++t)=pushLetters (pushLetters s w) t := List.foldl_append ..

theorem process_pushLetters_away {i : ℕ} {w : Word} (H : i∉w) (x s : Script) :
    process i x (pushLetters s w)=pushLetters (process i x s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons p w IH =>
    have N : p≠i := by intro E;exact H (by simp [E])
    rw [pushLetters_cons,pushLetters_cons,IH (fun E=>H (List.mem_cons_of_mem _ E))]
    simp [process,N]

theorem read_external (i p : ℕ) (w : Word) (H : ∀ t∈w,t < i) :
    read i (p::w)=pushLetters (.say p) w := by
  induction w generalizing i p with
  | nil => rfl
  | cons q w IH =>
    have A : q < i := H q (by simp)
    change process i (.say p) (read (i+1) (q::w))=_
    rw [IH (i+1) q (fun x M=>(H x (List.mem_cons_of_mem _ M)).trans (Nat.lt_succ_self i)),
      process_pushLetters_away (w:=w) (fun M=>Nat.lt_irrefl _ (H _ (List.mem_cons_of_mem _ M))),
      pushLetters_cons]
    simp [process,show q≠i by omega]

theorem pushLetters_size (s : Script) (w : Word) : (pushLetters s w).size=s.size+(w.length:K) := by
  induction w generalizing s with
  | nil => simp [pushLetters,Script.size]
  | cons p w IH =>
    rw [pushLetters_cons,IH]
    simp only [Script.size,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_assoc,show (1:K)+(w.length:K)=(w.length:K)+1 by exact_mod_cast (Nat.add_comm 1 w.length)]

theorem pushLetters_has (i : ℕ) (s : Script) (w : Word) :
    has i (pushLetters s w) ↔ has i s ∨ i∈w := by
  induction w generalizing s with
  | nil => simp [pushLetters]
  | cons p w IH =>
    rw [pushLetters_cons,IH]
    simp only [has,List.mem_cons]
    tauto

def oldTail (n : ℕ) : Word := [0,4+n,5+n]
def newTail (n : ℕ) : Word := [0,4+n,0]++List.range' 4 (n+1)

def oldTop (n : ℕ) := process (4+n) (.say (3+n)) (read (5+n) (oldTail n))
def newTop (n : ℕ) := process (4+n) (.say (3+n)) (read (5+n) (newTail n))

theorem oldTop_eq (n : ℕ) :
    oldTop n=.loop (.seq (.say (3+n)) (.seq (.say 0) .nil)) (.loop (.seq .nil (.say (4+n))) (.say 0)) := by
  simp [oldTop,oldTail,Script.read,process,select,live,show 4+n≠5+n by omega,
    show 5+n≠6+n by omega,show 4+n≠0 by omega,show 0≠4+n by omega,
    show 5+n+1≠5+n by omega,show 4+n≠5+n+1 by omega,
    show 1+(4+n)≠4+n by omega,show 5+n≠4+n by omega]
  <;> rfl

def newBody (n : ℕ) : Script :=
    pushLetters (.loop (.seq (.say (3+n)) (.say 0)) (.say 0)) (0::List.range' 4 n)

theorem newTop_eq (n : ℕ) : newTop n=.loop (newBody n) (.say 0) := by
  have E : ∀ t∈([4+n,0]++List.range' 4 (n+1) : Word),t<5+n := by
    intro t T
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with (rfl|rfl)|T
    · omega
    · omega
    · obtain ⟨j,J,rfl⟩ := List.mem_range'.mp T
      simp;omega
  have Away : 4+n∉(0::List.range' 4 n : Word) := by
    intro M
    rcases List.mem_cons.mp M with M|M
    · omega
    · obtain ⟨j,J,E⟩ := List.mem_range'.mp M
      simp at E
      omega
  unfold newTop newTail
  change process (4+n) (.say (3+n)) (read (5+n) (0::([4+n,0]++List.range' 4 (n+1))))=_
  rw [read_external _ _ _ E,List.range'_concat,←List.append_assoc,pushLetters_append]
  simp only [one_mul]
  change process (4+n) (.say (3+n)) (.seq (pushLetters (.say 0) ([4+n,0]++List.range' 4 n))
    (.say (4+n)))=_
  simp only [process,if_pos rfl]
  rw [show ([4+n,0]++List.range' 4 n : Word)=(4+n)::(0::List.range' 4 n) by rfl,
    pushLetters_cons,process_pushLetters_away Away]
  simp [newBody,process,show 0≠4+n by omega]

private theorem newBody_small (n : ℕ) : (newBody n).size<ω^(2:K) := by
  unfold newBody
  rw [pushLetters_size]
  simp only [Script.size,opow_one,List.length_cons,List.length_range',Nat.cast_add,Nat.cast_one]
  have A : ((1:K)+1)*ω<ω^(2:K) := by
    -- 2*omega = omega; use finite multiplication absorption.
    have G : ((1:K)+1)<ω := by rw [one_add_one_eq_two];simpa using natCast_lt_omega0 2
    have F : ((1:K)+1)*ω=ω := mul_omega0 (by simp) G
    rw [F]
    simpa using (isNormal_opow one_lt_omega0).strictMono (show (1:K)<2 by simp)
  have B : (n:K)+1<ω^(2:K) := by
    have G : (n:K)+1<ω := by simpa only [Nat.cast_succ] using natCast_lt_omega0 (n+1)
    exact G.trans_le (by simpa using opow_le_opow_right omega0_pos (show (1:K)≤2 by simp))
  exact isPrincipal_add_omega0_opow _ A B

theorem initial_state {n : ℕ} (N : 0<n) :
    PairState ω (3+n) (oldTop n) (newTop n) := by
  rw [oldTop_eq,newTop_eq]
  refine ⟨le_rfl,isPrincipal_add_omega0,?_⟩
  refine ⟨_,_,_,_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,newBody_small n⟩
  · simp [has]
  · rw [newBody,pushLetters_has]
    exact .inl (.inl rfl)
  · simp [has];omega
  · rw [newBody,pushLetters_has]
    simp only [has,not_or,List.mem_cons]
    refine ⟨⟨by omega,by decide⟩,by decide,?_⟩
    intro M
    obtain ⟨j,J,E⟩ := List.mem_range'.mp M
    simp at E
    omega
  · simp [Script.size]
  · simp [Script.size]
  · simp [Script.size,one_lt_omega0]

def railProc (d : ℕ) : ℕ→Script→Script
  | 0,s => s
  | n+1,s => process (d+1) (.say d) (railProc (d+1) n s)

theorem read_rail (d n : ℕ) (w : Word) :
    read (d+1) (List.range' d n++w)=railProc d n (read (d+n+1) w) := by
  induction n generalizing d with
  | zero => rfl
  | succ n IH =>
    rw [List.range'_succ]
    change process (d+1) (.say d) (read (d+1+1) (List.range' (d+1) n++w))=_
    rw [IH]
    simp [railProc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rail_compare {d n : ℕ} (G : 4≤d) {θ : K} {old new : Script}
    (H : PairState θ (d+n) old new) :
    ∃ η, PairState η d (railProc d n old) (railProc d n new) := by
  induction n generalizing d θ old new with
  | zero => exact ⟨θ,H⟩
  | succ n IH =>
    have J : PairState θ (d+1+n) old new := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H
    obtain ⟨η,E⟩ := IH (d:=d+1) (by omega) J
    exact ⟨ω^η,E.step (by omega : d≠3)⟩

def oldWord (n : ℕ) := [0,0]++List.range' 4 n++oldTail n
def newWord (n : ℕ) := [0,0]++List.range' 4 n++newTail n

theorem rank_script_drop {n : ℕ} (N : 0<n) :
    (code (newWord n)).size < (code (oldWord n)).size := by
  have A := initial_state N
  have E : List.range' 4 n=List.range' 4 (n-1)++[3+n] := by
    rw [show n=(n-1)+1 by omega,List.range'_concat]
    simp;omega
  have J : 3+n=4+(n-1) := by omega
  have R : ∃ η, PairState η 4 (railProc 4 (n-1) (oldTop n)) (railProc 4 (n-1) (newTop n)) :=
    rail_compare (by decide) (J ▸ A)
  obtain ⟨η,S⟩ := R
  have T := (S.step (p:=0) (by decide)).finish
  unfold code oldWord newWord
  rw [E]
  simp only [List.append_assoc]
  change (process 3 (.say 0) (process 4 (.say 0) (read 5 (List.range' 4 (n-1)++([3+n]++newTail n))))).size <
    (process 3 (.say 0) (process 4 (.say 0) (read 5 (List.range' 4 (n-1)++([3+n]++oldTail n))))).size
  rw [read_rail,read_rail,show 4+(n-1)+1=4+n by omega]
  simpa only [oldTop,newTop,List.singleton_append,Script.read,show 4+n+1=5+n by omega] using T

#print axioms rank_script_drop
end
end LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare
