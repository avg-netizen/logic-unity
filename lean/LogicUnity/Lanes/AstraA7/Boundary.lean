import LogicUnity.Lanes.AstraA7.Iterate

/-! Every exit has one and the same four-row ending. The first two
positive choices copy a nonempty part of the dormant prefix. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


variable {U : Pat} {d a b p : ℕ} {w : Word}

private theorem turn_live (h : Ready U d a (w++[.ptr p]) 0) (m : ℕ) :
    turn w p m≠[] := by
  have ph : 3≤p := by
    rcases h.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with e|⟨_,u,e⟩
    · contradiction
    cases e;exact u
  have := h.low
  have := h.lt
  have le := (node_run (p:=a+1+(p-2)) (by omega) (tip_basic h).1 m).1
  have u := h.addr
  simp only [run,List.length_append,blen,List.length_singleton] at le
  intro empty
  have e := congrArg List.length empty
  rw [turn,List.length_append,RawPairWords.blocks_len,List.length_drop,List.length_nil] at e
  have pos : 0<(w.length-(p-3))*2^(m+1) := Nat.mul_pos (by omega) (by positivity)
  omega

theorem last_step (e : Seen ⟨U,a,b,[],0⟩) :
    ∃ V d, Seen ⟨V,d,a,[],1⟩ ∧ U=V++[pt d a,face d a (a+1)] ∧ b=a+2 := by
  have prev : ∃ x, Down ⟨U,a,b,[],0⟩ x ∧ Seen x := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp e with u|t
    · simp [start] at u
    exact Relation.TransGen.head'_iff.mp t
  obtain ⟨X,r,f⟩ := prev
  generalize q : State.mk U a b [] 0=Y at r
  cases r with
  | jump => simp [jumpTo] at q
  | @close V d a' k =>
    simp [closeTo] at q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := q
    exact ⟨V,d,f,by simp [past,batch,cell,rows],rfl⟩
  | pop m =>
    have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    simp at q
    omega
  | point m =>
    have ne := turn_live (Seen.ready f) m
    simp at q
    exact (ne q.2.2.2).elim

def triple (d a : ℕ) := [pt d a, face d a (a+1), pt a (a+2)]
def endFour (V : Pat) (d a : ℕ) := V++triple d a++[pt (a+2) (a+3)]

def FourTest : Prop := ∀ V d a, Seen ⟨V,d,a,[],1⟩ → Ranked (endFour V d a)

theorem four_iff : Ranked (Stages.startTape 2) ↔ FourTest := by
  rw [residual]
  constructor
  · intro s V d a e
    have z := s _ _ _ (Relation.ReflTransGen.head (.close (k:=0)) e)
    simpa [endFour,triple,boundary,closeTo,endAt,past,batch,rows,cell,List.append_assoc] using z
  · intro f U a b e
    obtain ⟨V,d,h,rfl,rfl⟩ := last_step e
    simpa [endFour,triple,boundary,List.append_assoc] using f V d a h

theorem return_copy (h : Seen ⟨U,d,a,[],1⟩) :
    let P := endFour U d a
    let Q := U++triple d a++[pt a (a+3)]
    let Y := U++triple d a++triple d (a+3)
    rawStep P 0=some Q ∧ rawStep Q 0=some Y := by
  intro P Q Y
  have r : Ready U d a [] 1 := h.ready
  have j : Ready (past U d a 1) a (endAt a 1) [] 0 := (Seen.ready (Relation.ReflTransGen.head (.close (k:=0)) h))
  have v : Valid P := by
    have t := (close j).2.1
    simpa [P,endFour,triple,past,endAt,run,batch,rows,cell,List.append_assoc] using t
  have low := r.low
  have ld := r.lt
  have addr := r.addr
  have e : rawStep P 0=some Q := by
    have s := (node_run (p:=a+2) (by omega) v 0).2
    have x : U++triple d a=U++[pt d a,face d a (a+1)]++[pt a (a+2)] := by simp [triple]
    erw [s,x,show a+2-1=(U++[pt d a,face d a (a+1)]).length by simp;omega,
      List.take_left,List.drop_left,show 2^(0+1)=1+1 from rfl,
      RawTransientClosure.copies,copies_one]
    simp [Q,triple,mapRow,pt,sh,show 0<a+2 by omega,show 1<a+2 by omega,show 2<a+2 by omega]
  refine ⟨e,?_⟩
  have z := raw_call_valid v e
  have s := (node_run (p:=a) (by omega) z 0).2
  erw [s,show a-1=U.length by omega,List.take_left,List.drop_left,show 2^(0+1)=1+1 from rfl,
    RawTransientClosure.copies,copies_one]
  simp [Y,triple,mapRow,pt,face,sh,show 0<a by omega,show 1<a by omega,
    show 2<a by omega,show 3<a by omega,ld,List.append_assoc,Nat.add_assoc]

#print axioms last_step
#print axioms four_iff
#print axioms return_copy
end LogicUnity.Lanes.AstraA7.Resumption.Frames
