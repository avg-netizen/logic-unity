import LogicUnity.Lanes.AstraA9.TapeRules
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawCallOrder (StepR rawStep)
open RawRelativeClosure RawUnderExact LogicUnity.Lanes.AstraA7
variable {P Q H : Pat} {r : R}

def G₂ (P : Pat) : Prop := Valid P ∧ Stable P ∧ Tape.Grammar P

namespace Tape

theorem strict (b : Book P) (p : H <+: P++[r]) (lo : base <+: H)
    (ne : H≠P++[r]) : Book H := by
  have le := p.length_le
  have lt := lt_of_le_of_ne le (fun e=>ne (p.eq_of_length e))
  rw [List.length_append,List.length_singleton] at lt
  exact b.pre (List.prefix_of_prefix_length_le p (List.prefix_append ..)
    (Nat.le_of_lt_succ lt)) lo.length_le

theorem Grammar.pre (g : Grammar Q) (p : P <+: Q) (b : base <+: P) : Grammar P := by
  by_cases e : P=Q
  · exact e.symm ▸ g
  apply Grammar.book
  cases g with
  | book q => exact q.pre p b.length_le
  | first => exact strict (r:=w4 2 3 5) four_book p b e
  | next => exact strict (r:=w4 3 5 7) six_book.1 p b e
  | last => exact strict (r:=nine) eight_book.1 p b e

theorem Grammar.step (g : Grammar P) (v : Valid P) (s : Stable P)
    (call : StepR rawStep Q P) : Grammar Q := by
  obtain ⟨_,c,_,u,d,_,_,t,e,_,w⟩ := opening
  cases g with
  | book q => exact .book (q.step v s call)
  | first => rw [RawAffineTransient.step_M c u call.choose_spec]; exact .next
  | next => rw [RawAffineTransient.step_M d t call.choose_spec]; exact .last
  | last => rw [RawAffineTransient.step_M e w call.choose_spec]; exact .book post_book

theorem closed : CallClosed G₂ := by
  constructor
  · rintro P Q ⟨v,s,g⟩ p b
    exact ⟨v.prefix b p,stable_prefix v s p,g.pre p b⟩
  · rintro P Q ⟨v,s,g⟩ c
    exact ⟨raw_call_valid v c.choose_spec,raw_stable v s c,g.step v s c⟩

theorem start : G₂ (Stages.startTape 2) :=
  ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),.first⟩

theorem at_post : Under (Stages.startTape 2) post :=
  .step (.step (.step .self opening_steps.1) opening_steps.2.1) opening_steps.2.2

theorem Book.width (b : Book P) (m : r∈P) : r.1.length≤8 ∧ r.2≤4 := by
  induction b with
  | base =>
    simp [Raw.base] at m
    rcases m with rfl|rfl <;> decide
  | snoc _ l ih =>
    rcases List.mem_append.mp m with m|m
    · exact ih m
    obtain rfl := List.mem_singleton.mp m
    cases l <;> simp [w4,w5,w6,seven,face]

theorem Grammar.width (g : Grammar P) (m : r∈P) :
    (r.1.length≤8 ∧ r.2≤4) ∨ (P=third ∧ r=nine) := by
  cases g with
  | book b => exact .inl (b.width m)
  | first =>
    rw [opening.1] at m
    rcases List.mem_append.mp m with m|m
    · exact .inl (four_book.width m)
    obtain rfl := List.mem_singleton.mp m
    exact .inl (by decide)
  | next =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (six_book.1.width m)
    obtain rfl := List.mem_singleton.mp m
    exact .inl (by decide)
  | last =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (eight_book.1.width m)
    exact .inr ⟨rfl,List.mem_singleton.mp m⟩

end Tape

theorem under_two : ∀ X, Under (Stages.startTape 2) X → G₂ X :=
  under_inv Tape.start (fun _ g p b => Tape.closed.pre g p b)
    (fun _ g s => Tape.closed.step g s)

theorem width_two (u : Under (Stages.startTape 2) P) (m : r∈P) :
    r.1.length≤9 ∧ r.2≤4 := by
  rcases (under_two _ u).2.2.width m with ⟨a,b⟩|⟨_,rfl⟩
  · exact ⟨by omega,b⟩
  decide

namespace Tape

theorem post_under : ∀ X, Under post X → Book X := by
  apply under_inv post_book
  · exact fun _ b p h => b.pre p h.length_le
  intro Y Z u b c
  obtain ⟨v,s,_⟩ := under_two _ (under_trans at_post u)
  exact b.step v s c

theorem completion_bound (u : Under (Stages.startTape 2) P) (m : Raw.case P=.M) :
    ∃ C Q, copied P=some C ∧ M P=some Q ∧
      (Q=C ∨ Q.length=C.length+1) := by
  obtain ⟨v,s,g⟩ := under_two _ u
  obtain ⟨_,_,a,b,_,c,_,d,_,e,f⟩ := opening
  cases g with
  | first => exact ⟨_,_,a,b,.inr rfl⟩
  | next => exact ⟨_,_,c,d,.inr rfl⟩
  | last => exact ⟨_,_,e,f,.inl rfl⟩
  | book p =>
    obtain ⟨k,U,r,W,rfl,t⟩ := p.rule m
    obtain ⟨ma,_,eq|⟨_,C,cp,len⟩⟩ := t.call v s m
    · exact ⟨_,_,eq,ma,.inl rfl⟩
    exact ⟨_,_,cp,ma,.inr len⟩

end Tape
#print axioms under_two
#print axioms width_two
#print axioms Tape.completion_bound
end LogicUnity.Lanes.AstraA9
