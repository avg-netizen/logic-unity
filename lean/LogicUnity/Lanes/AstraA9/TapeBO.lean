import LogicUnity.Lanes.AstraA9.TapeReduce
import LogicUnity.Lanes.AstraA8.OverFrame

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawRelativeClosure RawUnderExact RawMacroLeaves LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption (rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA8 (hd)
variable {P Q H X : Pat} {r : R} {c : Clause} {x y z i j k : ℕ}

/-- Old proofs usable with the given ranked prefix P. The bare case
permits an arbitrary strong parent and mobile receiver in a new history. -/
inductive Covered (P : Pat) : Pat → Prop
  | bo {X : Pat} : Under AstraA.Named.bo X → Covered P X
  | floor {X : Pat} : Under Floor.F X → Covered P X
  | copies {H U : Pat} {h : ℕ} (k : ℕ) : 3<h → Under Floor.F (block H h) →
      Under H (U++[rt (U.length+1)]) → Covered P (many H h U k)
  | bare {U S D : Pat} {h b k : ℕ} (n : ℕ) : U <+: P → 3<h → U.length+1=h →
      Strong h S → h+S.length=b → Good h b D → b+D.length=k →
      Covered P (Two.image (U++S++D) (rename h b k) (Floor.bare n))

theorem Covered.rank (a : Covered P X) (v : Valid P) (s : Stable P)
    (p : Ranked P) (w : Valid X) (t : Stable X) : Ranked X := by
  cases a with
  | bo u => exact AstraA8.Transform.under_bo_ranked u
  | floor u => exact ranked_under floor_ranked u
  | copies k hh u a => exact all_copies hh u a k
  | @bare U S D h b k n pre hh ad parent sz good eq =>
    have r := (under_ranked v s p U (.pre .self pre
      (List.prefix_of_prefix_length_le v.starts pre (by change 2≤_;omega)))).2.2
    exact Two.acting_rank (Two.Param.bare_all n) hh ad parent sz good eq w t r

theorem Rule.covered (l : Rule c P r Q) (u : Under post (P++[r]))
    (m : Raw.case (P++[r])=.M) (a : Ranked P)
    (old : Covered P (P++[r]) ∨ Covered P Q) : Ranked Q := by
  have y := under_trans at_post u
  obtain ⟨v,s,_⟩ := under_two _ y
  have vv : Valid P := by
    have sz := v.base_len
    have big : 2<(P++[r]).length := by
      by_contra! bad
      simp [Raw.case,le_antisymm bad sz] at m
    simpa using v.dropLast big
  have st := stable_prefix v s (List.prefix_append P [r])
  rcases old with old|old
  · exact (l.rank y m).mp (old.rank vv st a v s)
  have ma := (l.call v s m).1
  exact old.rank vv st a (M_valid v ma)
    (raw_stable v s ⟨0,by erw [RawCallOrder.rawStep,m];exact ma⟩)

theorem Live.base_or_high (p : Book P) (l : Live P (.level x y z)) :
    (x=0 ∧ y=1 ∧ z=2) ∨ 3≤x := by
  rcases l.levelInfo p with t|⟨U,_,_,_,_,_,q,v,_⟩
  · exact .inl t
  exact .inr (v.edgeOrd q).1

theorem Rule.high (l : Rule c P r Q) (np : c≠.pair)
    (m : Raw.case (P++[r])=.M) (ne : hd r≠0 ∨ cutLo r≠2) : 3≤hd r := by
  cases l with
  | entry p _ t => exact (t.edgeOrd p).1
  | pair => contradiction
  | root p _ t =>
    rcases t.base_or_high p with ⟨rfl,rfl,rfl⟩|h
    · obtain ⟨D,rfl⟩ := p.starts
      rw [show ∀ i,w5 0 1 2 i=nodeRow 0 i from fun _=>rfl,case_node] at m
      contradiction
    exact h
  | @node P x y z j k p _ t lt _ =>
    rcases t.base_or_high p with ⟨rfl,rfl,rfl⟩|h
    · obtain ⟨D,rfl⟩ := p.starts
      rw [show w6 0 1 2 j k=nodeRow j k by simp [w6,nodeRow,show j≠0 by omega],
        case_node,if_neg (show j≠0 by omega)] at m
      contradiction
    exact h
  | cap p _ t _ _ | faceRow p _ t _ _ _ _ =>
    rcases t.base_or_high p with ⟨rfl,rfl,rfl⟩|h
    · exact (ne.elim (· rfl) (· rfl)).elim
    exact h

def Outstanding (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → 3≤hd r →
    Raw.case (P++[r])=.M → Ranked P →
    ¬ Covered P (P++[r]) → ¬ Covered P Q → Ranked Q

theorem outstanding_iff : Ranked (Stages.startTape 2) ↔ ∀ c, c≠.pair → Outstanding c := by
  rw [reduced]
  constructor
  · intro t c np P r Q l u h m a _ _
    exact t _ np _ _ _ l u (.inl (by change hd r≠0;omega)) m a
  intro t c np P r Q l u ne m a
  by_cases old : Covered P (P++[r]) ∨ Covered P Q
  · exact l.covered u m a old
  exact t _ np _ _ _ l u (l.high np m ne) m a (fun h=>old (.inl h)) (fun h=>old (.inr h))

theorem frontier : Ranked (Stages.startTape 2) ↔ Outstanding .entry ∧
    Outstanding .root ∧ Outstanding .node ∧ Outstanding .cap ∧ Outstanding .face := by
  rw [outstanding_iff]
  constructor
  · exact fun a=>⟨a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)⟩
  rintro ⟨a,b,d,e,f⟩ c h
  cases c <;> first | assumption | contradiction

#print axioms frontier
end LogicUnity.Lanes.AstraA9.Tape
