import LogicUnity.CrossRepo.JointPinsWellorderRun

/-!
# A root model reads the entire Laver–Steel test on its critical points

The test uses actual right applications in the given algebra. It needs
only the named pure terms and nested finite sets of generators. No
composition laws or injectivity of the action are required.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


variable (v : Roots B r)
include v

include L in
theorem reading_ladder (F : Finset X) (t : LTerm) (n : ℕ) :
    ∃ i, Reading B r (F,i) (term B (r F) t) (gamma B (r ∅) n) := by
  let p := grow (D:=initial L) (root L) F (∅,n)
  have e : p.1 = F := by unfold p; rw [support]; simp
  have m := v.read_grow L (∅,n) F
  change gamma B (r p.1) p.2 = gamma B (r ∅) n at m
  rw [e] at m
  exact ⟨mark p.2 t,p.2,t,rfl,rfl,m.symm⟩

theorem escape_from_entries (h : WellFounded (Less (X:=X) (D:=Dₛ) zₛ))
    (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) : Escapes B r := by
  intro b
  obtain ⟨n,w⟩ := cof b
  have main (p : State X) : ∀ a, Reading B r p a (gamma B (r ∅) n) →
      Acc (RootStep B r b) (p.1,a) := by
    induction p using h.induction with
    | h p ih =>
      intro a u
      constructor
      rintro ⟨G,c⟩ ⟨s,_,l,e⟩
      change c = B.app a (r G) at e
      change p.1 ⊆ G at s
      change B.crit a < b at l
      have eq : (grow (D:=Dₛ) zₛ G p).1 = G := by
        rw [support,Finset.union_eq_left.mpr s]
      obtain ⟨i,t,f⟩ := (Reading.grow L v u G).tick (l.trans w)
      have d : Less (D:=Dₛ) zₛ ((grow (D:=Dₛ) zₛ G p).1,i) p :=
        (right _ G _ _).mp ((fiber _ _ _ _).mpr t)
      have a' := ih _ d _ f
      rw [eq,← e] at a'
      exact a'
  refine ⟨fun ⟨F,a⟩ => ?_⟩
  by_cases e : ∃ t, a = term B (r F) t
  · obtain ⟨t,rfl⟩ := e
    obtain ⟨i,v⟩ := reading_ladder L v F t n
    exact main _ _ v
  exact .intro _ fun _ l => (e l.2.1).elim

theorem entries_from_escape (h : Escapes B r) :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) := by
  have wf : WellFounded (fun a b : α => a < b) := wellFounded_lt
  have block (b : α) : ∀ p, height B r p = b → Acc (Less (D:=Dₛ) zₛ) p := by
    induction b using wf.induction with
    | h b lower =>
      have main (x : Finset X × B.A) : ∀ p, p.1 = x.1 → Reading B r p x.2 b →
          Acc (Less (D:=Dₛ) zₛ) p := by
        induction x using (h b).transGen.induction with
        | h x ih =>
          intro p eq t
          constructor
          intro q l
          rcases ((height_le L v l).trans_eq t.height).lt_or_eq with d|d
          · exact lower _ d q rfl
          obtain ⟨G,c,g,s,e⟩ := reading_run L v t l d
          rw [eq,Prod.mk.eta] at s
          have f := ih _ s _ e g
          exact .intro _ fun y a => f.inv ((right _ _ _ _).mpr a)
      intro p d
      obtain ⟨a,t⟩ := reading_exists B r p
      rw [d] at t
      exact main (p.1,a) p rfl t
  exact ⟨fun p => block _ p rfl⟩

theorem entries_iff_escape (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) ↔ Escapes B r :=
  ⟨fun h => escape_from_entries L v h cof,entries_from_escape L v⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.escape_from_entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.entries_from_escape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.entries_iff_escape
