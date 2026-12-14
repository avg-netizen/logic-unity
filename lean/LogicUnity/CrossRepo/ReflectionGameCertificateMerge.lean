import LogicUnity.CrossRepo.ReflectionDiagramGame

/-! The local certificate argument behind the powerset-free treatment on
paper: gather one ordinal trap per legal answer, merge pointwise using
least available labels, then take the complement of certified losers.
This does not formalize ZFC-minus or its internal sets in Lean. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame

universe u
open Ordinal Order

variable {S Q R : Type u}

structure OrdinalTrap (G : Arena S Q R) where
  marked : Set S
  label : S → Ordinal.{u}
  trap : ∀ s ∈ marked, G.legal s → ∃ q, ∀ r, G.legal (G.move s q r) →
    G.move s q r ∈ marked ∧ label (G.move s q r) < label s

def OrdinalTrap.toObstruction {G : Arena S Q R} (T : OrdinalTrap G) : Obstruction G where
  marked := T.marked
  below := fun x y => T.label x < T.label y
  wf := InvImage.wf _ wellFounded_lt
  trap := T.trap

private noncomputable def RankChoice {G : Arena S Q R} (s : S) (q : Q)
    (T : ∀ r, G.legal (G.move s q r) → OrdinalTrap G) : S → Set Ordinal.{u} :=
  fun x => {a | (x = s ∧ a = (⨆ t : {r // G.legal (G.move s q r)},
    (T t.val t.prop).label (G.move s q t.val) + 1)) ∨
      ∃ r ok, x ∈ (T r ok).marked ∧ a = (T r ok).label x}

private noncomputable def MinChoice (C : S → Set Ordinal.{u}) (x : S) : Ordinal.{u} := by
  classical
  exact if h : (C x).Nonempty then wellFounded_lt.min (C x) h else 0

private theorem min_mem {C : S → Set Ordinal.{u}} {x : S} (h : (C x).Nonempty) :
    MinChoice C x ∈ C x := by
  classical
  rw [MinChoice,dif_pos h]
  exact (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).prop_min h

private theorem min_le {C : S → Set Ordinal.{u}} {x : S} {a : Ordinal.{u}} (h : a ∈ C x) :
    MinChoice C x ≤ a := by
  classical
  have h' : (C x).Nonempty := ⟨a,h⟩
  rw [MinChoice,dif_pos h']
  exact le_of_not_gt (wellFounded_lt.not_lt_min _ h)

/-- Merge the collected certificates by least labels, with one new
label for the root. A root that already occurs in an old certificate
can use its old trap whenever that already gives a smaller label. -/
theorem ordinalTrap_merge {G : Arena S Q R} (s : S) (q : Q)
    (T : ∀ r : R, G.legal (G.move s q r) → OrdinalTrap G)
    (replies : ∀ r (ok : G.legal (G.move s q r)), G.move s q r ∈ (T r ok).marked) :
    ∃ O : OrdinalTrap G, s ∈ O.marked := by
  classical
  let C := RankChoice s q T
  refine ⟨⟨{x | (C x).Nonempty},MinChoice C,?_⟩,?_⟩
  · intro x hx xlegal
    change (C x).Nonempty at hx
    have data := min_mem hx
    change (_ ∨ _) at data
    rcases data with ⟨rfl,eq⟩ | ⟨r,ok,mem,eq⟩
    · refine ⟨q,?_⟩
      intro r ok
      let t : {r // G.legal (G.move x q r)} := ⟨r,ok⟩
      have option : (T r ok).label (G.move x q r) ∈ C (G.move x q r) :=
        Or.inr ⟨r,ok,replies r ok,rfl⟩
      refine ⟨⟨_,option⟩,(min_le option).trans_lt ?_⟩
      rw [eq]
      exact (lt_add_one _).trans_le
        (Ordinal.le_iSup (fun t : {r // G.legal (G.move x q r)} =>
          (T t.val t.prop).label (G.move x q t.val)+1) t)
    · obtain ⟨q',reduce⟩ := (T r ok).trap x mem xlegal
      refine ⟨q',?_⟩
      intro r' legal
      obtain ⟨m,lt⟩ := reduce r' legal
      have option : (T r ok).label (G.move x q' r') ∈ C (G.move x q' r') :=
        Or.inr ⟨r,ok,m,rfl⟩
      exact ⟨⟨_,option⟩,(min_le option).trans_lt (eq.symm ▸ lt)⟩
  · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩

/-- The positive outcome is supported by the set of positions for which
there is no ordinal trap. This proof uses the local merge, not a power
set of all support candidates. -/
theorem support_of_no_ordinalTrap (G : Arena S Q R) :
    Supports G {s | ¬ ∃ T : OrdinalTrap G, s ∈ T.marked} := by
  classical
  intro s hs
  change ¬ ∃ T : OrdinalTrap G, s ∈ T.marked at hs
  have legal : G.legal s := by
    by_contra h
    refine hs ⟨⟨{s},fun _ => 0,?_⟩,by simp⟩
    intro x hx l
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (h l).elim
  refine ⟨legal,?_⟩
  intro q
  by_contra! bad
  have premise (r : R) : ∃ T : OrdinalTrap G, G.move s q r ∈ T.marked := by
    have br := bad r
    change ¬ ∀ T : OrdinalTrap G, G.move s q r ∉ T.marked at br
    push Not at br
    exact br
  let T (r : R) (_ok : G.legal (G.move s q r)) : OrdinalTrap G := (premise r).choose
  exact hs (ordinalTrap_merge s q T (fun r _ => (premise r).choose_spec))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame.ordinalTrap_merge
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame.support_of_no_ordinalTrap
