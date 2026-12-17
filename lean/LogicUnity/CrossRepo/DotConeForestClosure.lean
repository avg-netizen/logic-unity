import LogicUnity.CrossRepo.DotConeForestRank
import LogicUnity.CrossRepo.DotConeDonorRunout
import LogicUnity.CrossRepo.RawLiteralReach

/-! The scoped forest reader for all compact floors, and closure under every
literal child, including the neutral transient positions inside an M macro. -/
namespace LogicUnity.CrossRepo.DotConeForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone emptyRegs)
open RawCallOrder RawLiteralReach

theorem rows_eq (t : Roots) : t.rows=Cursor.root.read t := by
  simp [Term.rows,Cursor.root,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base]

def compactRoot (n : ℕ) : Roots := .node .nil (.node .nil (.unit .nil (.pending n)))

theorem compactRoot_ok (n : ℕ) : (compactRoot n).Ok Top 0 := by
  simp only [compactRoot,Term.Ok,true_and]
  cases n with
  | zero => trivial
  | succ n => cases n <;> trivial

theorem compactRoot_rows (n : ℕ) : (compactRoot n).rows=BOGainLimit.compact n := by
  rw [rows_eq,compactRoot,Cursor.read_node,Cursor.read_node]
  change ((Cursor.root.enter .node (Term.nil : Roots).word).enter .node (Term.nil : Term .kids).word).read
    (Term.unit .nil (.pending n)) = _
  rw [Cursor.read_unit,Cursor.read_pending,DotConeDonorStep.compact_eq_input]
  change DotConeDonorStep.stem ++ [DotConeDonorStep.unitR 3 4 5] ++
    DotConeDonorStep.donorPairs 3 4 5 6 n = _
  rfl

/-- Every neutral intermediate tape is represented by its scoped endpoint
and an actual remaining M run. No rank is part of the representation. -/
def Packet (P : Pat) : Prop := ∃ (k : ℕ) (t : Roots),
    t.Ok Top 0 ∧ moves k P=some t.rows

theorem Packet.of_term {t : Roots} (h : t.Ok Top 0) : Packet t.rows := ⟨0,t,h,rfl⟩

theorem Packet.compact (n : ℕ) : Packet (BOGainLimit.compact n) := by
  rw [←compactRoot_rows]
  exact .of_term (compactRoot_ok n)

theorem root_leaf_case (i : Roots) : Raw.case (Term.node i .nil : Roots).rows=.successor ∧
    (Term.node i .nil : Roots).rows.dropLast=i.rows := by
  rw [rows_eq,rows_eq,Cursor.read_leaf]
  exact ⟨by change Raw.case (base++_++[nodeRow 0 _])=.successor
            rw [case_node]; rfl,
         List.dropLast_concat ..⟩

/-- Literal one-call closure. For an encoded E state, all parameters,
including the zero-width argument not counted in the rank, are also
represented (by `positive_or_zero_limit` below). -/
theorem Packet.rawStep {P Q : Pat} (h : Packet P) (e : StepR RawCallOrder.rawStep Q P) :
    Packet Q := by
  obtain ⟨j,ej⟩ := e
  obtain ⟨k,t,ok,h⟩ := h
  cases k with
  | succ k =>
    have tag : Raw.case P=.M := by
      by_contra z
      rw [moves,if_neg z] at h
      contradiction
    cases m : M P with
    | none => simp [moves,tag,m] at h
    | some R =>
      have eq : R=Q := by
        by_cases z : j=0 <;> simpa [RawCallOrder.rawStep,tag,m,z] using ej
      subst Q
      exact ⟨k,t,ok,by simpa [moves,tag,m] using h⟩
  | zero =>
    have eq : P=t.rows := Option.some.inj h
    subst P
    rcases t.classify (fs:=[]) (own:=none) ok (fun r hr=>hr.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,m⟩ | ⟨f,l⟩
    · have z : Raw.case (Term.nil : Roots).rows=.zero := by decide
      simp [RawCallOrder.rawStep,z] at ej
    · have ⟨tag,drop⟩ := root_leaf_case i
      have q : i.rows=Q := by
        by_cases z : j=0 <;> simpa [RawCallOrder.rawStep,tag,drop,z] using ej
      exact q ▸ Packet.of_term ok.1
    · obtain ⟨k,pos,mv⟩ := m.raw Placed.root ok (stable_of_local (by decide) : Stable base)
      rw [←rows_eq,←rows_eq] at mv
      cases k with
      | zero => omega
      | succ k =>
        have tag : Raw.case t.rows=.M := by
          by_contra z
          rw [moves,if_neg z] at mv
          contradiction
        cases m' : M t.rows with
        | none => simp [moves,tag,m'] at mv
        | some R =>
          have eq : R=Q := by
            by_cases z : j=0 <;> simpa [RawCallOrder.rawStep,tag,m',z] using ej
          subst Q
          exact ⟨k,u,m.ok Ctx.root ok,by simpa [moves,tag,m'] using mv⟩
    · have ⟨tag,hE⟩ := l.raw Cursor.root Placed.root.zoned.bound
      rw [←rows_eq] at tag
      have h' : E t.rows (j+1)=some (f (j+1)).rows := by simp only [rows_eq]; exact hE (j+1)
      have q : (f (j+1)).rows=Q := Option.some.inj (h'.symm.trans
        (by simpa [RawCallOrder.rawStep,tag] using ej))
      exact q ▸ Packet.of_term (l.ok ok (j+1))

/-- There is no upper cap assumption and no appeal to the known
well-foundedness of the compact floors in this closure theorem. -/
theorem Packet.reached {P Q : Pat} (k : Packet P) (reach : Reaches P Q) : Packet Q := by
  induction reach with
  | refl => exact k
  | tail _ edge ih => exact ih (k.rawStep edge)

theorem all_compact_descendants {n : ℕ} {Q : Pat} (reach : Reaches (BOGainLimit.compact n) Q) :
    Packet Q := (Packet.compact n).reached reach

theorem positive_or_zero_limit {t : Roots} {f : ℕ → Roots} (h : Term.Lim t f)
    (ok : t.Ok Top 0) :
    Raw.case t.rows=.limit ∧ ∀ m, E t.rows m=some (f m).rows ∧ Packet (f m).rows := by
  obtain ⟨tag,e⟩ := h.raw Cursor.root Placed.root.zoned.bound
  exact ⟨by rwa [rows_eq],fun m=>⟨by simp only [rows_eq];exact e m,Packet.of_term (h.ok ok m)⟩⟩

theorem compact_gain_under_lawful {V : Roots → Ordinal.{0}} (h : Lawful V) (n : ℕ) :
    BOCutSeries.gain (n+1)=V (compactRoot (n+1)) := by
  apply hasRankRaw_unique (BOGainLimit.compact_rank n)
  rw [←compactRoot_rows]
  exact (compactRoot (n+1)).rank h (compactRoot_ok _)

#print axioms all_compact_descendants
#print axioms positive_or_zero_limit
#print axioms compact_gain_under_lawful

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.compactRoot_rows
#print axioms LogicUnity.CrossRepo.DotConeForest.Packet.rawStep
