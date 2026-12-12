import LogicUnity.Lanes.AstraA8.PairLift

/-! Compress the operator induction to attachments that actually jump.
No negative rank premises occur in the compressed relation. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {a o : Op} {W Z V : Pat} {t q : R}

/-- A request annotated with the external terminal that generated it. -/
def AtRow (a o : Op) (W : Pat) (q : R) :=
  ∃ V t X, Test o V ∧ Link o V t W q ∧ Part W q a ∧
    StepR rawStep X (W++[q]) ∧ ∀ U, Test a U → a.out U <+: X

def Active (o : Op) := ∃ a W q, AtRow a o W q ∧ o.H.length+1<src q

def JumpRequest (a o : Op) := TransGen Request a o ∧ Active a

theorem at_iff : Request a o ↔ ∃ W q, AtRow a o W q := by
  constructor
  · rintro ⟨V,t,W,q,X,e⟩;exact ⟨W,q,V,t,X,e⟩
  rintro ⟨W,q,V,t,X,e⟩;exact ⟨V,t,W,q,X,e⟩

theorem AtRow.info (edge : AtRow a o W q) :
    Valid (W++[q]) ∧ Part W q a := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩,part,_⟩ := edge
  exact ⟨v,part⟩

theorem edge_drop {b : Op} {Y : Pat} {r : R}
    (first : AtRow a o W q) (second : AtRow b a Y r) (quiet : ¬Active a) :
    src r<src q ∨ (src r=src q ∧ cost (src q) (hd r)<cost (src q) (hd q)) := by
  have cap : src r≤a.H.length+1 := not_lt.mp (fun h=>quiet ⟨b,Y,r,second,h⟩)
  obtain ⟨V,t,_,test,link,_⟩ := second
  obtain ⟨_,se,he,_⟩ := link.data
  obtain ⟨m,ext,_⟩ := link
  obtain ⟨v,part⟩ := first.info
  cases part with
  | @rep p i j k S lo e =>
    left
    rw [e,se]
    change src t≤(W.take (p-1)).length at ext
    change sh ((W.take (p-1)).length+1) _ (src t)<p
    rw [sh,if_pos (by omega)]
    rw [List.length_take] at ext;omega
  | copy hi =>
    have u := rowAt_last v
    have bd := cuts u
    have lo : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
    have len : (copyOp W q).H.length+1=cutLo q := by
      change (W.take (cutLo q-1)).length+1=cutLo q
      rw [List.length_take];omega
    have eq : src q=cutLo q := if_neg (by omega)
    obtain ⟨i,ut⟩ := row_mem test.valid (List.mem_append_right _ m)
    rw [se,len] at cap
    rw [se,he,eq]
    exact descent u hi ut (test.supported t m) (by omega) cap

/-- The nested numerical induction is confined to stretches without
active operators. It never bounds the number of jumps. -/
theorem between (ih : ∀ a, JumpRequest a o → Acc Request a) :
    ∀ p k b a W q, ReflTransGen Request b o → AtRow a b W q →
      src q=p → cost p (hd q)=k → Acc Request a := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p low =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k small =>
      rintro b a W q pre step rfl rfl
      have edge := at_iff.mpr ⟨W,q,step⟩
      have path := ReflTransGen.head edge pre
      by_cases active : Active a
      · apply ih a
        refine ⟨?_,active⟩
        rcases reflTransGen_iff_eq_or_transGen.mp pre with eq|go
        · rw [eq];exact .single edge
        exact .head edge go
      refine Acc.intro _ ?_
      intro d next
      obtain ⟨Y,r,l⟩ := at_iff.mp next
      rcases edge_drop step l active with lt|⟨eq,lt⟩
      · exact low _ lt _ _ _ _ _ path l rfl rfl
      exact small _ lt _ _ _ _ path l eq rfl

theorem jump_red (acc : Acc JumpRequest o) : Red o := by
  apply reducible
  induction acc with
  | intro o _ ih =>
    refine Acc.intro _ ?_
    intro a r
    obtain ⟨W,q,step⟩ := at_iff.mp r
    exact between ih _ _ _ _ _ _ .refl step rfl rfl

theorem jump_iff : Red o ↔ Acc JumpRequest o := by
  refine ⟨fun red=>?_,jump_red⟩
  suffices ∀ a, Acc (TransGen Request) a → Acc JumpRequest a from
    this o (acc_transGen_iff.mpr (accessible red))
  intro a h
  induction h with
  | intro a _ ih => exact .intro _ (fun b e=>ih b e.1)

theorem active_wide (row : AtRow a o W q) (live : Active a) :
    3≤hd q ∧ 4<q.1.length ∧ a=copyOp W q := by
  obtain ⟨v,part⟩ := row.info
  obtain ⟨b,T,r,⟨U,y,_,test,link,_⟩,lt⟩ := live
  obtain ⟨_,se,_,_⟩ := link.data
  obtain ⟨m,ext,_⟩ := link
  rw [se] at lt
  cases part with
  | @rep p i j k S lo e =>
    change (W.take (p-1)).length+1<sh ((W.take (p-1)).length+1) _ (src y) at lt
    change src y≤(W.take (p-1)).length at ext
    rw [sh,if_pos (by omega)] at lt;omega
  | copy hi =>
    refine ⟨hi,?_,rfl⟩
    have u := rowAt_last v
    have bd := cuts u
    have lo : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
    have len : (copyOp W q).H.length+1=cutLo q := by
      change (W.take (cutLo q-1)).length+1=cutLo q
      rw [List.length_take];omega
    rw [len] at lt
    obtain ⟨_,uy⟩ := row_mem test.valid (List.mem_append_right _ m)
    exact lt_of_not_ge (fun small=>(Five.short_image u small
      (test.supported y m _ (src_mem uy)) (by omega)).not_gt lt)

#print axioms edge_drop
#print axioms jump_iff
#print axioms active_wide
end LogicUnity.Lanes.AstraA8.Transform
