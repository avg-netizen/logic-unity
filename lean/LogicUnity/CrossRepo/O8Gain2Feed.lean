import LogicUnity.CrossRepo.O8Gain2Point

/-! Which continuation is live? Body values in front of copy heads are
zero throughout the block descent. The request can still feed a retained
item into a forest node, *inside* the list under such a head. -/
namespace LogicUnity.CrossRepo.O8Gain2
open Ordinal Relation
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.DeepRequests (Term Cap Items Body Roots Forest)
open LogicUnity.CrossRepo.DeepRequests.Block (blockRoot)
open LogicUnity.CrossRepo.Gain2KPrimeProduct (r Good)
open LogicUnity.CrossRepo.Gain2KPrimeRetained (iterLx iterLx_succ iterLx_lift)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot P1 Lx KP_lim)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq)
open LogicUnity.CrossRepo.RawNumericLeaves (value_eq value_rank)
open LogicUnity.CrossRepo.O3Gain2Bound (child_good)
open LogicUnity.CrossRepo.O7Gain2 (parent_eq liftBill)

private def Base : Body → Prop
  | .nil | .copy _ _ => True
  | _ => False

/-- Every prefix immediately to the left of a copy is empty or ends in a copy. -/
def Clean : {z : Zone} → Term z → Prop
  | _, .nil | _, .kf => True
  | _, .node i k | _, .req _ i k => Clean i ∧ Clean k
  | _, .unit i l => Clean i ∧ Clean l
  | _, .mark l b => Clean l ∧ Clean b
  | _, .copy b k => Base b ∧ Clean b ∧ Clean k
  | _, .om i => Clean i

variable {z : Zone} {t u : Term z}
private theorem lifted (h : Clean t) (a n : ℕ) : Clean (t.lift a n) := by
  induction t with
  | nil | kf => trivial
  | node _ _ x y | req _ _ _ x y | unit _ _ x y | mark _ _ x y => exact ⟨x h.1,y h.2⟩
  | om _ x => exact x h
  | copy b _ x y =>
    refine ⟨?_,x h.2.1,y h.2.2⟩
    have v := h.1
    cases b <;> exact v

private theorem material {o} {i : Items} (h : Clean t) (k : Clean i) : Clean (Term.X o t i) := by
  cases o with
  | some => exact ⟨h,k⟩
  | none => cases z <;> first | exact h | exact ⟨h,k⟩

private def Frames (fs : List Cap) := ∀ f ∈ fs, Clean f.list
private theorem last {gs : List Cap} {F : Cap} (h : Frames (gs++[F])) : Clean F.list :=
  h F (by simp)

private theorem moved {fs own} (m : Term.Move fs own t u) (h : Clean t) (v : Frames fs) : Clean u := by
  induction m with
  | node _ ih => exact ⟨h.1,ih h.2 v⟩
  | req _ ih => exact ⟨h.1,ih h.2 v⟩
  | mark _ ih => exact ⟨h.1,ih h.2 v⟩
  | unit _ ih =>
    refine ⟨h.1,ih h.2 ?_⟩
    intro f hf
    simp only [List.mem_append,List.mem_singleton] at hf
    rcases hf with hf|rfl
    · exact v _ hf
    · exact h.1
  | deep _ ih => exact ⟨h.1,h.2.1,ih h.2.2 v⟩
  | unit0 => exact material h.1 h.1
  | mark0 => exact material h.1 (lifted (last v) _ _)
  | copy => exact material h.2.1 (lifted (last v) _ _)
  | reqLeaf l => exact material h.1 (lifted (v _ (List.getElem_mem l)) _ _)
  | @om _ _ i => exact ⟨h,trivial,trivial,trivial,material trivial (lifted (t := i) h _ _)⟩
  | kf => exact ⟨trivial,trivial,trivial,material trivial (lifted (last v) _ _)⟩

private theorem repeatP {P : Term z → Prop} {f : Term z → Term z} (h : P t)
    (step : ∀ j, P j → P (f j)) (n : ℕ) : P (Term.rep f n t) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Term.rep_succ]; exact step _ ih

private theorem limit {f} (m : Term.Lim t f) (h : Clean t) (n : ℕ) : Clean (f n) := by
  induction m with
  | node _ ih => exact ⟨h.1,ih h.2⟩
  | req _ ih => exact ⟨h.1,ih h.2⟩
  | unit _ ih => exact ⟨h.1,ih h.2⟩
  | mark _ ih => exact ⟨h.1,ih h.2⟩
  | deep _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | nodeLeaf | reqLeaf | unitLeaf | markLeaf =>
    apply repeatP (P := Clean) h.1
    exact fun _ hj => ⟨hj,h.2.1⟩
  | copyLeaf b k =>
    exact (repeatP (P := fun i => Base i ∧ Clean i) (f := fun i => .copy i k)
      (t := b) ⟨h.1,h.2.1⟩ (fun _ hj => ⟨trivial,hj.1,hj.2,h.2.2.1⟩) (2^n)).2

theorem blockClean {t : Roots} (p : ReflTransGen Step0 blockRoot t) : Clean t := by
  induction p with
  | refl =>
    simp [blockRoot,DeepRequests.Checks.blockTerm,DeepRequests.Checks.K',Clean,Base]
  | tail _ s ih =>
    cases s with
    | move m => exact moved m ih (by simp [Frames])
    | lim n m => exact limit m ih n

theorem zeroContinuation {b : Body} {k : Items} (h : Clean (.copy b k)) (ρ : List Ordinal.{0}) :
    (evq b ρ).val = fun _ => 0 := by
  have v := h.1
  cases b <;> first | rfl | exact False.elim v

/-- This is the *unexhausted* forest request. Only two M moves are
needed; no dyadic limit or erasure has been chosen. -/
def feed (n : ℕ) : Items := .unit (iterLx n) (.mark .kf (.copy .nil
    (.unit .nil (.node .nil (iterLx n)))))

private theorem firstMove (n : ℕ) : Term.Move [] none (iterLx (n+1))
    (.unit (iterLx n) (.mark .kf (.copy .nil (.unit .nil (.req 0 .nil .nil))))) := by
  rw [iterLx_succ]
  exact .unit (.mark (.deep (.unit (Term.Move.mark0 (gs := [⟨none,iterLx n⟩])
    (F := ⟨some 0,.nil⟩)))))

private theorem secondMove (n : ℕ) : Term.Move [] none
    (.unit (iterLx n) (.mark .kf (.copy .nil (.unit .nil (.req 0 .nil .nil))))) (feed n) := by
  refine .unit (.mark (.deep (.unit ?_)))
  have v := Term.Move.reqLeaf (fs := [⟨none,iterLx n⟩,⟨some 0,.nil⟩]) (own := some 0)
    (i := (.nil : Forest)) (c := 0) (by simp)
  simpa [Term.X,iterLx_lift] using v

theorem readFeed (n : ℕ) : O4Gain2OpAction.Red (iterLx (n+1)) (feed n) := by
  intro c hf ho
  exact (ReflTransGen.single (c.mv (by rw [hf,ho]; exact firstMove n))).tail
    (c.mv (by rw [hf,ho]; exact secondMove n))

open LogicUnity.CrossRepo.Gain2KPrimePath (rootI)

theorem feedRank (n : ℕ) : r (child (n+1)) = r (rootI (feed n)) := by
  have g := child_good (n+1)
  have h := Term.Move.node (own := none) (i := (.nil : Roots)) (.node (own := none) (i := .nil) (firstMove n))
  have u := Gain2CalibrationStrict.rank_move h g.ok (value_rank g.ranked)
  exact (value_eq (Gain2CalibrationStrict.rank_move (.node (own := none) (.node (own := none) (secondMove n)))
    (h.ok DeepRequests.Ctx.root g.ok) u)).symm

theorem feedCut {x : Ordinal.{0}} : x < r KPRoot ↔
    ∃ m : ℕ, x < r (rootI (feed (2^(m+1)-1))) := by
  rw [parent_eq,Ordinal.lt_iSup_iff]
  apply exists_congr
  intro m
  rw [←feedRank,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

/-- Even reselecting an arbitrary point descendant at each branch
cannot witness this strict cut via the point valuation alone. -/
theorem escape {x : Ordinal.{0}} (l : liftBill 0 ≤ x) (h : x < r KPRoot) :
    ∃ m : ℕ, (⨆ t : Roots, (evq t []).val 0) < x ∧ x < r (rootI (feed (2^(m+1)-1))) := by
  obtain ⟨m,u⟩ := feedCut.mp h
  exact ⟨m,pointBarrier.trans_le l,u⟩

#print axioms blockClean
#print axioms zeroContinuation
#print axioms readFeed
#print axioms feedRank
#print axioms feedCut
#print axioms escape
end LogicUnity.CrossRepo.O8Gain2
