import LogicUnity.CrossRepo.O10Gain2Dialogue

/-! A syntax-independent higher-order recurrence. All joins are pointwise;
all iterations start afresh on the indicated continuation. -/
namespace LogicUnity.CrossRepo.O10Gain2
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body)
open LogicUnity.CrossRepo.O9Gain2
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot rootI)
open LogicUnity.CrossRepo.Gain2KPrimeRetained (iterLx iterLx_succ iterLx_lift)
open LogicUnity.CrossRepo.Gain2KPrimeProduct (r Good)
open LogicUnity.CrossRepo.O8Gain2 (feed feedRank)
open LogicUnity.CrossRepo.O3Gain2Bound (child_good)

abbrev F := S → S
abbrev B := F → F

def base (x : S) := addNode x x

def forest (g : F) : S → F
  | .z => fun x => .lim (dy g x)
  | .s y => fun x => .lim fun n => dy (fun h => forest h y) g n x
  | .lim v => fun x => .lim fun n => forest g (v n) x
termination_by structural y => y

def body (b : B) : S → B
  | .z => fun g x => .lim fun n => dy b g n x
  | .s y => fun g x => .lim fun n => dy (fun c => body c y) b n g x
  | .lim v => fun g x => .lim fun n => body b (v n) g x
termination_by structural y => y

def delta : B := fun g x => forest g x x

def copy (b : B) : D → B
  | .z => fun g x => body b x g x
  | .s y => fun g x => .lim fun n => dy (fun c => copy c y) b n g x
  | .lim v => fun g x => .lim fun n => copy b (v n) g x
  | .ask v => fun g x => copy b (v x) g x
termination_by structural y => y

def K : F := fun x => copy delta (hang .z x) base x
def head (y : S) := send .z (addNode .z y)
def Φ (x y : S) := copy delta (head y) K x

def ForestAt (l : Forest) (g : F) := ∀ {i x}, Presents i x → Presents (.unit i l) (g x)
def BodyAt (b : Body) (c : B) := ∀ {l g}, ForestAt l g → ForestAt (.mark l b) (c g)

theorem forestAt {l g j y} (h : ForestAt l g) (p : Presents j y) :
    ForestAt (.node l (j.lift 0 1)) (forest g y) := by
  induction p generalizing l g with
  | nil =>
    intro i x u
    rw [forest]; exact .lim (.unitLeaf i l) fun n => rep u (fun v => h v) _
  | @leaf j y _ ih =>
    intro i x u
    rw [forest]; exact .lim (.unit (.nodeLeaf l (j.lift 0 1))) fun n =>
      rep (P := ForestAt) (f := fun z => .node z (j.lift 0 1)) (g := fun z => forest z y) h (fun v => ih v) (2^n) u
  | @move _ j _ m _ ih =>
    intro i x u
    exact .move (j := .unit i (.node l (j.lift 0 1))) (.unit (.node (replayMove m (frame i)))) (ih h u)
  | lim m _ ih =>
    intro i x u
    rw [forest]; exact .lim (.unit (.node (replayLim m 1))) fun n => ih n h u

theorem bodyAt {b c j y} (h : BodyAt b c) (p : Presents j y) :
    BodyAt (.node b (j.lift 0 1)) (body c y) := by
  induction p generalizing b c with
  | nil =>
    intro l g v i x u
    rw [body]; exact .lim (.unit (.markLeaf l b)) fun n =>
      rep (P := ForestAt) (f := fun z => .mark z b) (g := c) v (fun w => h w) (2^n) u
  | @leaf j y _ ih =>
    intro l g v i x u
    rw [body]; exact .lim (.unit (.mark (.nodeLeaf b (j.lift 0 1)))) fun n =>
      rep (P := BodyAt) (f := fun z => .node z (j.lift 0 1)) (g := fun z => body z y) h (fun w => ih w) (2^n) v u
  | @move _ j _ m _ ih =>
    intro l g v i x u
    exact .move (j := .unit i (.mark l (.node b (j.lift 0 1))))
      (.unit (.mark (.node (replayMove m (frame i))))) (ih h v u)
  | lim m _ ih =>
    intro l g v i x u
    rw [body]; exact .lim (.unit (.mark (.node (replayLim m 1)))) fun n => ih n h v u

theorem Own.copyAt {b c k y} (h : BodyAt b c) (p : Own k y) :
    BodyAt (.copy b k) (copy c y) := by
  induction p generalizing b c with
  | nil =>
    intro l g v i x u
    rw [copy]; exact .move (.unit (.mark (Term.Move.copy (gs := []) (F := ⟨none,i⟩)))) (bodyAt h u v u)
  | @leaf j y _ ih =>
    intro l g v i x u
    rw [copy]; exact .lim (.unit (.mark (.copyLeaf b j))) fun n =>
      rep (P := BodyAt) (f := fun z => .copy z j) (g := fun z => copy z y) h (fun w => ih w) (2^n) v u
  | mv m _ ih =>
    intro l g v i x u
    exact .move (.unit (.mark (.deep (m i)))) (ih h v u)
  | ask m _ ih =>
    intro l g v i x u
    rw [copy]; exact .move (.unit (.mark (.deep (m i)))) (ih u h v u)
  | lim m _ ih =>
    intro l g v i x u
    rw [copy]; exact .lim (.unit (.mark (.deep m))) fun n => ih n h v u

theorem deltaAt : BodyAt .nil delta := by
  intro l g h i x p
  exact .move (.unit (Term.Move.mark0 (gs := []) (F := ⟨none,i⟩))) (forestAt h p p)

theorem kAt : ForestAt .kf K := by
  intro i x p
  have a : ForestAt .nil base := fun u => .move .unit0 (u.node u)
  exact .move (.unit (Term.Move.kf (gs := []) (F := ⟨none,i⟩)))
    ((Own.nil.hanging p).copyAt deltaAt a p)

def Feed (i j : Items) := Term.unit i (.mark .kf (.copy .nil (.unit .nil (.node .nil j))))

theorem action {i x k y} (p : Presents i x) (q : Own k y) :
    A i k (point x y) ∧ Presents (.unit i (.mark .kf (.copy .nil k))) (copy delta y K x) :=
  ⟨q.action p,q.copyAt deltaAt kAt p⟩

theorem feedAction {i j x y} (p : Presents i x) (q : Presents j y) :
    Presents (Feed i (j.lift 0 2)) (Φ x y) := (action p (Own.nil.unit (Plain.nil.node q))).2

theorem feedExact {i j x y} (p : Presents i x) (q : Presents j y)
    (g : Good (rootI (Feed i (j.lift 0 2)))) :
    r (rootI (Feed i (j.lift 0 2))) = mass (ht (Φ x y)) := rootRank g (feedAction p q).tree

def seq : ℕ → S
  | 0 => .z
  | n+1 => Φ (seq n) (seq n)

theorem iter (n : ℕ) : Presents (iterLx n) (seq n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have u := feedAction ih ih
    rw [iterLx_lift] at u
    rw [iterLx_succ]
    apply Presents.move (Term.Move.unit (.mark (.deep (.unit (Term.Move.mark0
      (gs := [⟨none,iterLx n⟩]) (F := ⟨some 0,.nil⟩))))))
    refine .move ?_ u
    refine .unit (.mark (.deep (.unit ?_)))
    simpa [Term.X,iterLx_lift,Term.lift] using Term.Move.reqLeaf (fs := [⟨none,iterLx n⟩,⟨some 0,.nil⟩])
      (own := some 0) (i := (.nil : Forest)) (c := 0) (by simp)

theorem feedEq (n : ℕ) : r (rootI (feed n)) = mass (ht (seq (n+1))) := by
  rw [←feedRank]; exact rootRank (child_good _) (iter _).tree

theorem parentEq : r KPRoot = ⨆ n : ℕ, mass (ht (seq (2^(n+1)))) := by
  rw [O7Gain2.parent_eq]; exact congrArg iSup (funext fun n => rootRank (child_good _) (iter _).tree)

#print axioms forestAt
#print axioms bodyAt
#print axioms Own.copyAt
#print axioms deltaAt
#print axioms kAt
#print axioms action
#print axioms feedAction
#print axioms feedExact
#print axioms iter
#print axioms feedEq
#print axioms parentEq
end LogicUnity.CrossRepo.O10Gain2
