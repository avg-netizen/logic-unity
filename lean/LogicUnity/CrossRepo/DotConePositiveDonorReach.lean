import LogicUnity.CrossRepo.DotConeDialogueOccurrence
import LogicUnity.CrossRepo.RawStableFrontier

/-! A literal branch that uses a nonempty pending donor in both lexical
owners, uniformly in its size. Stable prefix cuts are justified by
reachability, not by treating E at parameter zero as a rank call. -/
namespace LogicUnity.CrossRepo.DotConePositiveDonor
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs)
open DotConeForest (Term Cap Cursor Placed Ctx rows_eq)
open RawCallOrder RawLiteralReach RawStableFrontier
open DotConeDialogueOccurrence (reachable_of_moves)

abbrev Items := DotConeForest.Items
abbrev Roots := DotConeForest.Roots
abbrev Forest := DotConeForest.Forest
abbrev Body := DotConeForest.Body

def Tail {z : Zone} (p q : Term z) : Prop := ∀ e s j,
  p.word.emit e s j <+: q.word.emit e s j

namespace Tail
theorem nil (q : Term z) : Tail .nil q := by
  intro e s j; simp [Term.word,DotConeForest.FWord.empty]

private theorem appendHead {p q : Term z}
    (h : Tail p q) (head : DotConeForest.Head) (w : DotConeForest.FWord) :
    ∀ e s j, (w.join (.headed head p.word)).emit e s j <+:
      (w.join (.headed head q.word)).emit e s j := by
  intro e s j
  simp only [DotConeForest.FWord.join,DotConeForest.FWord.headed,List.prefix_append_right_inj,
    List.cons_prefix_cons]
  exact ⟨trivial,h _ _ _⟩

theorem node {p q : Term z.under} (h : Tail p q) (i : Term z) : Tail (.node i p) (.node i q) :=
  h.appendHead .node i.word

theorem unit {p q : Forest} (h : Tail p q) (i : Items) : Tail (.unit i p) (.unit i q) :=
  h.appendHead .unit i.word

theorem mark {p q : Body} (h : Tail p q) (l : Forest) : Tail (.mark l p) (.mark l q) :=
  h.appendHead .mark l.word

theorem copy {p q : Items} (h : Tail p q) (b : Body) : Tail (.copy b p) (.copy b q) :=
  h.appendHead .copy b.word

theorem req {p q : Items} (h : Tail p q) (c : ℕ) (i : Term z) : Tail (.req c i p) (.req c i q) :=
  h.appendHead (.req c) i.word

theorem rows {p q : Roots} (h : Tail p q) : p.rows <+: q.rows := by
  unfold Term.rows
  obtain ⟨r,hr⟩ := h _ _ _
  exact ⟨r,by rw [List.append_assoc,hr]⟩

end Tail

theorem reach_valid {p q : Pat} (h : Reaches p q) (v : RawBLPWellFormed.Valid p) :
    RawBLPWellFormed.Valid q := by
  induction h with
  | refl => exact v
  | tail _ e ih =>
    obtain ⟨j,ej⟩ := e
    exact ih (RawBLPWellFormed.raw_call_valid v ej)

theorem reach_stable {p q : Pat} (h : Reaches p q) (v : RawBLPWellFormed.Valid p) (s : Stable p) :
    Stable q := by
  induction h with
  | refl => exact s
  | tail _ e ih =>
    obtain ⟨j,ej⟩ := e
    exact ih (RawBLPWellFormed.raw_call_valid v ej) (raw_stable v s ⟨j,ej⟩)

theorem reach_prefix {r : ℕ} {p q : Roots}
    (h : Reaches (BOGainLimit.compact (r+1)) q.rows) (cut : Tail p q) :
    Reaches (BOGainLimit.compact (r+1)) p.rows := by
  have v := BOGainLimit.compact_valid (r+1)
  have cv := reach_valid h v
  have cs := reach_stable h v (BOGainLimit.compact_stable (r+1))
  have cr := h.ranked ⟨_,BOGainLimit.compact_rank r⟩
  have pn : 2≤p.rows.length := by simp [Term.rows,base]
  have e := cut.rows
  have rr := RawStablePrefixAccess.complete_prefix_reached cv cs cr pn e.length_le
  obtain ⟨tail,eq⟩ := e
  have et : q.rows.take p.rows.length = p.rows := by rw [← eq]; simp
  exact h.trans (et ▸ rr)

theorem move {p q : Roots} (ok : p.Ok DotConeForest.Top 0) (m : Term.Move [] none p q) :
    Reaches p.rows q.rows := by
  obtain ⟨k,_,eq⟩ := m.raw Placed.root ok (stable_of_local (by decide) : Stable base)
  rw [←rows_eq,←rows_eq] at eq
  exact reachable_of_moves eq

theorem call {p : Roots} {f} (l : Term.Lim p f) (ok : p.Ok DotConeForest.Top 0) (n : ℕ) :
    Reaches p.rows (f (n+1)).rows := by
  obtain ⟨tg,eq⟩ := DotConeForest.positive_or_zero_limit l ok
  exact .openAt tg (eq (n+1)).1

abbrev D (n : ℕ) : Forest := Term.pending n
abbrev U (n : ℕ) : Items := .unit .nil (D n)
abbrev root (l : Forest) (b : Body) : Roots := DotConeDialogue.wrap (.unit .nil (.mark l b))
abbrev outer (n : ℕ) (k : Items) : Roots := root (D (n+1)) (.copy .nil k)
abbrev req (n : ℕ) : Items := .req 0 (U n) .nil

def destination (n : ℕ) : Roots := root (D (n+1)) (.copy (.copy .nil (req n)) (req n))

#print axioms reach_stable
#print axioms reach_prefix


private theorem pending_ok (n : ℕ) (A : ℕ→Prop) (k : ℕ) : (D n).Ok A k := by
  cases n with
  | zero => trivial
  | succ n => cases n <;> trivial

private abbrev F0 : Cap := ⟨none,.nil⟩
private abbrev F1 : Cap := ⟨some 0,.nil⟩

private theorem rootM {l : Forest} {b c : Body}
    (h : Term.Move [F0] none b c) :
    Term.Move [] none (root l b) (root l c) :=
  .node (.node (.unit (.mark h)))

private theorem innerM {l : Forest} {p q : Items}
    (h : Term.Move [F0] (some 0) p q) :
    Term.Move [] none (root l (.copy .nil p)) (root l (.copy .nil q)) :=
  rootM (.deep h)

private theorem rootL {l : Forest} {b : Body} {f}
    (h : Term.Lim b f) :
    Term.Lim (root l b) (fun m => root l (f m)) :=
  .node (.node (.unit (.mark h)))

private theorem innerL {l : Forest} {p : Items} {f}
    (h : Term.Lim p f) :
    Term.Lim (root l (.copy .nil p)) (fun m => root l (.copy .nil (f m))) :=
  rootL (.deep h)

@[simp] private theorem lift_pending (a d n : ℕ) : (D n).lift a d=D n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private def v0 (n : ℕ) := outer n (U (n+1))
private def v1 (n : ℕ) := outer n (.unit .nil (.mark (D n) (.copy .nil (U n))))
private def v2 (n : ℕ) := outer n (.unit .nil (.mark (D n) .nil))
private def v3 (n : ℕ) := outer n (.unit .nil (.req 0 (D n) .nil))
private def v4 (n : ℕ) := outer n (.unit .nil (.node (D n) .nil))
private def v5 (n : ℕ) := outer n (.unit (U n) (D n))
private def v6 (n : ℕ) := outer n (.unit (U n) .nil)
private def v7 (n : ℕ) := outer n (.req 0 (U n) (U n))
private def v8 (n : ℕ) := outer n (.req 0 (U n) (.unit .nil .nil))
private def v9 (n : ℕ) := outer n (.req 0 (U n) (.req 0 .nil .nil))
private def v10 (n : ℕ) := outer n (.req 0 (U n) (.node .nil .nil))
private def v11 (n : ℕ) := outer n (.req 0 (req n) .nil)
private def v12 (n : ℕ) := outer n (.node (req n) .nil)

attribute [local simp] Term.Ok pending_ok U root outer DotConeDialogue.wrap DotConeForest.Top


def manyHeads (n m : ℕ) : Roots :=
  root (D (n+1)) (Term.rep (fun b => .copy b (req n)) (2^(m+1)) .nil)

theorem positive_pending_many (n : ℕ) (hn : 1≤n) (m : ℕ) :
    Reaches (BOGainLimit.compact (n+2)) (manyHeads n m).rows := by
  have A0 : Reaches (BOGainLimit.compact (n+2)) (v0 n).rows := by
    rw [←DotConeForest.compactRoot_rows]
    exact move (DotConeForest.compactRoot_ok _) (.node (.node (.unit (.donors n))))
  have A1 : Reaches (BOGainLimit.compact (n+2)) (v1 n).rows := by
    apply A0.trans
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    exact move (by simp [v0]) (innerM (.unit (.donors k)))
  have A2 : Reaches (BOGainLimit.compact (n+2)) (v2 n).rows :=
    reach_prefix A1 ((((Tail.nil _).mark _).unit _).copy _ |>.mark _ |>.unit _ |>.node _ |>.node _)
  have A3 : Reaches (BOGainLimit.compact (n+2)) (v3 n).rows :=
    A2.trans (move (by simp [v2]) (innerM (.unit (Term.Move.mark0 (gs:=[F0]) (F:=F1)))))
  have A4 : Reaches (BOGainLimit.compact (n+2)) (v4 n).rows := by
    apply A3.trans
    apply move (by simp [v3])
    apply innerM
    apply Term.Move.unit
    have e := Term.Move.reqLeaf (fs:=[F0,F1]) (c:=0) (own:=some 0) (i:=D n) (by decide)
    exact e
  have A5 : Reaches (BOGainLimit.compact (n+2)) (v5 n).rows := by
    apply A4.trans
    exact call (innerL (.unitLeaf .nil (D n))) (by simp) 0
  have A6 : Reaches (BOGainLimit.compact (n+2)) (v6 n).rows :=
    reach_prefix A5 (((Tail.nil _).unit _).copy _ |>.mark _ |>.unit _ |>.node _ |>.node _)
  have A7 : Reaches (BOGainLimit.compact (n+2)) (v7 n).rows :=
    A6.trans (move (by simp [v6]) (innerM .unit0))
  have A8 : Reaches (BOGainLimit.compact (n+2)) (v8 n).rows :=
    reach_prefix A7 ((((Tail.nil _).unit _).req _ _).copy _ |>.mark _ |>.unit _ |>.node _ |>.node _)
  have A9 : Reaches (BOGainLimit.compact (n+2)) (v9 n).rows :=
    A8.trans (move (by simp [v8]) (innerM (.req .unit0)))
  have A10 : Reaches (BOGainLimit.compact (n+2)) (v10 n).rows :=
    A9.trans (move (by simp [v9]) (innerM (.req (Term.Move.reqLeaf (fs:=[F0]) (c:=0) (by decide)))))
  have A11 : Reaches (BOGainLimit.compact (n+2)) (v11 n).rows := by
    apply A10.trans
    exact call (innerL (.reqLeaf 0 (U n) .nil)) (by simp) 0
  have A12 : Reaches (BOGainLimit.compact (n+2)) (v12 n).rows :=
    A11.trans (move (by simp [v11,req]) (innerM (Term.Move.reqLeaf (fs:=[F0]) (c:=0) (by decide))))
  exact A12.trans (call (rootL (.copyLeaf .nil (req n))) (by simp) m)

theorem positive_pending_destination (n : ℕ) (hn : 1≤n) :
    Reaches (BOGainLimit.compact (n+2)) (destination n).rows :=
  positive_pending_many n hn 0

#print axioms positive_pending_many

#print axioms positive_pending_destination

end LogicUnity.CrossRepo.DotConePositiveDonor
