import LogicUnity.CrossRepo.JointPinsFullThin

/-!
# Pulling back any small family of tests along the chosen sequence

Only the first lower bound and strict order of the sequence are
needed. The representatives may have arbitrary finite arities.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Thin
variable {D : Set Ω} {g : Ω → Ω} {e : ℕ → IterUlt M} {x y : IterUlt M}


theorem ae_first (n : ℕ) (T : ℕ → Set (ℕ → Ω)) (h : ∀ i < n, AE M (T i)) :
    AE M {t | ∀ i < n, t ∈ T i} := by
  simpa only [List.mem_range] using
    (AE.list (M:=M) (List.range n) T (fun i b => h _ (List.mem_range.mp b)))

theorem high (u : StrictMono g) (b : s 0 ≤ x) (z : Ω) :
    AE M {t | z < read g x t} := by
  have t : AE M {w | z < val (s 0) w} := ae_coord (M.tail z) 0
  rcases b.eq_or_lt with rfl|l
  · exact t.mono fun w h => lt_of_lt_of_le h (bounded u _ _).1
  exact (t.inter ((lt_iff_ae _ _).mp l)).mono fun w h =>
    (lt_trans h.1 h.2).trans_le (bounded u _ _).1

theorem lands (d : D ∈ M.U) (b : ∀ x, g x ∈ D) (x : I) :
    AE M {t | read g x t ∈ D} := by
  by_cases h : x ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    simpa only [read_seed] using (ae_coord d i)
  exact ae_of_forall fun t => by rw [Set.mem_setOf_eq,read,if_neg h];exact b _

noncomputable def fill (e : ℕ → I) (g : Ω → Ω) (t : ℕ → Ω) (i : ℕ) := read g (e i) t

theorem sorted (m : StrictMono e) (u : StrictMono g) (n : ℕ) :
    AE M {t | ∀ i j, i < j → j < n → fill e g t i < fill e g t j} := by
  have h := ae_first n (fun j => {t | ∀ i < j, read g (e i) t < read g (e j) t})
    (M:=M) (fun j _ => ae_first j (fun i => {t | read g (e i) t < read g (e j) t})
      (fun _ l => ordered u (m l)))
  exact h.mono fun _ w _ j l r => w j r _ l

theorem pull (m : StrictMono e) (o : s 0 ≤ e 0)
    {ι : Type v} (a : ι ↪ Ω) (T : ι → Set (ℕ → Ω)) (good : ∀ i, AE M (T i)) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ i, AE M {t | fill e g t ∈ T i} := by
  classical
  rcases isEmpty_or_nonempty ι with E|ne
  · exact ⟨id,strictMono_id,fun i => (E.false i).elim⟩
  choose H B N V using fun i => large_box (good i)
  let D := {x : Ω | ∀ b < x, x ∈ H (Function.invFun a b)}
  have d : D ∈ M.U := M.diag _ fun _ => B _
  obtain ⟨g,u,b⟩ := thin M d
  refine ⟨g,u,fun i => ?_⟩
  have w (j) : AE M {t | fill e g t j ∈ H i} := by
    apply ((lands d b (e j)).inter (high u (o.trans (m.monotone (Nat.zero_le j))) (a i))).mono
    rintro t ⟨l,r⟩
    simpa only [Set.mem_setOf_eq,fill,Function.leftInverse_invFun a.injective i] using l (a i) r
  have h := ae_first (N i) (fun j => {t | fill e g t j ∈ H i}) (fun j _ => w j)
  exact (h.inter (sorted m u (N i))).mono fun _ v => V i _ v.1 v.2

noncomputable def arity (e : ℕ → I) (n : ℕ) := (Finset.range n).sup (fun i => (rep (e i)).arity)

theorem supported (e : ℕ → I) (g : Ω → Ω) {t z : ℕ → Ω}
    (h : ∀ i < arity e n, t i = z i) : ∀ i < n, fill e g t i = fill e g z i := by
  intro i b
  have l : (rep (e i)).arity ≤ arity e n :=
    Finset.le_sup (f:=fun j => (rep (e j)).arity) (Finset.mem_range.mpr b)
  simp only [fill,read,val_congr (e i) (fun j k => h _ (k.trans_le l))]

end Thin

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.ae_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.lands
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.sorted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.supported
