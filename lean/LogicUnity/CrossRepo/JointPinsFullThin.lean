import LogicUnity.CrossRepo.JointPinsFullStrict

/-!
# Thinning the nonseed points of an arbitrary increasing sequence

Every large ground set admits a strictly increasing choice into it.
Apply that choice on representatives except at the actual seeds.
All strict relations survive and the procedure commutes with all
reindexings, almost everywhere for each finite comparison.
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


theorem select (M : NormalMeasure Ω) (d : D ∈ M.U) (x : Ω) (w : ∀ y, y < x → Ω) :
    ∃ z ∈ D, x < z ∧ ∀ y, ∀ h : y < x, w y h < z := by
  classical
  let F (y : Ω) := if h : y < x then Set.Ioi (w y h) else Set.univ
  have m (y) : F y ∈ M.U := by
    unfold F
    split
    · exact M.tail _
    exact Filter.univ_mem
  obtain ⟨z,l,b,u⟩ := M.U.nonempty_of_mem (M.U.inter_mem d (M.U.inter_mem (M.tail x)
    (M.diag F m)))
  refine ⟨z,l,b,fun y h => ?_⟩
  simpa only [F,dif_pos h,Set.mem_Ioi] using u y (h.trans b)

theorem thin (M : NormalMeasure Ω) (d : D ∈ M.U) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ x, g x ∈ D := by
  let W : WellFounded ((· < ·) : Ω → Ω → Prop) := wellFounded_lt
  let G (x : Ω) (w : ∀ y, y < x → Ω) := (select M d x w).choose
  let g := W.fix G
  have e (x) : g x = G x (fun y _ => g y) := W.fix_eq G x
  refine ⟨g,fun a b l => ?_,fun x => ?_⟩
  · rw [e b]
    exact (select M d b (fun y _ => g y)).choose_spec.2.2 _ l
  rw [e x]
  exact (select M d x (fun y _ => g y)).choose_spec.1

theorem ae_coord (d : D ∈ M.U) (i : ℕ) : AE M {t | val (s i) t ∈ D} := by
  apply (val_seed i).inter (T':={t | t i ∈ D}) ?_ |>.mono
  · rintro t ⟨u,w⟩
    change val (s i) t ∈ D
    rw [show val (s i) t = t i from u]
    exact w
  refine ⟨i+1,prodMem_mono M ?_ (prodMem_all_mem d _)⟩
  intro a w t h
  change t i ∈ D
  rw [h ⟨i,Nat.lt_succ_self i⟩]
  exact w _

theorem seed_iff (a : StrictMono q) (x : I) :
    shift M q a x ∈ Set.range s ↔ x ∈ Set.range s := by
  constructor
  · rintro ⟨i,l⟩
    have r : s i ∈ Set.range (shift M q a) := ⟨x,l.symm⟩
    obtain ⟨k,rfl⟩ := (range_iff a _).mp r i (by simp [slots_seed])
    exact ⟨k,(shift_strictMono M _ a).injective ((shift_seed M q a k).trans l)⟩
  rintro ⟨i,rfl⟩
  exact ⟨q i,(shift_seed _ _ _ _).symm⟩

open Classical in
noncomputable def read (g : Ω → Ω) (x : I) (t : ℕ → Ω) :=
  if x ∈ Set.range s then val x t else g (val x t)

@[simp] theorem read_seed (g : Ω → Ω) (i : ℕ) (t : ℕ → Ω) :
    read g (s i) t = val (s i) t := by simp [read]

theorem reindex (g : Ω → Ω) (a : StrictMono q) (x : I) :
    AE M {t | read g (shift M q a x) t = read g x (t ∘ q)} := by
  apply (val_shift a x).mono
  intro t l
  rw [Set.mem_setOf_eq,read,read,show val (shift M q a x) t = _ from l]
  split_ifs with u v w <;> first | rfl | exact (v ((seed_iff a x).mp u)).elim | exact (u ((seed_iff a x).mpr w)).elim

theorem bounded (u : StrictMono g) (x : I) (t : ℕ → Ω) :
    val x t ≤ read g x t ∧ read g x t ≤ g (val x t) := by
  unfold read
  split
  · exact ⟨le_rfl,u.le_apply⟩
  exact ⟨u.le_apply,le_rfl⟩

theorem ordered (u : StrictMono g) (l : x < y) :
    AE M {t | read g x t < read g y t} := by
  by_cases h : y ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    have c : {b | Blocks.ClosedAt g b} ∈ M.U := M.diag (fun a => Set.Ioi (g a)) (fun _ => M.tail _)
    refine (((lt_iff_ae _ _).mp l).inter (ae_coord c i)).mono ?_
    rintro t ⟨b,r⟩
    rw [Set.mem_setOf_eq,read_seed]
    exact (bounded u x t).2.trans_lt (r _ b)
  refine ((lt_iff_ae _ _).mp l).mono ?_
  intro t m
  exact (bounded u x t).2.trans_lt ((u m).trans_eq (if_neg h).symm)

end Thin

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.thin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.ae_coord
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.seed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.ordered
