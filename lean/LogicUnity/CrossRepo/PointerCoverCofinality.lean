import LogicUnity.CrossRepo.PointerCoverCeiling

/-!
# A cofinal sequence of legal diagrams at every supported base
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}

namespace Diagram

def rise (p : Diagram) : Diagram := .move p p 0 Fin.elim0 []
def spine (n : ℕ) := rise^[n] seed
def atRank (F : K → K) (n : ℕ) := rank F (spine n)

theorem spine_zero : spine 0 = seed := rfl
theorem spine_next (n : ℕ) : spine (n+1) = rise (spine n) := Function.iterate_succ_apply' _ _ _
theorem spine_legal (n : ℕ) : (spine n).legal := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [spine_next,rise,legal]
    exact ⟨ih,ih,fun i => Fin.elim0 i,by simp [lower,Allowed]⟩

theorem rise_eq (g : Jumps T F) {p : Diagram} (v : p.legal) :
    rank F p.rise = sectionAfter F (rank F p) (rank F p) 0 :=
  move_eq (p:=p) (kids:=Fin.elim0) (exact g p v) (fun i => Fin.elim0 i) []

theorem step_mem (g : Jumps T F) (n : ℕ) :
    atRank F n < atRank F (n+1) ∧
      atRank F (n+1) ∈ Set.range (level (atRank F n) F (atRank F n)) := by
  rw [atRank,atRank,spine_next,rise_eq g (spine_legal n)]
  exact (section_tail g.normal g.eps _ _ _).mp ⟨0,rfl⟩

theorem strict (g : Jumps T F) : StrictMono (atRank F) :=
  strictMono_nat_of_lt_succ fun n => (step_mem g n).1

theorem fixes (g : Jumps T F) {H : K → K} (u : Order.IsNormal H) (j : ℕ)
    (e : ∀ i ≥ j, H (atRank F (i+1)) = atRank F (i+1)) :
    H (⨆ n, atRank F n) = ⨆ n, atRank F n := by
  refine le_antisymm ?_ u.strictMono.le_apply
  rw [u.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro i
  have h : i ≤ max i j + 1 := by omega
  exact (u.monotone ((strict g).monotone h)).trans
    ((e _ (le_max_right i j)).trans_le (Ordinal.le_iSup _ _))

theorem sup_mem (g : Jumps T F) : (⨆ n, atRank F n) ∈ Set.range (largeOn F) := by
  apply (large_mem g.normal g.eps).mpr
  have later (i : ℕ) : FixAll (atRank F i) F (atRank F (i+1)) := by
    have p : 0 < atRank F i := (exact g _ (spine_legal i)).block.positive
    have h := sec_fix _ g.normal (g.eps.pos 0) p (step_mem g i).2
    rwa [sec_zero_coef] at h
  refine ⟨fixes g g.normal 0 (fun i _ => (later i).1),?_⟩
  intro q u
  obtain ⟨j,k⟩ := Ordinal.lt_iSup_iff.mp u
  exact fixes g (TransfiniteVeblenCodeSem.diag_normal q g.normal (g.eps.pos 0)) j
    (fun i b => (later i).2 _ (k.trans_le ((strict g).monotone b)))

theorem sup_eq (g : Jumps T F) : (⨆ n, atRank F n) = ceilingAt F := by
  refine le_antisymm (Ordinal.iSup_le fun n => (bound g (spine n)).le) ?_
  have p : coreBound < atRank F 1 := (step_mem g 0).1
  exact (ceiling_spec g).2 ⟨p.trans_le (Ordinal.le_iSup _ _),sup_mem g⟩

theorem cofinal (g : Jumps T F) (x : K) :
    x < ceilingAt F ↔ ∃ p : Diagram, p.legal ∧ x < rank F p := by
  refine ⟨fun h => ?_,fun ⟨p,_,e⟩ => e.trans (bound g p)⟩
  rw [←sup_eq g,Ordinal.lt_iSup_iff] at h
  obtain ⟨n,l⟩ := h
  exact ⟨_,spine_legal n,l⟩

theorem large : (⨆ n, atRank (fun x => ε_ x) n) = largeHeight :=
  sup_eq epsilon_jump

end Diagram

#print axioms Diagram.sup_eq
#print axioms Diagram.cofinal
#print axioms Diagram.large

end
end LogicUnity.CrossRepo.PointerCover.Stack
