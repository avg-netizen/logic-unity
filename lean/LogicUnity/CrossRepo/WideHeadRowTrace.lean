import LogicUnity.CrossRepo.WideNativeHeadCapsule

/-! A literal first row carries either the native
three-name head, or a certified earlier first history.
This trace transfers to each occurrence of its row. -/
namespace LogicUnity.CrossRepo.WideHeadRowTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativeLeadOrigin (unique_one)
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

inductive RowTrace (P : Pat) : ℕ→ℕ→ℕ→Prop
  | native : RowTrace P 0 1 0
  | history {s t d : ℕ} : FirstHistory P s t d → RowTrace P s t (d+1)

theorem RowTrace.extend {P Q : Pat} {s t d : ℕ} (R : RowTrace P s t d) (keep : P<+:Q) :
    RowTrace Q s t d := by
  cases R with
  | native => exact .native
  | history h => exact .history (h.extend keep)

theorem heads_eq {s t S T a c : ℕ} (h : firstRow s t a c=firstRow S T a c) :
    s=S ∧ t=T := by
  simp only [firstRow,X_head,Prod.mk.injEq,List.cons.injEq,and_true,true_and] at h
  exact ⟨h.1,h.2.1⟩

theorem row_trace {P : Pat} {a c s t d : ℕ} (H : FirstHistory P a c d)
    (source : (⟨c,[firstRow s t a c]⟩ : Slice).Present P) : RowTrace P s t d := by
  cases H with
  | native lo uv read =>
    have old : (⟨c,[firstRow 0 1 a c]⟩ : Slice).Present P := read
    obtain ⟨rfl,rfl⟩ := heads_eq (unique_one source old)
    exact .native
  | shifted prior lo uv read =>
    obtain ⟨rfl,rfl⟩ := heads_eq (unique_one source read)
    exact .history prior

theorem RowTrace.row_history {P : Pat} {s t d : ℕ} (R : RowTrace P s t d)
    {a c : ℕ} (lo : t+2<a) (uv : a<c) (source : (⟨c,[firstRow s t a c]⟩ : Slice).Present P) :
    FirstHistory P a c d := by
  cases R with
  | native => exact .native lo uv source
  | history h => exact .shifted h lo uv source

theorem RowTrace.peel {P : Pat} {s t d : ℕ} (R : RowTrace P s t d)
    (a c : ℕ) (ap : 0<a) (st : Stable P) (baseP : base<+:P) :
    Replay d (P++[firstRow s t a c]) (P++[nodeRow a c]) := by
  cases R with
  | native => simpa [firstRow,X_head,nodeRow,ap.ne'] using Replay.done (P++[nodeRow a c])
  | history h =>
    have size : P.length≠1 := by have e : 2≤P.length := baseP.length_le; omega
    exact h.first_return a c ap size st

end LogicUnity.CrossRepo.WideHeadRowTrace

#print axioms LogicUnity.CrossRepo.WideHeadRowTrace.RowTrace.peel
