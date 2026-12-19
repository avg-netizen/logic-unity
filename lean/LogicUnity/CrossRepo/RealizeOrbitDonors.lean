import LogicUnity.CrossRepo.RealizeOrbitCopy
import LogicUnity.CrossRepo.RawValidExpansion

/-! # Exact semantic criterion for the whole raw copy -/

namespace LogicUnity.CrossRepo.RealizeOrbitRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} {j : E.A}
  {xs pre : Row} {p q i l : ℕ} {a : E.A}

local notation "κ" => kappa E j
open RawBLPWellFormed RawOrderedCopy
variable (C : ComposeLaws E) (j : E.A) {n x z : ℕ} {P Q : Pat}
local notation "w" => eval C j (compile (xs,l))
local notation "b₀" => cutLo (xs,l)
local notation "b₁" => cutHi (xs,l)

theorem list_ok {X Y : Type} (f : X → Option Y) (s : List X) :
    (∃ ys, optMap f s = some ys) ↔ ∀ x ∈ s, ∃ y, f x = some y := by
  refine ⟨?_,optMap_total f⟩
  rintro ⟨ys,e⟩ x hx
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem hx
  have a := optMap_rel _ e
  exact ⟨_,a.get h (by rw [←a.length_eq];exact h)⟩

theorem donor {r : Row × ℕ} (h : RowAt n (xs,l)) (pos : 0 < b₀)
    (bd : ∀ i ∈ r.1, i ≤ b₁) :
    (∃ t, remap (xs,l) r = some t) ↔ ∀ i ∈ r.1, i < b₀ → Hit E j w i := by
  have guard : ¬(xs.length < l+2 ∨ fromEnd xs (l+2) = 0) :=
    not_or.mpr ⟨h.step_fits.not_gt,Nat.ne_of_gt pos⟩
  have raw : (∃ t, remap (xs,l) r = some t) ↔ ∃ t, ap r.1 xs l = some t := by
    change (∃ t, (ap r.1 xs l).map (fun y => (y,r.2)) = some t) ↔ _
    cases ap r.1 xs l <;> simp
  rw [raw,ap,if_neg guard,list_ok]
  constructor
  · intro e i hi b
    exact ((read_iff C j h).mp (e i hi)).2.resolve_right fun t => b.not_gt t.1
  intro a i hi
  have d := bd i hi
  apply (read_iff C j h).mpr
  refine ⟨d,?_⟩
  rcases lt_trichotomy i b₀ with b|rfl|b
  · exact .inl (a i hi b)
  · exact .inl ⟨_,(addresses C j h).1.symm⟩
  rcases d.eq_or_lt with e|t
  · subst i
    exact .inl ⟨_,(addresses C j h).2.symm⟩
  exact .inr ⟨b,t⟩

def Permits (E : EmbeddingAlgebra α) (C : ComposeLaws E) (j : E.A) (P : Pat) (r : Row × ℕ) :=
  0 < cutLo r ∧ ∀ u ∈ spanRows P r, ∀ i ∈ u.1, i < cutLo r → Hit E j (eval C j (compile r)) i

theorem last_row (v : Valid P) {r : Row × ℕ} (e : P.getLast? = some r) : RowAt P.length r := by
  have size := v.base_len
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at e
  have tag := v.rows (P.length-1) (by omega)
  rw [Option.some.inj e,show P.length-1+1=P.length by omega] at tag
  exact tag

theorem copy_iff (v : Valid P) (size : 2 < P.length) (e : P.getLast? = some (xs,l)) :
    (∃ Q, Raw.copied P = some Q) ↔ Permits E C j P (xs,l) := by
  have tag := last_row v e
  have fit : l+2 ≤ xs.length := tag.step_fits
  rw [Raw.copied,if_neg size.ne',e]
  change (∃ Q, (if xs.length < l+2 ∨ b₀ < 1 then none else
    (optMap (remap (xs,l)) (spanRows P (xs,l))).map (P.dropLast ++ ·)) = some Q) ↔ _
  by_cases pos : 0 < b₀
  · rw [if_neg (by omega : ¬(xs.length < l+2 ∨ b₀ < 1))]
    have raw : (∃ Q, (optMap (remap (xs,l)) (spanRows P (xs,l))).map (P.dropLast ++ ·) = some Q) ↔
        ∃ Q, optMap (remap (xs,l)) (spanRows P (xs,l)) = some Q := by
      cases optMap _ _ <;> simp
    rw [raw,list_ok,Permits,and_iff_right pos]
    refine forall_congr' fun u => forall_congr' fun hu => donor C j tag pos ?_
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hu
    obtain ⟨a,t⟩ := span_get k hk
    rw [t]
    rw [span_length pos (cuts tag).2] at hk
    intro i hi
    exact ((v.rows _ a).entry_le hi).trans (by omega)
  · rw [if_pos (Or.inr (by omega : b₀ < 1)),Permits]
    simp [pos]

theorem deletion_iff (v : Valid P) (size : 2 < P.length) (e : P.getLast? = some (xs,l)) :
    Raw.case P = .del ↔ ¬ Permits E C j P (xs,l) := by
  rw [←copy_iff C j v size e,Raw.case,if_neg size.ne']
  have o : kind P ≠ .del := by
    rw [kind,if_neg size.ne',e]
    dsimp
    split_ifs <;> decide
  cases Raw.copied P <;> simp [o]


end LogicUnity.CrossRepo.RealizeOrbitRows

#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.donor
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.copy_iff
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.deletion_iff
