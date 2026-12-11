import LogicUnity.Lanes.AstraA6.OwnerEscapeWidthWords

/-! A rank-existence induction over the literal width word. This
removes the finite window choices once the empty-template return
problem is supplied; it does not assume that problem is solved. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

noncomputable def widthMeasure : List ℕ → O
  | []=>0
  | w::ws=>ω^(w:O)+widthMeasure ws

theorem widthMeasure_append (u v : List ℕ) :
    widthMeasure (u++v)=widthMeasure u+widthMeasure v := by
  induction u with
  | nil=>simp [widthMeasure]
  | cons w ws ih=>simp [widthMeasure,ih,add_assoc]

theorem widthMeasure_lt_pure {r : ℕ} (u : List ℕ) (lt : ∀ w∈u, w<r) :
    widthMeasure u<(ω : O)^(r:O) := by
  induction u with
  | nil=>exact opow_pos _ omega0_pos
  | cons w ws ih=>
    have wl := lt w List.mem_cons_self
    have mw : (ω : O)^(w:O)<ω^(r:O) :=
      (isNormal_opow one_lt_omega0).strictMono (by exact_mod_cast wl)
    exact isPrincipal_add_omega0_opow _
      mw (ih (fun w h=>lt w (List.mem_cons_of_mem _ h)))

theorem widthMeasure_replace_lt (u v : List ℕ) {r : ℕ} (lt : ∀ w∈v, w<r) :
    widthMeasure (u++v)<widthMeasure (u++[r]) := by
  rw [widthMeasure_append,widthMeasure_append]
  simp only [widthMeasure,add_zero]
  exact (isNormal_add_right _).strictMono (widthMeasure_lt_pure v lt)

private theorem widthWord_last_zero (u : List ℕ) :
    widthWord 1 (u++[0])=widthWord 1 u++[none] := by
  rw [widthWord_append]
  simp [widthWord,windowTemplate]

private theorem widthWord_last_six (u : List ℕ) (r : ℕ) :
    widthWord 1 (u++[r+1]) =
      (widthWord 1 u++windowTemplate (1+(widthWord 1 u).length) r)++
        [some (1+(widthWord 1 u).length)] := by
  rw [widthWord_append]
  simp only [widthWord,List.append_nil,windowTemplate,List.replicate_succ',←List.cons_append,List.append_assoc]

/-- Exact finite-width reduction: if arbitrary empty-template
exits at this parent depth have ranks, all width-template sites do.
The only well-founded measure used here is the actual width word. -/
theorem rank_of_empty_template_sites {d n : ℕ}
    (empty : ∀ s : EscapeSite d n, ∃ α, HasRankRaw (s.pattern []) α)
    (s : EscapeSite d n) (u : List ℕ) :
    ∃ α, HasRankRaw (s.pattern (widthWord 1 u)) α := by
  have go : ∀ a : O, ∀ u, widthMeasure u=a → ∀ s : EscapeSite d n,
      ∃ α, HasRankRaw (s.pattern (widthWord 1 u)) α := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro u e s
      rcases u.eq_nil_or_concat with rfl|⟨v,w,rfl⟩
      · exact empty s
      · simp only [List.concat_eq_append] at e ⊢
        cases w with
        | zero=>
          rw [widthWord_last_zero]
          have fit := widthWord_fit (by decide : 0<(1:ℕ)) (v++[0])
          rw [widthWord_last_zero] at fit
          have lt : widthMeasure v<a := by
            have H := widthMeasure_replace_lt v [] (r:=0) (by simp)
            rwa [List.append_nil,e] at H
          have child (m : ℕ) : ∃ α, HasRankRaw ((s.after (widthWord 1 v) (2^(m+1)-1)).pattern (widthWord 1 v)) α :=
            ih (widthMeasure v) lt v rfl _
          choose f ranks using child
          exact ⟨_,(s.strip_five_rank fit).mpr ⟨f,ranks,rfl⟩⟩
        | succ w=>
          let t := widthWord 1 v
          let p := 1+t.length
          let u := t++windowTemplate p w
          have eq : widthWord 1 (v++[w+1])=u++[some p] := widthWord_last_six v w
          rw [eq]
          have fit := widthWord_fit (by decide : 0<(1:ℕ)) (v++[w+1])
          rw [eq] at fit
          have child (m : ℕ) : ∃ α, HasRankRaw ((s.afterSix u p (six_fit_p fit).2 (2^(m+1)-1)).sixTerminal u p) α := by
            let s' := s.afterSix u p (six_fit_p fit).2 (2^(m+1)-1)
            change ∃ α, HasRankRaw (s'.sixTerminal (t++windowTemplate (1+t.length) w) (1+t.length)) α
            rw [s'.sixTerminal_is_active]
            apply ((RelativeActive.ofSite s' t).rank_exists_window w).mpr
            intro path
            rw [RelativeActive.boundary_ofSite]
            let v' := v++activeExitWidths w path
            have sm : widthMeasure v'<a := (widthMeasure_replace_lt v _
              (fun k hk=>(activeExitWidths_le w path k hk).trans_lt (Nat.lt_succ_self w))).trans_eq e
            have H := ih (widthMeasure v') sm v' rfl s'
            simpa only [v',widthWord_append,t] using H
          choose f ranks using child
          exact ⟨_,(s.strip_six_rank fit).mpr ⟨f,ranks,rfl⟩⟩
  exact go (widthMeasure u) u rfl s

theorem ranks_all_width_sites_iff_empty {d n : ℕ} :
    (∀ (s : EscapeSite d n) (u : List ℕ), ∃ α, HasRankRaw (s.pattern (widthWord 1 u)) α) ↔
    (∀ s : EscapeSite d n, ∃ α, HasRankRaw (s.pattern []) α) :=
  ⟨fun h s=>h s [],rank_of_empty_template_sites⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.ranks_all_width_sites_iff_empty
