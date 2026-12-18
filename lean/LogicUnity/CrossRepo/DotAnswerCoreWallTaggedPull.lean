import LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag

/-! Unlike finite cardinality, this pullback retains the presence of a
limit κ-multiple: an isolated successor multiple cannot answer its row-one
test. The reflected earlier band must have the same ω-tail width. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnRowKComponents
open RnCarlson2016BasicLemmasDeferred (rows2_imp_rel2Down)
open RnSerialCalibration (rows2_rows1 rows_le)

theorem tagged_width_pull {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α)
    (n : ℕ) (hw : nuVal rows α ξ+kappaVal rows α*(ω+((n+1:ℕ):O))≤lh2 rows (nuVal rows α ξ)) :
    ∃ ζ<ξ, nuVal rows α ζ+kappaVal rows α*(ω+(n:O))≤lh2 rows (nuVal rows α ζ) := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  have k1 : 1<k := native_kappa_gt_one hR ha he
  have kp : 0<k := zero_lt_one.trans k1
  let o (i : ℕ) : O := v+k*(ω+(i:O))
  have om : StrictMono o := fun i j e =>
    grid_mono kp v ((add_lt_add_iff_left _).mpr (by exact_mod_cast e))
  let b := o (n+1)
  let w := o 0
  have wv : v<w := by simp [w,o]; exact mul_pos kp Ordinal.omega0_pos
  have wp : w+1<b := by
    have q : w+1 < o 1 := by
      simp only [w,o,Nat.cast_zero,Nat.cast_one,add_zero,mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).mpr k1
    exact q.trans_le (om.monotone (by omega))
  have vs := nuVal_mem_nuSet hR a1 ha ai hξ
  have vd : k∣v := vs.2.1
  have pd (i : ℕ) : k∣o i := dvd_add vd (dvd_mul_right _ _)
  have r (i : ℕ) (hi : i≤n+1) : rows 2 v (o i) :=
    (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr
      ⟨⟨le_self_add,(om.monotone hi).trans hw⟩,pd i⟩
  have vb : rows 2 v b := r _ le_rfl
  have tag : rows 1 w (w+1) := by
    have hw' : v+k*ω∈blockJ rows α ξ := ⟨le_self_add,by
      change v+k*ω≤lh2 rows v
      rw [← (show w=v+k*ω by simp [w,o])]
      exact ((om.monotone (Nat.zero_le _)).trans hw)⟩
    simpa [w,o] using first_limit_grid_tag hR ha he hξ hw'
  have kv : k<v := by
    by_contra g
    have e : v=k := vs.1.1.antisymm' (le_of_not_gt g)
    have h0 := (nuVal_le_nuVal_iff hR a1 ha ai hξ zero_le).mp
      (show nuVal rows α ξ≤nuVal rows α 0 by rw [nuVal_zero hR a1 ha ai]; exact e.le)
    have ez : ξ=0 := h0.antisymm zero_le
    subst ξ
    have b1 : v<b := wv.trans (lt_add_one w |>.trans wp)
    have hh : b≤lh2 rows (nuVal rows α 0) := hw
    rw [lh2_nuVal_zero hR a1 ha ai] at hh
    exact b1.not_ge (hh.trans_eq e.symm)
  let X : Finset O := {k}
  let Y : Finset O := insert v (insert (w+1) ((Finset.range (n+1)).image o))
  have ov {i : ℕ} (iN : i≤n) : o i∈Y := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (by omega))))
  have vv : v∈Y := Finset.mem_insert_self _ _
  have ww : w∈Y := ov (Nat.zero_le _)
  have wpY : w+1∈Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have yB : ∀ y∈Y,v≤y ∧ y<b := by
    intro y h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,wv.trans ((lt_add_one _).trans wp)⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨wv.le.trans le_self_add,wp⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨le_self_add,om (Finset.mem_range.mp hi)⟩
  obtain ⟨f,hf,fh,fs,side⟩ := (rows2_imp_rel2Down hR vb).2 X Y
    (by simpa [X] using kv) yB
  let u := f v
  have ku : k<u := fh k (by simp [X]) v vv
  have uv : u<v := fs v vv
  have ur : rows 1 u v := side v vv (rows2_rows1 hR vb)
  have ud : k∣u := dvd_of_rowOne_dvd hR a1 ha ai vd ur
  let root := rootK rows 2 u
  have ru : rows 2 root u := rootK_mem hR (by decide) (by decide) u
  have ru' := rows_le hR (by decide : 2≤2) ru
  have kr : k≤root := by
    by_contra no
    have lt : root<k := lt_of_not_ge no
    exact (kappaVal_spec hR ha).1 root lt
      ((laws hR).between (rows2_rows1 hR ru) lt.le ku.le)
  have rd : k∣root := dvd_of_rowOne_dvd hR a1 ha ai ud (rows2_rows1 hR ru)
  have rm : root∈NuSet rows α := ⟨⟨kr,ru'.trans (uv.le.trans vs.1.2)⟩,rd,
    rootK_minK hR (by decide) (by decide) u⟩
  obtain ⟨ζ,zμ,zeq⟩ := nuVal_surj hR a1 ha ai rm
  have zξ : ζ<ξ := (nuVal_lt_nuVal_iff hR a1 ha ai zμ hξ).mp (zeq.symm ▸ ru'.trans_lt uv)
  have imageRow (i : ℕ) (hi : i≤n) : rows 2 u (f (o i)) :=
    hf.1.2.2 _ (Finset.mem_union_right _ vv) _ (Finset.mem_union_right _ (ov hi)) (r _ (by omega))
  have imageDiv (i : ℕ) (hi : i≤n) : k∣f (o i) :=
    dvd_of_rowTwo_dvd hR a1 ha ai ud (imageRow i hi)
  have toRoot (i : ℕ) (hi : i≤n) : rows 2 root (f (o i)) := by
    have eq := rootK_eq_of_rowK hR (k:=2) (by decide) (fun j _ hj=>hj) (imageRow i hi)
    change rows 2 (rootK rows 2 u) _
    rw [eq]; exact rootK_mem hR (by decide) (by decide) _
  have wi : f w∈blockJ rows α ζ := by
    have h2 : rows 2 (nuVal rows α ζ) (f w) := zeq.symm ▸ toRoot 0 (Nat.zero_le n)
    exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai zμ).mp h2).1
  have fwgt : u<f w := hf.1.1 _ (Finset.mem_union_right _ vv) _ (Finset.mem_union_right _ ww) wv
  obtain ⟨q,e⟩ := on_grid kp rd (imageDiv 0 (Nat.zero_le n)) (ru'.trans fwgt.le)
  have qw : ω≤q := by
    by_contra hn
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hn)
    cases j with
    | zero =>
      simp at e
      exact (ru'.trans_lt fwgt).ne' e
    | succ j =>
      rw [Nat.cast_succ,←zeq] at e
      have bad := successor_grid_no_row1 hR ha he zμ j (e ▸ wi)
        (f (w+1)) (e ▸ hf.1.1 _ (Finset.mem_union_right _ ww) _
          (Finset.mem_union_right _ wpY) (lt_add_one _))
      have rr := hf.1.2.1 _ (Finset.mem_union_right _ ww) _ (Finset.mem_union_right _ wpY) tag
      exact bad (e ▸ rr)
  have wlow : root+k*ω ≤ f w := e ▸ (grid_mono kp root).monotone qw
  have pack : ∀ i≤n, f w+k*(i:O) ≤ f (o i) := by
    intro i
    induction i with
    | zero => intro _; simp [w]
    | succ i ih =>
      intro hi
      have step : f (o i) + k ≤ f (o (i+1)) := dvd_step kp
        (imageDiv i (by omega)) (imageDiv _ hi)
        (hf.1.1 _ (Finset.mem_union_right _ (ov (by omega))) _
          (Finset.mem_union_right _ (ov hi)) (om (Nat.lt_succ_self _)))
      rw [Nat.cast_succ,mul_add_one,←add_assoc]
      exact (add_le_add_left (ih (by omega)) _).trans step
  have low : root+k*(ω+(n:O)) ≤ f (o n) := by
    rw [mul_add,←add_assoc]
    exact (add_le_add_left wlow _).trans (pack n le_rfl)
  have up := (isLhK_two_lh2_of_mem_compI hR ha rm.1).2 _ (toRoot n le_rfl)
  rw [←zeq] at low up
  exact ⟨ζ,zξ,low.trans up⟩

#print axioms tagged_width_pull
end LogicUnity.CrossRepo.DotAnswerCoreWall
