import LogicUnity.Lanes.AstraA3.TwoMarkers
import LogicUnity.TrackA.BridgeGadget

/-! Transfinite continuation of the finite bases in the two-arc bridge. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

/-- The base at a limit enumerates the common fixed points of all earlier bases. -/
noncomputable def level (a : O) : Op :=
  Ordinal.limitRecOn a (scale 0) (fun _ f => diagonal f)
    (fun l _ ih => derivFamily fun j : Set.Iio l => ih j.1 j.2)

theorem level_zero : level 0 = scale 0 := by unfold level; rw [limitRecOn_zero]
theorem level_succ (a : O) : level (a+1) = diagonal (level a) := by
  unfold level; rw [limitRecOn_add_one]
theorem level_limit {l : O} (hl : IsSuccLimit l) :
    level l = derivFamily (fun j : Set.Iio l => level j.1) := by
  unfold level; rw [limitRecOn_limit _ _ _ _ hl]

theorem level_nat (n : ℕ) : level n = scale n := by
  induction n with
  | zero => exact level_zero
  | succ n ih => rw [Nat.cast_succ,level_succ,ih]; rfl

theorem level_properties (a : O) : IsNormal (level a) ∧ 0 < level a 0 := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [level_zero]; exact ⟨(calibrates 0).normal,(calibrates 0).positive⟩
  | add_one a ih =>
    rw [level_succ]
    exact ⟨isNormal_veblenWith_zero ih.1 ih.2,veblenWith_pos ih.1 ih.2⟩
  | limit l hl ih =>
    rw [level_limit hl]
    refine ⟨isNormal_derivFamily _,pos_iff_ne_zero.2 ?_⟩
    intro e
    have fix := (mem_range_derivFamily (fun j : Set.Iio l => (ih j.1 j.2).1)).1
      (show (0 : O) ∈ Set.range (derivFamily (fun j : Set.Iio l => level j.1)) from ⟨0,e⟩)
      ⟨0,pos_iff_ne_zero.2 hl.ne_bot⟩
    exact ((calibrates 0).positive.ne' (level_zero ▸ fix))

theorem range_level_limit {l z : O} (hl : IsSuccLimit l) :
    z ∈ Set.range (level l) ↔ ∀ j < l, level j z = z := by
  rw [level_limit hl,mem_range_derivFamily (fun j : Set.Iio l => (level_properties j.1).1)]
  exact Subtype.forall

/-- A fixed point of a higher base is fixed by every earlier base. -/
theorem fixed_down {a z : O} (hz : level a z = z) : ∀ j ≤ a, level j z = z := by
  induction a using Ordinal.limitRecOn with
  | zero => intro j hj; simpa only [le_zero_iff.1 hj] using hz
  | add_one a ih =>
    intro j hj
    rcases hj.lt_or_eq with hlt | rfl
    · have hp := level_properties a
      have pos : 0 < z := ((level_properties (a+1)).2.trans_le
        ((level_properties (a+1)).1.monotone zero_le)).trans_eq hz
      have h := veblenWith_veblenWith_of_lt hp.1 pos (0 : O)
      rw [veblenWith_zero] at h
      change level a (diagonal (level a) z) = diagonal (level a) z at h
      rw [level_succ] at hz
      rw [hz] at h
      exact ih h j (Order.lt_add_one_iff.1 hlt)
    · exact hz
  | limit l hl _ =>
    intro j hj
    rcases hj.lt_or_eq with h | rfl
    · exact (range_level_limit hl).1 ⟨z,hz⟩ j h
    · exact hz

theorem level_epsilon {a z : O} (hz : level a z = z) : ω^z = z := by
  have h := fixed_down hz 0 zero_le
  rwa [level_zero] at h

def NextRange (f g : Op) : Prop :=
  ∀ s, IsLeast {z : O | s < z ∧ z ∈ Set.range f} (g s)

theorem range_step {f g : Op} (hf : IsNormal f) (hg : NextRange f g) (b : O) :
    g (f b) = f (b+1) := by
  apply (hg _).unique
  refine ⟨⟨hf.strictMono (lt_add_one _),⟨_,rfl⟩⟩,?_⟩
  rintro z ⟨hz,⟨i,rfl⟩⟩
  exact hf.monotone (Order.add_one_le_of_lt (hf.strictMono.lt_iff_lt.1 hz))

/-- At a limit index the immediate action steps in the range of f. One ordinary
marker converts that action to a calibrated base for the relative Veblen theorem. -/
theorem calibrate_next {f g : Op} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω^z = z) (hg : NextRange f g) : Calibrates f (Delta g) := by
  have exp : Exp g := fun s => (hg s).1.1
  have expD : Exp (Delta g) := fun s => lt_Hier exp _ _
  have form (s : O) : ∃ b, b ≤ s+1 ∧ Delta g s = f (b + ω^(ω^s)) := by
    obtain ⟨b,hb⟩ := (hg s).1.2
    have le : g s ≤ f (s+1) := (hg s).2
      ⟨(lt_add_one s).trans_le hf.strictMono.le_apply,⟨_,rfl⟩⟩
    refine ⟨b,hf.strictMono.le_iff_le.1 (hb.trans_le le),?_⟩
    change Hier g (ω^s) s = _
    rw [← Hier_absorb exp _ (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) s,← hb]
    exact Hier_closed g hf (range_step hf hg) _ _
  refine ⟨hf,hp,he,expD,fun s => ?_⟩
  have H := Relative.lfp_of_bounds (f := f) hf (o := 0) expD
    (fun x _ => ?_) (fun z hz x hx => ?_) s
  · simpa only [veblenWith_zero] using H
  · rw [veblenWith_zero]
    obtain ⟨b,_,e⟩ := form x
    rw [e]
    exact hf.monotone (((right_le_opow x one_lt_omega0).trans
      (right_le_opow _ one_lt_omega0)).trans le_add_self)
  · rw [veblenWith_zero] at hz
    have eps := he z hz
    have pw {y : O} (hy : y < z) : ω^y < z :=
      ((isNormal_opow one_lt_omega0).strictMono hy).trans_eq eps
    have h1 : 1 < z := by simpa using pw (zero_le.trans_lt hx)
    have princ : IsPrincipal (· + ·) z := by rw [← eps]; exact isPrincipal_add_omega0_opow _
    obtain ⟨b,hb,e⟩ := form x
    rw [e]
    exact (hf.strictMono (princ (hb.trans_lt (princ hx h1)) (pw (pw hx)))).trans_eq hz

theorem push_delta {g : Op} (hg : Exp g) : push (Delta g) = push g := by
  funext s
  unfold push
  rw [← MH_one g,MH_add hg]
  congr 2
  have hl := isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos s omega0_pos).ne'
  exact one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)

/-- A finite ordinary-marker tail with its closing unit leaf over any calibrated base. -/
theorem calibrated_tail {f g : Op} (c : Calibrates f g) (n : ℕ) :
    ω^ω^(Hier (MH g n) 1 0) = veblenWith f (1+(n : O)) 0 := by
  have hn : ¬ IsSuccLimit (n : O) :=
    fun h => (natCast_lt_omega0 n).not_ge (omega0_le_of_isSuccLimit h)
  have H := least_point c.normal c.positive (one_add_ne_zero _)
    ((Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).1 hn 0)
  have ho : (0 : O) < 1+(n : O) := pos_iff_ne_zero.2 (one_add_ne_zero _)
  have fix := veblenWith_veblenWith_of_lt c.normal ho (0 : O)
  rw [veblenWith_zero] at fix
  rw [H,c.epsilon _ fix,c.epsilon _ fix]

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.fixed_down
#print axioms LogicUnity.Lanes.AstraA5.calibrate_next
#print axioms LogicUnity.Lanes.AstraA5.push_delta

#print axioms LogicUnity.Lanes.AstraA5.calibrated_tail
