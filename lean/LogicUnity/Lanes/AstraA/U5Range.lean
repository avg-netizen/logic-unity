import LogicUnity.Lanes.AstraA.U5Bound

/-! Exact U5 range. The constructor proofs below adapt the CNF assembly in MarkerRange
to the relative hierarchy above an arbitrary finite sequence of bare pending markers. -/
namespace LogicUnity.Lanes.AstraA.Range
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

section blocks

variable {α : Ordinal.{0}} (ih : ∀ e, e < α → ∃ x : U5, Wf5 x ∧ t5 x = e)

include ih

/-- Children with any value below `α`. -/
theorem kids_of : ∀ κ : Ordinal.{0}, κ < α → ∃ K : U5, Kids5 K ∧ t5 K = κ := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ihκ =>
    intro hκ
    rcases eq_or_ne κ 0 with h0 | h0
    · exact ⟨nil, Kids5.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp κ (pos_iff_ne_zero.2 h0)
    obtain ⟨K, hK, tK⟩ := ihκ ζ hζ (hζ.trans hκ)
    obtain ⟨X, hX, tX⟩ := ih c (exp_lt_of_decomp e hκ)
    refine ⟨child K X, Kids5.child hK hX, ?_⟩
    show t5 K + ω ^ t5 X = κ
    rw [tK, tX]; exact e.symm

/-- **Markers spell any count**: a limit forest whose operator is `MH (action n) i`. -/
theorem marker_forest (n : ℕ) : ∀ i : Ordinal.{0}, i < α → ∃ F : U5, WfF5 F ∧ op5 F = MH (action n) i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ihi =>
    intro hi
    rcases eq_or_ne i 0 with h0 | h0
    · exact ⟨markers n, wf_markers n, by rw [h0, MH_zero, op_markers]⟩
    obtain ⟨ζ, κ, e, hζ⟩ := right_decomp i (pos_iff_ne_zero.2 h0)
    obtain ⟨F, hF, oF⟩ := ihi ζ hζ (hζ.trans hi)
    obtain ⟨K, hK, tK⟩ := kids_of ih κ (exp_lt_of_decomp e hi)
    refine ⟨tr F K, WfF5.tr hF hK, ?_⟩
    show MH (op5 F) (ω ^ t5 K) = MH (action n) i
    rw [oF, tK, MH_add (calibrates n).expansive, ← e]

/-- Ordinary limit rows spell any index. -/
theorem roots_index {F : U5} (hF : WfF5 F) : ∀ d : Ordinal.{0}, d < α →
    ∃ F' : U5, WfF5 F' ∧ ∀ x, op5 F' x = Hier (op5 F) d x := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ihd =>
    intro hd
    rcases eq_or_ne d 0 with h0 | h0
    · exact ⟨F, hF, fun x => by rw [h0, Hier_zero]⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp d (pos_iff_ne_zero.2 h0)
    obtain ⟨F', hF', oF'⟩ := ihd ζ hζ (hζ.trans hd)
    obtain ⟨X, hX, tX⟩ := ih c (exp_lt_of_decomp e hd)
    refine ⟨child F' X, WfF5.root hF' hX, fun x => ?_⟩
    show Hier (op5 F') (ω ^ t5 X) x = Hier (op5 F) d x
    have e1 : op5 F' = Hier (op5 F) ζ := funext oF'
    rw [e1, tX, Hier_add (lt_op5 F) ζ _ x, ← e]

end blocks


private theorem relative_nf {α : O} (hlt : α < siblingOrdinal) (heps : ω ^ α = α) :
    ∃ (n : ℕ) (o γ : O), o ≠ 0 ∧ o < α ∧ γ < α ∧ veblenWith (scale n) o γ = α := by
  classical
  have missing : ∃ k : ℕ, scale k α ≠ α := by
    by_contra! hh
    exact (not_le_of_gt hlt) (sibling_least.2 hh)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find missing ≠ 0 by
    intro z
    have h := Nat.find_spec missing
    rw [z] at h
    exact h heps)
  have hnfix : scale n α = α := by
    by_contra h
    have := Nat.find_min' missing h
    omega
  have hn1 : scale (n+1) α ≠ α := by simpa only [hn] using Nat.find_spec missing
  have hf := (calibrates n).normal
  have big : α < veblenWith (scale n) α 0 := ((calibrates (n+1)).normal.strictMono.le_apply).lt_of_ne' hn1
  let S : Set O := {o | veblenWith (scale n) o α ≠ α}
  have mem : α ∈ S := (big.trans_le ((veblenWith_le_veblenWith_iff_right hf).2 zero_le)).ne'
  let o := sInf S
  have ho : o ∈ S := csInf_mem ⟨α,mem⟩
  have hneq : o ≠ 0 := by
    intro z
    have hh : veblenWith (scale n) o α ≠ α := ho
    rw [z,veblenWith_zero] at hh
    exact hh hnfix
  have hsmall (j : O) (hj : j < o) : veblenWith (scale n) j α = α :=
    not_not.1 (notMem_of_lt_csInf' hj : j ∉ S)
  obtain ⟨γ,hγ⟩ := (mem_range_veblenWith hf hneq).2 hsmall
  have h0 : o < α := by
    refine (csInf_le' mem).lt_of_ne ?_
    intro e
    change o = α at e
    have le := (veblenWith_le_veblenWith_iff_right hf (f := scale n) (o := o)).2 (zero_le (a := γ))
    rw [hγ,e] at le
    exact (not_le_of_gt big) le
  refine ⟨n,o,γ,hneq,h0,?_,hγ⟩
  apply (veblenWith_lt_veblenWith_iff_right hf (o := o)).1
  rw [hγ]
  exact (right_le_veblenWith hf o α).lt_of_ne' ho

private theorem g_zero {f h g : O → O} (hh : Calibrates f h) {o : O} (ho : o ≠ 0)
    (hg : ∀ t, IsLeast (Relative.Points f o t) (g t)) : g 0 = veblenWith f o 0 := by
  refine (hg 0).unique ⟨⟨veblenWith_pos hh.normal hh.positive,
    fun j hj => veblenWith_veblenWith_of_lt hh.normal hj 0⟩, ?_⟩
  rintro z ⟨_, hz⟩
  obtain ⟨a,rfl⟩ := (mem_range_veblenWith hh.normal ho).2 hz
  exact (veblenWith_le_veblenWith_iff_right hh.normal).2 zero_le

/-- **Every ordinal below `siblingOrdinal` is the value of a well-formed U5 item list.** -/
theorem wf_surjective : ∀ α : Ordinal.{0}, α < siblingOrdinal → ∃ x : U5, Wf5 x ∧ t5 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have ih' : ∀ e, e < α → ∃ x : U5, Wf5 x ∧ t5 x = e := fun e he => ih e he (he.trans hα)
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Wf5.nil, h0.symm ▸ rfl⟩
    have hpos : 0 < α := pos_iff_ne_zero.2 h0
    by_cases hfix : ω ^ α = α
    · -- an ε-number: Veblen normal form φ(o, γ) with o, γ < α
      obtain ⟨n,o,γ,ho0,hoα,hγ,hv⟩ := relative_nf hα hfix
      have hf := (calibrates n).normal
      have main := Relative.relative_main hf (calibrates n).expansive (calibrates n).epsilon
        (calibrates n).nextFixed
      have hprin : IsPrincipal (· + ·) α := by
        rw [← hfix]; exact isPrincipal_add_omega0_opow α
      have h1α : (1 : Ordinal.{0}) < α := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        rwa [opow_zero, hfix] at this
      -- the step `g` of level `o`, and limit forests for all its hierarchies
      obtain ⟨g, hg, hfam⟩ : ∃ g : Ordinal.{0} → Ordinal.{0}, (∀ t, IsLeast (Relative.Points (scale n) o t) (g t)) ∧
          ∀ c, c < α → ∃ F' : U5, WfF5 F' ∧ ∀ x, op5 F' x = Hier g c x := by
        by_cases hlim : IsSuccLimit o
        · obtain ⟨F, hF, oF⟩ := marker_forest ih' n o hoα
          refine ⟨MH (action n) o, fun t => ?_, fun c hc => ?_⟩
          · have h := (main o).2 hlim t
            rwa [one_add_of_omega0_le (omega0_le_of_isSuccLimit hlim)] at h
          · obtain ⟨F', hF', oF'⟩ := roots_index ih' hF c hc
            exact ⟨F', hF', fun x => by rw [oF' x, oF]⟩
        · obtain ⟨i, hi1, hio, hinl⟩ := pred_level ho0 hlim
          obtain ⟨F, hF, oF⟩ := marker_forest ih' n i (lt_of_le_of_lt hio hoα)
          refine ⟨fun t => Hier (MH (action n) i) 1 t, fun t => ?_, fun c hc => ?_⟩
          · have h := (main i).1 hinl t
            rwa [hi1] at h
          · obtain ⟨F', hF', oF'⟩ := roots_index ih' hF (1 + c) (hprin h1α hc)
            exact ⟨F', hF', fun x => by
              rw [oF' x, oF]; exact (Hier_add (lt_MH (calibrates n).expansive i) 1 c x).symm⟩
      rcases eq_or_ne γ 0 with g0 | g0
      · subst g0
        obtain ⟨F', hF', oF'⟩ := hfam 0 hpos
        refine ⟨unit nil F', Wf5.unit Wf5.nil hF', ?_⟩
        show op5 F' 0 = α
        rw [oF' 0, Hier_zero, g_zero (calibrates n) ho0 hg, hv]
      · obtain ⟨β, c, e, hβ⟩ := right_decomp γ (pos_iff_ne_zero.2 g0)
        have hx0 : veblenWith (scale n) o β < α := by
          rw [← hv]; exact (veblenWith_lt_veblenWith_iff_right hf).2 hβ
        obtain ⟨X, hX, tX⟩ := ih' _ hx0
        have hc : c < α := exp_lt_of_decomp e hγ
        obtain ⟨F', hF', oF'⟩ := hfam c hc
        refine ⟨unit X F', Wf5.unit hX hF', ?_⟩
        show op5 F' (t5 X) = α
        rw [oF' (t5 X), tX, Hier_closed g (isNormal_veblenWith hf o) (Relative.g_veblen hf ho0 hg) c β, ← e, hv]
    · -- not an ε-number: split off the last term of the normal form
      obtain ⟨ζ, c, e, hζ⟩ := right_decomp α hpos
      have hc : c < α := by
        have h1 : ω ^ c ≤ α := by rw [e]; exact le_add_self
        have h2 : c ≤ α := (right_le_opow c one_lt_omega0).trans h1
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [h] at h1
          exact absurd (le_antisymm h1 (right_le_opow α one_lt_omega0)) hfix
      obtain ⟨i, hi, ti⟩ := ih' ζ hζ
      obtain ⟨k, hk, tk⟩ := ih' c hc
      refine ⟨child i k, Wf5.child hi hk, ?_⟩
      show t5 i + ω ^ t5 k = α
      rw [ti, tk]; exact e.symm

theorem kids_surjective : ∀ κ : Ordinal.{0}, κ < siblingOrdinal → ∃ K : U5, Kids5 K ∧ t5 K = κ :=
  fun κ hκ => kids_of (α := siblingOrdinal) (fun e he => wf_surjective e he) κ hκ

/-- **Every ordinal below `siblingOrdinal` is the value of the term of a whole pattern.** -/
theorem top5_surjective : ∀ α : Ordinal.{0}, α < siblingOrdinal → ∃ x : U5, Top5 x ∧ t5 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Top5.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, tk⟩ := kids_surjective c (exp_lt_of_decomp e hα)
    refine ⟨child i k, Top5.child hi hk, ?_⟩
    show t5 i + ω ^ t5 k = α
    rw [ti, tk]; exact e.symm


/-- The literal ranks of the whole U5 terms form precisely the initial segment below Λ. -/
theorem u5_raw_range (α : O) : (∃ x : U5, Top5 x ∧ HasRankRaw (pat5 x) α) ↔ α < siblingOrdinal :=
  ⟨fun ⟨_,hx,hr⟩ => u5_raw_lt hx hr, fun h => by
    obtain ⟨x,hx,e⟩ := top5_surjective α h
    exact ⟨x,hx,e ▸ raw_theorem_J5 hx⟩⟩

end LogicUnity.Lanes.AstraA.Range

#print axioms LogicUnity.Lanes.AstraA.Range.u5_raw_range
