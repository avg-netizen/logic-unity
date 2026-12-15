import LogicUnity.CrossRepo.TransfiniteClosedTypesGain

/-! **The depth of a copy head lifts the level index**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NESTED-draft.md`).

A-R1018 (`TransfiniteClosedTypesGain.level`) used only the depth-0 part `cp` of each copy
head: one head over a transformer of level `L` reaches level `deriv (f0 ∘ L)`. Here the
depth `a` of `deepStem a` is used too. General laws, for any normal base `L0`:

* `Lw L0 α`: `L0` at `α = 0`, else `veblenWith (f0 ∘ L0) α` (the Veblen hierarchy over
  `f0 ∘ L0`); `deriv_Lw`: `deriv (f0 ∘ Lw L0 α) = Lw L0 (α+1)`.
* `Lifts U L`: `U` lifts type `0` to `L 0` and type `L γ` to `L (γ+1)`.
* `lifts_next`: A-R1018's level step, for any transformer dominating the `β+1`-fold
  iterates at points above `β`.
* `lifts_limit`: at a limit level, a transformer dominating one head over each member of a
  cofinal family of lifters is a lifter.
* **`deep_lifts`**: if `S` lifts along `Lw L0 α`, then `deepStem a S 0` lifts along
  `Lw L0 (α + ω^a)`. -/
namespace LogicUnity.CrossRepo.Gain2NestedLevels

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_one iter_succ iter_add)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.Gain2ClosedTypes LogicUnity.CrossRepo.TransfiniteClosedTypes
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X X_raises omega_opow_limit)

private abbrev O := Ordinal.{0}

/-- A good transformer raises and dominates one head. -/
def Good (U : Transformer) : Prop := Raises U ∧ ∀ h, Exp h → ∀ x, X 0 h x ≤ U h x

/-- `U` lifts types along `L`. -/
def Lifts (U : Transformer) (L : O → O) : Prop :=
  (∀ h, Exp h → Ty h 0 → Ty (U h) (L 0)) ∧
    (∀ h γ, Exp h → Ty h (L γ) → Ty (U h) (L (γ+1)))

theorem Good.exp {U : Transformer} (g : Good U) {h : Op} (hh : Exp h) : Exp (U h) :=
  fun x => (hh x).trans (g.1 h hh x)

theorem good_X0 : Good (X 0) := ⟨X_raises 0,fun _ _ _ => le_rfl⟩

theorem lifts_X0 : Lifts (X 0) id :=
  ⟨fun _ hh hT => Ty_anti (Ty_X0 hh hT) zero_le,fun _ _ hh hT => Ty_X0 hh hT⟩

/-! ### The level step (A-R1018's `level`, abstracted) -/

theorem it_le_cp {U : Transformer} (hU : Raises U) {h : Op} (hh : Exp h) {β x : O} (hβ : β<x) :
    it U (β+1) h x ≤ deepStem 0 U 0 h x := by
  have b : β+1 ≤ ω^((0:O)+ω^x) := by
    rw [zero_add]
    exact (Order.add_one_le_of_lt hβ).trans ((right_le_opow _ one_lt_omega0).trans
      (right_le_opow _ one_lt_omega0))
  rw [deepStem_zero]
  exact (it_strict hU hh x).monotone b

theorem it_le_cp' {U : Transformer} (hU : Raises U) {h : Op} (hh : Exp h) {β x : O} (hβ : β<x) :
    it U (β+1) (U h) x ≤ deepStem 0 U 0 h x := by
  have lim : IsSuccLimit ((ω:O)^((0:O)+ω^x)) := by
    rw [zero_add]; exact omega_opow_limit (opow_pos x omega0_pos)
  have bx : β<ω^((0:O)+ω^x) := by
    rw [zero_add]
    exact hβ.trans_le ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  have b1 : β+1<ω^((0:O)+ω^x) := by
    have := lim.succ_lt bx; rwa [Order.succ_eq_add_one] at this
  have one : (1:O)<ω^((0:O)+ω^x) := by
    have := lim.succ_lt (pos_iff_ne_zero.2 lim.ne_bot); rwa [Order.succ_eq_add_one,zero_add] at this
  have b : 1+(β+1) ≤ ω^((0:O)+ω^x) := (isPrincipal_add_omega0_opow _ one b1).le
  have e : it U (β+1) (U h) = it U (1+(β+1)) h := by
    rw [← iter_add hU hh,iter_one]
  rw [e,deepStem_zero]
  exact (it_strict hU hh x).monotone b

/-- **The level step.** A transformer dominating the `β+1`-fold iterates of a lifter along `L`
at every point above `β` lifts along `deriv (f0 ∘ L)`. -/
theorem lifts_next {U : Transformer} (gU : Good U) {L : O → O} (hL : Order.IsNormal L)
    (lU : Lifts U L) {V : Transformer} (hV : ∀ h, Exp h → Exp (V h))
    (c1 : ∀ h, Exp h → ∀ β x, β<x → it U (β+1) h x ≤ V h x)
    (c2 : ∀ h, Exp h → ∀ β x, β<x → it U (β+1) (U h) x ≤ V h x) :
    Lifts V (deriv (f0 ∘ L)) := by
  have hF : Order.IsNormal (f0 ∘ L) := f0_normal.comp hL
  have Lfix : ∀ γ, L (deriv (f0 ∘ L) γ) = deriv (f0 ∘ L) γ := fun γ => by
    have e := deriv_fp hF γ
    apply le_antisymm _ hL.strictMono.le_apply
    calc L (deriv (f0 ∘ L) γ) ≤ f0 (L (deriv (f0 ∘ L) γ)) := le_f0 _
      _ = deriv (f0 ∘ L) γ := e
  refine ⟨fun h hh hT s => ?_,fun h γ hh hT s => ?_⟩
  · obtain ⟨sw,-,fw,mw⟩ := diag gU.1 gU.2 hL lU.2 (gU.exp hh) (γ0:=0) (lU.1 h hh hT)
      (hV h hh) (fun β x hβ => c2 h hh β x hβ) s
    have hle : deriv (f0 ∘ L) 0 ≤ Hier (V h) 1 s := by
      obtain ⟨μ,hμ⟩ := (mem_range_deriv hF).2 fw
      rw [← hμ]; exact (isNormal_deriv _).monotone zero_le
    exact csInf_le' ⟨sw,range_TF_anti hle mw⟩
  · set ρ := deriv (f0 ∘ L) γ
    have h0 : Ty h (L ρ) := by rw [Lfix]; exact hT
    obtain ⟨sw,ρw,fw,mw⟩ := diag gU.1 gU.2 hL lU.2 hh h0 (hV h hh)
      (fun β x hβ => c1 h hh β x hβ) s
    have hle : deriv (f0 ∘ L) (γ+1) ≤ Hier (V h) 1 s := by
      obtain ⟨μ,hμ⟩ := (mem_range_deriv hF).2 fw
      rw [← hμ] at ρw ⊢
      exact (isNormal_deriv _).monotone
        (Order.add_one_le_of_lt ((isNormal_deriv _).strictMono.lt_iff_lt.1 ρw))
    exact csInf_le' ⟨sw,range_TF_anti hle mw⟩

/-! ### The Veblen levels over a base -/

section Levels
variable {L0 : O → O} (hL0 : Order.IsNormal L0)
include hL0

omit hL0 in
theorem f0_pos (x : O) : 0<f0 x := by
  have e := TF_eps x 0
  change (ω:O)^(f0 x) = f0 x at e
  rw [← e]; exact opow_pos _ omega0_pos

theorem baseN : Order.IsNormal (f0 ∘ L0) := f0_normal.comp hL0

omit hL0 in
theorem base_pos : 0<(f0 ∘ L0) 0 := f0_pos (L0 0)

/-- The levels over the base `L0`. -/
noncomputable def Lw (L0 : O → O) (α : O) : O → O :=
  if α = 0 then L0 else veblenWith (f0 ∘ L0) α

omit hL0 in
theorem Lw_zero : Lw L0 0 = L0 := by simp [Lw]

omit hL0 in
theorem Lw_ne {α : O} (h : α ≠ 0) : Lw L0 α = veblenWith (f0 ∘ L0) α := by simp [Lw,h]

theorem Lw_normal (α : O) : Order.IsNormal (Lw L0 α) := by
  by_cases h : α = 0
  · rw [h,Lw_zero]; exact hL0
  · rw [Lw_ne h]; exact isNormal_veblenWith (baseN hL0) α

/-- Values of the levels `α ≠ 0` are fixed by `f0` and by `L0`. -/
theorem veb_fixed {α : O} (h : α ≠ 0) (a : O) :
    L0 (veblenWith (f0 ∘ L0) α a) = veblenWith (f0 ∘ L0) α a ∧
      f0 (veblenWith (f0 ∘ L0) α a) = veblenWith (f0 ∘ L0) α a := by
  set v := veblenWith (f0 ∘ L0) α a
  have e : f0 (L0 v) = v := by
    have := veblenWith_veblenWith_of_lt (baseN hL0) (pos_iff_ne_zero.2 h) a
    rwa [veblenWith_zero] at this
  have l : L0 v = v := le_antisymm ((le_f0 _).trans e.le) hL0.strictMono.le_apply
  refine ⟨l,?_⟩
  have e' := e
  rw [l] at e'
  exact e'

theorem deriv_Lw (α : O) : deriv (f0 ∘ Lw L0 α) = Lw L0 (α+1) := by
  rw [Lw_ne (by simp : α+1 ≠ 0),veblenWith_add_one (baseN hL0)]
  by_cases h : α = 0
  · rw [h,Lw_zero,veblenWith_zero]
  · rw [Lw_ne h]
    congr 1
    funext a
    exact (veb_fixed hL0 h a).2

theorem Lw_left_mono {α β : O} (hα : α ≠ 0) (hab : α ≤ β) (a : O) : Lw L0 α a ≤ Lw L0 β a := by
  rw [Lw_ne hα,Lw_ne (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hα).trans_le hab))]
  exact veblenWith_left_monotone (baseN hL0) a hab

/-- At a limit level, the values at `0` are approached by the earlier levels. -/
theorem lt_Lw_limit_zero {l : O} (hl : IsSuccLimit l) {ξ : O} (hξ : ξ<Lw L0 l 0) :
    ∃ α<l, α ≠ 0 ∧ ξ<Lw L0 α 0 := by
  rw [Lw_ne hl.ne_bot] at hξ
  obtain ⟨μ,hμ,hξμ⟩ :=
    ((isNormal_veblenWith_zero (baseN hL0) base_pos).lt_iff_exists_lt hl).1 hξ
  have one : (1:O)<l := by
    have := hl.succ_lt (pos_iff_ne_zero.2 hl.ne_bot); rwa [Order.succ_eq_add_one,zero_add] at this
  refine ⟨max μ 1,max_lt hμ one,(zero_lt_one.trans_le (le_max_right _ _)).ne',?_⟩
  rw [Lw_ne (zero_lt_one.trans_le (le_max_right μ 1)).ne']
  exact hξμ.trans_le (veblenWith_left_monotone (baseN hL0) 0 (le_max_left _ _))

/-- At a limit level, the next value after `ρ = Lw l γ` is approached by the earlier levels
at `ρ+1`. -/
theorem lt_Lw_limit_succ {l : O} (hl : IsSuccLimit l) (γ : O) {ξ : O}
    (hξ : ξ<Lw L0 l (γ+1)) :
    ∃ α<l, α ≠ 0 ∧ ξ<Lw L0 α (Lw L0 l γ+1) := by
  have hf := baseN hL0
  have l0 : l ≠ 0 := hl.ne_bot
  set ρ := Lw L0 l γ
  have one : (1:O)<l := by
    have := hl.succ_lt (pos_iff_ne_zero.2 l0); rwa [Order.succ_eq_add_one,zero_add] at this
  haveI : Nonempty (Set.Iio l) := ⟨⟨0,pos_iff_ne_zero.2 l0⟩⟩
  set y : O := ⨆ α : Set.Iio l, veblenWith (f0 ∘ L0) α.1 (ρ+1) with hy
  have bdd : BddAbove (Set.range fun α : Set.Iio l => veblenWith (f0 ∘ L0) α.1 (ρ+1)) :=
    Ordinal.bddAbove_of_small
  have fix : ∀ b<l, veblenWith (f0 ∘ L0) b y = y := by
    intro b hb
    apply le_antisymm _ (right_le_veblenWith hf b y)
    rw [hy,(isNormal_veblenWith hf b).map_iSup bdd]
    apply Ordinal.iSup_le
    intro α
    set M := max b α.1+1
    have hM : M<l := hl.add_one_lt (max_lt hb α.2)
    calc veblenWith (f0 ∘ L0) b (veblenWith (f0 ∘ L0) α.1 (ρ+1))
        ≤ veblenWith (f0 ∘ L0) b (veblenWith (f0 ∘ L0) M (ρ+1)) :=
          (isNormal_veblenWith hf b).monotone
            (veblenWith_left_monotone hf _ ((le_max_right _ _).trans le_self_add))
      _ = veblenWith (f0 ∘ L0) M (ρ+1) :=
          veblenWith_veblenWith_of_lt hf (Order.lt_add_one_iff.2 (le_max_left _ _)) _
      _ ≤ y := Ordinal.le_iSup (fun α : Set.Iio l => veblenWith (f0 ∘ L0) α.1 (ρ+1)) ⟨M,hM⟩
  obtain ⟨μ,hμ⟩ := (mem_range_veblenWith hf l0).2 fix
  have ρy : ρ<y := by
    calc ρ<ρ+1 := lt_add_one ρ
      _ ≤ veblenWith (f0 ∘ L0) 1 (ρ+1) := right_le_veblenWith hf _ _
      _ ≤ y := Ordinal.le_iSup (fun α : Set.Iio l => veblenWith (f0 ∘ L0) α.1 (ρ+1)) ⟨1,one⟩
  have hρ : ρ = veblenWith (f0 ∘ L0) l γ := by simp only [ρ]; rw [Lw_ne l0]
  rw [hρ,← hμ,veblenWith_lt_veblenWith_iff_right hf] at ρy
  have le : Lw L0 l (γ+1) ≤ y := by
    rw [Lw_ne l0,← hμ,veblenWith_le_veblenWith_iff_right hf]
    exact Order.add_one_le_of_lt ρy
  obtain ⟨α,hα⟩ := Ordinal.lt_iSup_iff.1 (hξ.trans_le le)
  refine ⟨max α.1 1,max_lt α.2 one,(zero_lt_one.trans_le (le_max_right _ _)).ne',?_⟩
  rw [Lw_ne (zero_lt_one.trans_le (le_max_right α.1 1)).ne']
  exact hα.trans_le (veblenWith_left_monotone hf _ (le_max_left _ _))

theorem Lw_fixed_of_lt {α l : O} (hα : α ≠ 0) (hl : α<l) (γ : O) :
    Lw L0 α (Lw L0 l γ) = Lw L0 l γ := by
  rw [Lw_ne hα,Lw_ne (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hα).trans hl))]
  exact veblenWith_veblenWith_of_lt (baseN hL0) hl γ

/-- **The limit level.** -/
theorem lifts_limit {l : O} (hl : IsSuccLimit l) {V : Transformer} (gV : Good V)
    (fam : ∀ α<l, α ≠ 0 → ∃ α', α ≤ α' ∧ α'<l ∧ ∃ U, Good U ∧ Lifts U (Lw L0 α') ∧
      ∀ h, Exp h → ∀ x, X 0 (U h) x ≤ V h x) :
    Lifts V (Lw L0 l) := by
  have pos : ∀ μ, 0<Lw L0 l μ := fun μ => by
    rw [Lw_ne hl.ne_bot]; exact veblenWith_pos (baseN hL0) base_pos
  refine ⟨fun h hh hT => ?_,fun h γ hh hT => ?_⟩
  · refine Ty_of_steps (gV.exp hh) (pos 0).ne' fun ξ hξ x hx => ?_
    obtain ⟨α,hα,α0,hξα⟩ := lt_Lw_limit_zero hL0 hl hξ
    obtain ⟨α',le,lt,U,gU,lU,dU⟩ := fam α hα α0
    have T := lU.1 h hh hT
    have ξle : ξ ≤ Lw L0 α' 0 := hξα.le.trans (Lw_left_mono hL0 α0 le 0)
    exact (step_of_Ty (gU.exp hh) T ξle hx).trans (dU h hh x)
  · refine Ty_of_steps (gV.exp hh) (pos _).ne' fun ξ hξ x hx => ?_
    obtain ⟨α,hα,α0,hξα⟩ := lt_Lw_limit_succ hL0 hl γ hξ
    obtain ⟨α',le,lt,U,gU,lU,dU⟩ := fam α hα α0
    have α'0 : α' ≠ 0 := pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 α0).trans_le le)
    have h0 : Ty h (Lw L0 α' (Lw L0 l γ)) := by rw [Lw_fixed_of_lt hL0 α'0 lt]; exact hT
    have T := lU.2 h _ hh h0
    have ξle : ξ ≤ Lw L0 α' (Lw L0 l γ+1) :=
      hξα.le.trans (Lw_left_mono hL0 α0 le _)
    exact (step_of_Ty (gU.exp hh) T ξle hx).trans (dU h hh x)

end Levels

/-! ### Depth -/

theorem good_deep {S : Transformer} (gS : Good S) (a : O) : Good (deepStem a S 0) :=
  ⟨deepStem_raises a gS.1 0,fun h hh x =>
    (gS.2 h hh x).trans (self_lt a gS.1 hh x).le⟩

/-- One head over `deepStem μ S 0` sits below `deepStem a S 0` once `μ < a`. -/
theorem head_le_deep {S : Transformer} (gS : Good S) {μ a : O} (hμ : μ<a) {h : Op} (hh : Exp h)
    (x : O) : X 0 (deepStem μ S 0 h) x ≤ deepStem a S 0 h x := by
  have g := good_deep gS μ
  calc X 0 (deepStem μ S 0 h) x ≤ deepStem μ S 0 (deepStem μ S 0 h) x := g.2 _ (g.exp hh) x
    _ ≤ deepStem μ (deepStem μ S 0) 0 h x := twice_le μ g.1 0 hh x
    _ = chain μ S 0 1 h x := by rw [chain_succ,chain_zero]
    _ ≤ deepStem (μ+1) S 0 h x := by
        rw [deepStem_succ]; exact Ordinal.le_iSup (fun n : ℕ => chain μ S 0 n h x) 1
    _ ≤ deepStem a S 0 h x := stem_mono gS.1 0 hh x a (Order.add_one_le_of_lt hμ)

theorem good_chain {S : Transformer} (gS : Good S) (a : O) (n : ℕ) : Good (chain a S 0 n) := by
  induction n with
  | zero => rw [chain_zero]; exact good_deep gS a
  | succ n ih => rw [chain_succ]; exact good_deep ih a

/-- **Depth lifts the level index:** `deepStem a` over a lifter along `Lw L0 α` lifts along
`Lw L0 (α + ω^a)`. -/
theorem deep_lifts {L0 : O → O} (hL0 : Order.IsNormal L0) : ∀ (a : O) {S : Transformer} {α : O},
    Good S → Lifts S (Lw L0 α) → Lifts (deepStem a S 0) (Lw L0 (α+ω^a)) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro S α gS lS
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨b,rfl⟩|la
    · rw [opow_zero,← deriv_Lw hL0]
      exact lifts_next gS (Lw_normal hL0 α) lS (fun h hh => (good_deep gS 0).exp hh)
        (fun h hh β x hβ => it_le_cp gS.1 hh hβ) (fun h hh β x hβ => it_le_cp' gS.1 hh hβ)
    · rw [Order.succ_eq_add_one] at ih ⊢
      -- the chains climb by `ω^b` per head
      have ch : ∀ n : ℕ, Lifts (chain b S 0 n) (Lw L0 (α+ω^b*((n:O)+1))) := by
        intro n
        induction n with
        | zero => rw [chain_zero]; simpa using ih b (lt_add_one b) gS lS
        | succ n ihn =>
          rw [chain_succ]
          have := ih b (lt_add_one b) (good_chain gS b n) ihn
          rw [add_assoc,← mul_add_one] at this
          push_cast
          exact this
      have pw : (ω:O)^(b+1) = ω^b*ω := by rw [← Order.succ_eq_add_one,opow_succ]
      have lim : IsSuccLimit (α+ω^(b+1)) :=
        (isNormal_add_right α).map_isSuccLimit
          (isSuccLimit_opow_left isSuccLimit_omega0 (by simp))
      refine lifts_limit hL0 lim (good_deep gS _) fun β hβ β0 => ?_
      have hb : ∃ n : ℕ, β ≤ α+ω^b*((n:O)+1) := by
        rcases le_or_gt β α with hβα|hβα
        · exact ⟨0,hβα.trans le_self_add⟩
        · have e : α+(β-α) = β := Ordinal.add_sub_cancel_of_le hβα.le
          have hd : β-α<ω^b*ω := by
            rw [← pw]; rw [← e] at hβ; exact (add_lt_add_iff_left α).1 hβ
          obtain ⟨m,hm,hdm⟩ := ((isNormal_mul_right (opow_pos b omega0_pos)).lt_iff_exists_lt
            isSuccLimit_omega0).1 hd
          obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 hm
          refine ⟨n,?_⟩
          rw [← e]
          exact add_le_add_right (hdm.le.trans (mul_le_mul_right le_self_add _)) α
      obtain ⟨n,hn⟩ := hb
      refine ⟨_,hn,?_,chain b S 0 n,good_chain gS b n,ch n,fun h hh x => ?_⟩
      · refine (add_lt_add_iff_left α).2 ?_
        rw [pw]
        refine (mul_lt_mul_iff_right₀ (opow_pos b omega0_pos)).2 ?_
        exact (by exact_mod_cast Ordinal.natCast_lt_omega0 (n+1) : ((n:O)+1)<ω)
      · have g := good_chain gS b n
        calc X 0 (chain b S 0 n h) x ≤ chain b S 0 n (chain b S 0 n h) x := g.2 _ (g.exp hh) x
          _ ≤ deepStem b (chain b S 0 n) 0 h x := twice_le b g.1 0 hh x
          _ = chain b S 0 (n+1) h x := by rw [chain_succ]
          _ ≤ deepStem (b+1) S 0 h x := by
              rw [deepStem_succ]; exact Ordinal.le_iSup (fun n : ℕ => chain b S 0 n h x) (n+1)
    · have lim : IsSuccLimit (α+ω^a) :=
        (isNormal_add_right α).map_isSuccLimit (isSuccLimit_opow_left isSuccLimit_omega0 la.ne_bot)
      refine lifts_limit hL0 lim (good_deep gS a) fun β hβ β0 => ?_
      have hb : ∃ μ<a, β ≤ α+ω^μ := by
        have a0 : (0:O)<a := pos_iff_ne_zero.2 la.ne_bot
        rcases le_or_gt β α with hβα|hβα
        · exact ⟨0,a0,hβα.trans le_self_add⟩
        · have e : α+(β-α) = β := Ordinal.add_sub_cancel_of_le hβα.le
          have hd : β-α<ω^a := by rw [← e] at hβ; exact (add_lt_add_iff_left α).1 hβ
          obtain ⟨μ,hμ,hdμ⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt la).1 hd
          exact ⟨μ,hμ,by rw [← e]; exact add_le_add_right hdμ.le α⟩
      obtain ⟨μ,hμ,hβμ⟩ := hb
      refine ⟨_,hβμ,(add_lt_add_iff_left α).2 ((opow_lt_opow_iff_right one_lt_omega0).2 hμ),
        deepStem μ S 0,good_deep gS μ,ih μ hμ gS lS,fun h hh x => head_le_deep gS hμ hh x⟩

end LogicUnity.CrossRepo.Gain2NestedLevels

#print axioms LogicUnity.CrossRepo.Gain2NestedLevels.lifts_next
#print axioms LogicUnity.CrossRepo.Gain2NestedLevels.lifts_limit
#print axioms LogicUnity.CrossRepo.Gain2NestedLevels.deep_lifts
