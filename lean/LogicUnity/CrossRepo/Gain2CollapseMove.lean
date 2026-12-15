import LogicUnity.CrossRepo.Gain2CollapseLift
import LogicUnity.CrossRepo.DeepRequestsRank

/-! **The move half of `SupLawful` for the collapse reading**, on the whole request grammar
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §3).

`move_le`: every move of `Term.Move`, in every zone, at every frame stack whose owner caps
point outward (`WF`), does not increase the value. The eleven rules reduce to:

* congruences: monotonicity of `+`, `·`, `ω^·` and of `ψ` in its argument;
* `unit0`: the material `X own i i` is generated from the parameter by `+` and `ω^·`;
* `mark0`, `copy`, `kf`, `reqLeaf` (**atom domination**): the material is the captured
  list, of the same value after `lift` (`val_lift`), and that value lies below the frame
  symbol `Ω_(lvl+1)` by the choice of the level (`prefix_lt`);
* `om`: equality.

Nothing here reads a frame at a point, so neither A-R1036's nor A-R1044's mechanism can
occur. The root move law `root_move_le` is the `move` field of `SupLawful`. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

variable (S : CollapseSys)

/-- Owner caps point to outer frames. -/
def WF (fs : List Cap) : Prop := ∀ c (h : c < fs.length) c', (fs[c]).form = some c' → c' < c

theorem WF.append {fs : List Cap} (h : WF fs) {F : Cap}
    (hF : ∀ c', F.form = some c' → c' < fs.length) : WF (fs ++ [F]) := by
  intro c hc c' hc'
  by_cases hlt : c < fs.length
  · rw [List.getElem_append_left hlt] at hc'; exact h c hlt c' hc'
  · have : c = fs.length := by simp at hc; omega
    subst this
    simp at hc'
    exact hF c' hc'

/-! ### Zone-generic monotonicity -/

theorem node_mono {z : Zone} (i : Term z) {k k' : Term z.under} (E : List ℕ) (own : Form)
    (h : val S k' E none ≤ val S k E none) :
    val S (Term.node i k') E own ≤ val S (Term.node i k) E own := by
  cases z <;> simp only [val] <;> gcongr <;>
    first | exact omega0_pos | exact one_lt_omega0.le | skip

theorem req_mono {z : Zone} (c : ℕ) (i : Term z) {k k' : Items} (E : List ℕ) (own : Form)
    (h : val S k' E (some c) ≤ val S k E (some c)) :
    val S (Term.req c i k') E own ≤ val S (Term.req c i k) E own := by
  cases z <;> simp only [val] <;> gcongr <;>
    first | exact omega0_pos | exact one_lt_omega0.le | skip

/-! ### Atom domination -/

/-- **`unit0`, general law.** For an ordinary owner and for an owner in request form, the
material `X own i i` is below the unit `unit i nil`, whenever the prefix value lies below
some level. -/
theorem unit0_le (E : List ℕ) (own : Form) (i : Items) (h : ∃ v, val S i E own < S.Om (v+1)) :
    val S (Term.X own i i) E own ≤ val S (Term.unit i .nil) E own := by
  set I := val S i E own with hIdef
  have hI : I < S.Om (lvl S E own I + 1) := lt_Om_lvl S h
  have hgt : I < S.psi (lvl S E own I) 0 I := S.psi_gt _ _ _
  cases own with
  | none =>
    change I + ω ^ I ≤ S.psi (lvl S E none I) 0 I
    exact (S.psi_add hI hgt (S.psi_opow hI hgt)).le
  | some c =>
    change I + ω ^ (sym S E c + I) ≤ S.psi (lvl S E (some c) I) 0 I
    have hc : sym S E c < S.psi (lvl S E (some c) I) 0 I :=
      lt_of_le_of_lt (S.Om_mono (le_max_left _ _)) (S.Om_lt_psi _ _ _)
    exact (S.psi_add hI hgt (S.psi_opow hI (S.psi_add hI hc hgt))).le

/-- **`mark0`, general law** (forest zone). Let the innermost symbol be a level
`Ω_(s+1)`. If the material list lies below it, and a request-form owner cap reads a
symbol below it, then `X form l list` is below `mark l nil`. -/
theorem mark0_le (E : List ℕ) (own form : Form) (l : Forest) (k : Items) (s : ℕ)
    (htop : top S E = S.Om (s+1)) (hk : val S k E form < top S E)
    (hc : ∀ c, form = some c → sym S E c < top S E) :
    val S (Term.X form l k) E own ≤ val S (Term.mark l .nil) E own := by
  cases form with
  | none =>
    change val S l E own + ω ^ (top S E + val S k E none) ≤
      val S l E own + ω ^ (top S E * 2)
    rw [mul_two']
    gcongr
    all_goals first | exact omega0_pos | exact one_lt_omega0.le | exact hk.le
  | some c =>
    change val S l E own + ω ^ (top S E + sym S E c + val S k E (some c)) ≤
      val S l E own + ω ^ (top S E * 2)
    rw [mul_two', add_assoc]
    gcongr
    all_goals first | exact omega0_pos | exact one_lt_omega0.le | skip
    rw [htop] at hk hc ⊢
    exact (S.Om_add s _ _ (hc c rfl) hk).le

/-- `copy`, general law (body zone). -/
theorem copy0_le (E : List ℕ) (own form : Form) (b : Body) (k : Items) (s : ℕ)
    (htop : top S E = S.Om (s+1)) (hk : val S k E form < top S E)
    (hc : ∀ c, form = some c → sym S E c < top S E) :
    val S (Term.X form b k) E own ≤ val S (Term.copy b .nil) E own := by
  cases form with
  | none =>
    change val S b E own * ω ^ (ω ^ (val S k E none)) ≤
      val S b E own * ω ^ (ω ^ (top S E + 0))
    rw [add_zero]
    gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact hk.le
  | some c =>
    change val S b E own * ω ^ (ω ^ (sym S E c + val S k E (some c))) ≤
      val S b E own * ω ^ (ω ^ (top S E + 0))
    rw [add_zero]
    gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | skip
    rw [htop] at hk hc ⊢
    exact (S.Om_add s _ _ (hc c rfl) hk).le

/-- `kf`, general law (forest zone). -/
theorem kf_le (E : List ℕ) (own form : Form) (k : Items) (s : ℕ)
    (htop : top S E = S.Om (s+1)) (hk : val S k E form < top S E)
    (hc : ∀ c, form = some c → sym S E c < top S E) :
    val S (Term.mark .nil (.copy .nil (Term.X form .nil k)) : Forest) E own ≤
      val S (Term.kf : Forest) E own := by
  have hX : val S (Term.X form (.nil : Items) k) E (some (E.length - 1)) ≤ top S E := by
    rw [htop] at hk hc ⊢
    cases form with
    | none =>
      change 0 + ω ^ (val S k E none) ≤ _
      rw [zero_add]; exact (S.Om_opow s _ hk).le
    | some c =>
      change 0 + ω ^ (sym S E c + val S k E (some c)) ≤ _
      rw [zero_add]; exact (S.Om_opow s _ (S.Om_add s _ _ (hc c rfl) hk)).le
  change 0 + ω ^ (top S E * 2) * ω ^ (ω ^ (top S E +
      val S (Term.X form (.nil : Items) k) E (some (E.length - 1)))) ≤
    0 + ω ^ (top S E * 2) * ω ^ (ω ^ (top S E + top S E))
  gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact hX

/-- `reqLeaf`, general law (every zone). -/
theorem reqLeaf_le {z : Zone} (c : ℕ) (i : Term z) (k : Items) (E : List ℕ) (own form : Form)
    (s : ℕ) (hsym : sym S E c = S.Om (s+1)) (hk : val S k E form < sym S E c)
    (hc : ∀ c', form = some c' → sym S E c' < sym S E c) :
    val S (Term.X form i k) E own ≤ val S (Term.req c i .nil) E own := by
  have hk' : val S k E form ≤ sym S E c + 0 := by rw [add_zero]; exact hk.le
  have hc' : ∀ c', form = some c' → sym S E c' + val S k E (some c') ≤ sym S E c + 0 := by
    intro c' h; subst h; rw [add_zero, hsym]; rw [hsym] at hk hc
    exact (S.Om_add s _ _ (hc c' rfl) hk).le
  cases form with
  | none =>
    cases z
    · exact le_self_add
    · exact le_self_add
    · change val S i E own + ω ^ (val S k E none) ≤ val S i E own + ω ^ (sym S E c + 0)
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact hk'
    · change val S i E own + ω ^ (top S E + val S k E none) ≤
        val S i E own + ω ^ (top S E + sym S E c + 0)
      rw [add_assoc]
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact hk'
    · change val S i E own * ω ^ (ω ^ (val S k E none)) ≤
        val S i E own * ω ^ (ω ^ (sym S E c + 0))
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact hk'
  | some c' =>
    have h := hc' c' rfl
    cases z
    · change val S i E own + ω ^ (sym S E c' + val S k E (some c')) ≤
        val S i E own + ω ^ (sym S E c + 0)
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h
    · change val S i E own + ω ^ (sym S E c' + val S k E (some c')) ≤
        val S i E own + ω ^ (sym S E c + 0)
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h
    · change val S i E own + ω ^ (sym S E c' + val S k E (some c')) ≤
        val S i E own + ω ^ (sym S E c + 0)
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h
    · change val S i E own + ω ^ (top S E + sym S E c' + val S k E (some c')) ≤
        val S i E own + ω ^ (top S E + sym S E c + 0)
      rw [add_assoc, add_assoc]
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h
    · change val S i E own * ω ^ (ω ^ (sym S E c' + val S k E (some c'))) ≤
        val S i E own * ω ^ (ω ^ (sym S E c + 0))
      gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h

/-! ### The captured list at its landing place -/

theorem liftF_of_lt {a δ : ℕ} {form : Form} (h : ∀ c', form = some c' → c' < a) :
    liftF a δ form = form := by
  cases form with
  | none => rfl
  | some c' => simp only [liftF]; rw [if_pos (h c' rfl)]

/-- The innermost frame of `gs ++ [F]`: its material and symbol. -/
theorem inner_frame (gs : List Cap) (F : Cap) (hF : ∀ c', F.form = some c' → c' < gs.length) :
    let E := envOf S (gs ++ [F])
    let μ := lvl S (envOf S gs) F.form (val S F.list (envOf S gs) F.form)
    top S E = S.Om (μ+1) ∧ val S (F.list.lift gs.length 1) E F.form < top S E ∧
      ∀ c', F.form = some c' → sym S E c' < top S E := by
  intro E μ
  have hE : E = envOf S gs ++ [μ+1] := envOf_append S gs F
  have htop : top S E = S.Om (μ+1) := by rw [hE]; simp [top, sym]
  have hlen : (envOf S gs).length = gs.length := length_envOf S gs
  refine ⟨htop, ?_, ?_⟩
  · have hl := val_lift_items S F.list (envOf S gs) E F.form
      (by rw [hE]; simp) (by intro c hc; rw [hE, List.getD_append _ _ _ _ hc])
    have hδ : E.length - (envOf S gs).length = 1 := by rw [hE]; simp
    rw [hδ, hlen, liftF_of_lt hF] at hl
    rw [hl, htop]
    exact prefix_lt S F.list (envOf S gs) F.form
  · intro c' hc'
    have hlt := hF c' hc'
    rw [htop]
    have : sym S E c' = S.Om ((envOf S gs).getD c' 0) := by
      rw [hE]; simp only [sym]; rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hlt)]
    rw [this]
    refine lt_of_le_of_lt (S.Om_mono ?_) (S.Om_lt_succ μ)
    have : cap (envOf S gs) F.form = (envOf S gs).getD c' 0 := by rw [hc']; rfl
    rw [← this]; exact le_max_left _ _

/-- Frame `c` of a stack: its material at the stack's top and its symbol. -/
theorem outer_frame (fs : List Cap) (hwf : WF fs) (c : ℕ) (hc : c < fs.length) :
    ∃ s, sym S (envOf S fs) c = S.Om (s+1) ∧
      val S ((fs[c]).list.lift c (fs.length - c)) (envOf S fs) (fs[c]).form <
        sym S (envOf S fs) c ∧
      ∀ c', (fs[c]).form = some c' → sym S (envOf S fs) c' < sym S (envOf S fs) c := by
  set E0 := envOf S (fs.take c)
  set F := fs[c]
  set μ := lvl S E0 F.form (val S F.list E0 F.form)
  have hlen0 : E0.length = c := by
    simp only [E0, length_envOf, List.length_take]; omega
  have hsym : sym S (envOf S fs) c = S.Om (μ+1) := by
    simp only [sym]; rw [envOf_getD_frame S fs c hc]
  refine ⟨μ, hsym, ?_, ?_⟩
  · have hl := val_lift_items S F.list E0 (envOf S fs) F.form
      (by rw [hlen0, length_envOf]; omega)
      (by intro d hd; rw [hlen0] at hd; exact envOf_getD_take S fs c hd)
    rw [hlen0, length_envOf, liftF_of_lt (fun c' h => hwf c hc c' h)] at hl
    rw [hl, hsym]
    exact prefix_lt S F.list E0 F.form
  · intro c' hc'
    have hlt := hwf c hc c' hc'
    rw [hsym]
    have : sym S (envOf S fs) c' = S.Om (E0.getD c' 0) := by
      simp only [sym]; rw [envOf_getD_take S fs c hlt]
    rw [this]
    refine lt_of_le_of_lt (S.Om_mono ?_) (S.Om_lt_succ μ)
    have : cap E0 F.form = E0.getD c' 0 := by rw [hc']; rfl
    rw [← this]; exact le_max_left _ _

/-! ### The move law -/

/-- **Every move does not increase the collapse reading.** -/
theorem move_le : ∀ {z : Zone} {fs : List Cap} {own : Form} {t u : Term z},
    Term.Move fs own t u → WF fs → (∀ c, own = some c → c < fs.length) →
    (z = .forest ∨ z = .body → fs ≠ []) →
    ∀ {A : ℕ → Prop}, t.Ok A fs.length → (∀ r, A r → r < fs.length) →
    val S u (envOf S fs) own ≤ val S t (envOf S fs) own := by
  intro z fs own t u h
  induction h with
  | @node z fs own i k k' _ ih =>
    intro hwf _ _ A ht hA
    exact node_mono S i _ _ (ih hwf (by simp) (fun h => by cases z <;> simp [Zone.under] at h)
      ht.2 hA)
  | @req z fs own c i k k' _ ih =>
    intro hwf _ _ A ht hA
    exact req_mono S c i _ _ (ih hwf (fun c' h => by cases h; exact hA _ ht.1) (by simp) ht.2.2 hA)
  | @unit fs own i l l' _ ih =>
    intro hwf hown _ A ht hA
    have h := ih (hwf.append (by simpa using hown)) (fun c h => by simp; exact (hown c h).le)
      (fun _ => by simp) (A := A) (by simpa using ht.2) (fun r hr => by simp; exact (hA r hr).le)
    rw [envOf_append] at h
    exact S.psi_mono h le_rfl
  | @mark fs own l b b' _ ih =>
    intro hwf hown hne A ht hA
    have h := ih hwf hown (fun _ => hne (Or.inl rfl)) ht.2
      (fun r hr => hr.elim (hA r) (fun e => by omega))
    change val S l _ own + val S b' _ own ≤ val S l _ own + val S b _ own
    gcongr
  | @deep fs own b k k' _ ih =>
    intro hwf _ hne A ht hA
    have hfs := hne (Or.inr rfl)
    have hpos : 0 < fs.length := List.length_pos_iff.mpr hfs
    have h := ih hwf (fun c h => by cases h; omega) (by simp) ht.2 hA
    change val S b _ own * ω ^ (ω ^ (top S _ + val S k' _ (some ((envOf S fs).length - 1)))) ≤
      val S b _ own * ω ^ (ω ^ (top S _ + val S k _ (some ((envOf S fs).length - 1))))
    rw [length_envOf]
    gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact h
  | @unit0 fs own i =>
    intro _ _ _ _ _ _
    exact unit0_le S _ own i (items_level S i _ own)
  | @mark0 gs F own l =>
    intro hwf _ _ _ _ _
    have hF : ∀ c', F.form = some c' → c' < gs.length := by
      intro c' hc'
      have := hwf gs.length (by simp) c'
      simp at this; exact this hc'
    obtain ⟨htop, hk, hc⟩ := inner_frame S gs F hF
    exact mark0_le S _ own F.form l _ _ htop hk hc
  | @copy gs F own b =>
    intro hwf _ _ _ _ _
    have hF : ∀ c', F.form = some c' → c' < gs.length := by
      intro c' hc'
      have := hwf gs.length (by simp) c'
      simp at this; exact this hc'
    obtain ⟨htop, hk, hc⟩ := inner_frame S gs F hF
    exact copy0_le S _ own F.form b _ _ htop hk hc
  | @reqLeaf z fs own c i hc =>
    intro hwf _ _ _ _ _
    obtain ⟨s, hsym, hk, hc'⟩ := outer_frame S fs hwf c hc
    exact reqLeaf_le S c i _ _ own _ s hsym hk hc'
  | @om fs own i =>
    intro _ hown _ _ _ _
    apply le_of_eq
    set E := envOf S fs
    set I := val S i E own
    set μ := lvl S E own I
    have hlen : E.length = fs.length := length_envOf S fs
    have hl : ∀ f : Form, (∀ c', f = some c' → c' < fs.length) →
        val S (i.lift fs.length 1) (E ++ [μ+1]) f = val S i E f := by
      intro f hf
      have := val_lift_items S i E (E ++ [μ+1]) f (by simp) (fun c hc => List.getD_append _ _ _ _ hc)
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left, hlen] at this
      rw [liftF_of_lt hf] at this; exact this
    change S.psi μ (0 + ω ^ (top S (E ++ [μ+1]) * 2) * ω ^ (ω ^ (top S (E ++ [μ+1]) +
        val S (Term.X own (Term.nil : Items) (i.lift fs.length 1)) (E ++ [μ+1])
          (some ((E ++ [μ+1]).length - 1))))) I = _
    have htop : top S (E ++ [μ+1]) = S.Om (μ+1) := by simp [top, sym]
    rw [htop]
    cases own with
    | none =>
      change S.psi μ (0 + ω ^ (S.Om (μ+1) * 2) * ω ^ (ω ^ (S.Om (μ+1) +
        (0 + ω ^ (val S (i.lift fs.length 1) (E ++ [μ+1]) none))))) I = _
      rw [hl none (by simp)]; rfl
    | some c =>
      have hcl : c < fs.length := hown c rfl
      change S.psi μ (0 + ω ^ (S.Om (μ+1) * 2) * ω ^ (ω ^ (S.Om (μ+1) +
        (0 + ω ^ (sym S (E ++ [μ+1]) c + val S (i.lift fs.length 1) (E ++ [μ+1]) (some c)))))) I = _
      rw [hl (some c) (fun c' h => by cases h; exact hcl)]
      have : sym S (E ++ [μ+1]) c = sym S E c := by
        simp only [sym]; rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hcl)]
      rw [this]; rfl
  | @kf gs F own =>
    intro hwf _ _ _ _ _
    have hF : ∀ c', F.form = some c' → c' < gs.length := by
      intro c' hc'
      have := hwf gs.length (by simp) c'
      simp at this; exact this hc'
    obtain ⟨htop, hk, hc⟩ := inner_frame S gs F hF
    exact kf_le S _ own F.form _ _ htop hk hc

/-- **The root move law** (the `move` field of `SupLawful`). -/
theorem root_move_le {t u : Roots} (h : Term.Move [] none t u)
    (ht : t.Ok DeepRequests.Top 0) : V S u ≤ V S t :=
  move_le S h (fun c h => by simp at h) (fun c h => by cases h) (fun h => by simp at h)
    ht (fun r h => h.elim)

end LogicUnity.CrossRepo.Gain2Collapse

#print axioms LogicUnity.CrossRepo.Gain2Collapse.move_le
#print axioms LogicUnity.CrossRepo.Gain2Collapse.root_move_le
