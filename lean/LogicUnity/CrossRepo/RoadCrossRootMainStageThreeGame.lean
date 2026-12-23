import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak

/-!
# The filter game: easy cases, and what the one strategy says

For `lanes/main/stage-3/EXPOSITION.md`. The proofs are those of the checks of audit 29.

* `one_step`: if the first player has no winning strategy in a game of length δ > 0, no countable set is cofinal in Ω.
* `not_succ`: and no initial segment below a point l, smaller than Ω, is as large as all the others. So the order type of Ω is not a successor
  cardinal.
* `play_of_level`: a normal measure V of L_δ[V] with common elements for countably many of its sets gives a play against `levStrat`, with one
  and the same filter at each step.
* `level_iff`: so for ample δ of uncountable cofinality such a V exists iff the one strategy `levStrat` does not win.

The names are in a namespace of their own, as in `StageThreeIter`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Page
open Set Ordinal Cardinal
open MainCoitPart Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- One step excludes countable cofinality. -/
theorem one_step {Ω : Type u} [LinearOrder Ω] {δ : Ordinal.{u}} (h : Answers Ω δ) (p : 0 < δ) (s : ℕ → Ω) : ∃ x, ∀ n, s n < x := by
  obtain ⟨G, -, d⟩ := h (fun _ _ => (∅, ∅)) fun a _ _ => by simp
  obtain ⟨x, hx⟩ := (d 0 p).common (fun n => Ioi (s n)) fun n => (d 0 p).tail _
  exact ⟨x, fun n => mem_iInter.mp hx n⟩

/-- **One step excludes successor cardinals**: no l exists with |Iio l| < |Ω| such that each |Iio x| is at most |Iio l|. -/
theorem not_succ {Ω : Type u} [LinearOrder Ω] {δ : Ordinal.{u}} (h : Answers Ω δ) (p : 0 < δ) (l : Ω) (hl : #(Iio l) < #Ω) :
    ¬ ∀ x : Ω, #(Iio x) ≤ #(Iio l) := by
  classical
  intro H
  have e (x : Ω) : Nonempty (Iio x ↪ Iio l) := H x
  let e (x : Ω) : Iio x ↪ Iio l := (e x).some
  let f (y x : Ω) : Ω := if q : y < x then (e x ⟨y, q⟩).1 else x
  obtain ⟨G, -, d⟩ := h (fun _ _ => (∅, range f)) fun a _ _ => ⟨by simp, mk_range_le⟩
  have d := d 0 p
  have c (y : Ω) : ∃ v, {x | f y x = v} ∈ G 0 := by
    refine d.normal (f y) ⟨y, rfl⟩ (Filter.mem_of_superset (Filter.inter_mem (d.tail y) (d.tail l)) fun x hx => ?_)
    have q : y < x := hx.1
    change f y x < x
    simp only [f, dif_pos q]
    exact (e x ⟨y, q⟩).2.trans hx.2
  choose v hv using c
  have nb : (G 0).NeBot := Filter.neBot_iff.mpr fun e => by
    obtain ⟨x, hx⟩ := d.common (fun _ => ∅) fun _ => e ▸ Filter.mem_bot
    exact mem_iInter.mp hx 0
  have vl (y : Ω) : v y < l := by
    obtain ⟨x, h1, h2⟩ := (G 0).nonempty_of_mem (Filter.inter_mem (hv y) (d.tail y))
    have h1 : f y x = v y := h1
    have q : y < x := h2
    simp only [f, dif_pos q] at h1
    exact h1 ▸ (e x ⟨y, q⟩).2
  refine absurd (mk_le_of_injective (f := fun y => (⟨v y, vl y⟩ : Iio l)) fun y y' k => ?_) (not_le.mpr hl)
  have k : v y = v y' := congrArg Subtype.val k
  obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := (G 0).nonempty_of_mem
    (Filter.inter_mem (Filter.inter_mem (hv y) (hv y')) (Filter.inter_mem (d.tail y) (d.tail y')))
  have h1 : f y x = v y := h1
  have h2 : f y' x = v y' := h2
  have q : y < x := h3
  have q' : y' < x := h4
  simp only [f, dif_pos q] at h1
  simp only [f, dif_pos q'] at h2
  exact congrArg Subtype.val ((e x).injective (Subtype.ext (h1.trans (k.trans h2.symm))))

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- The filter of the measure V. -/
noncomputable def fil (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) : Filter (Iio c) :=
  (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D

theorem mem_fil (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {X : Set (Iio c)}
    (hX : os (place c) (im c X) ∈ Lev V (typeLT A)) : X ∈ fil hE H ↔ os (place c) (im c X) ∈ V :=
  ((normalAt_iff hE).mp H).2.mem_D (hE.limC (pos_type c)) ((numb_lev H.sub hE X).mpr hX)

/-- **A play from a measure**, against the one strategy that is used: the same filter at each step. -/
theorem play_of_level (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (hc : Common (fil hE H)) (a : Ordinal.{u})
    (ha : a < typeLT A) :
    Decides (fil hE H) (levStrat c a fun _ => fil hE H).1 (levStrat c a fun _ => fil hE H).2 := by
  have lev : Lev (fam c (range fun _ : Iio a => fil hE H)) a = Lev V a := by
    refine (Page.lev_congr a fun b hb y hy => ?_).symm
    have hy : y ∈ Lev V (typeLT A) := lev_mono (hb.trans ha).le hy
    constructor
    · intro k
      have s := H.sub y k
      refine ⟨s, _, ⟨⟨b, hb⟩, rfl⟩, (mem_fil hE H ?_).mpr ?_⟩
      · rw [tr, of_sub s]; exact hy
      · rw [tr, of_sub s]; exact k
    · rintro ⟨s, _, ⟨_, rfl⟩, k⟩
      have := (mem_fil hE H (X := tr c y) (by rw [tr, of_sub s]; exact hy)).mp k
      rwa [tr, of_sub s] at this
  refine ⟨fun x => (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).tail x, hc, fun S hS => ?_, fun f hf k => ?_⟩
  · have hS : os (place c) (im c S) ∈ Lev V (typeLT A) := lev_mono ha.le (lev ▸ hS)
    have nS := (numb_lev H.sub hE S).mpr hS
    have nC := numb_compl (hE.limC (pos_type c)) nS
    rcases ((normalAt_iff hE).mp H).2.ultra S nS with q | q
    · exact .inl ((mem_fil hE H hS).mpr q)
    · exact .inr ((mem_fil hE H ((numb_lev H.sub hE _).mp nC)).mpr q)
  · obtain ⟨F, hF, g⟩ := hf
    have hF : F ∈ Lev V (typeLT A) := lev_mono ha.le (lev ▸ hF)
    have M := ((normalAt_iff hE).mp H).2
    have nf := (numF_gr H.sub hE (fun s : Fin 1 → Iio c => f (s 0))).mpr ⟨F, hF, g⟩
    -- pressing down holds for the filter of a structure
    let I := inner (hE.limC (pos_type c)) M
    obtain ⟨h, -, q⟩ := I.press (n := 0) (f := fun s : Fin 1 → Iio c => f (s 0)) nf
    have e (x : Iio c) : (sn (Fin.elim0 : Fin 0 → Iio c) x : Fin 1 → Iio c) 0 = x := by
      simp [sn, Fin.snoc]
    have q := q Fin.elim0
    simp only [e] at q
    exact ⟨_, q k⟩

/-- **For ample δ of uncountable cofinality**: a normal measure of L_δ[V] with common elements exists iff the one strategy `levStrat`
does not win. -/
theorem level_iff (hE : Ample (typeLT A)) (cof : ℵ₀ < (typeLT A).cof) :
    (∃ V : Set ZFSet.{u}, ∃ H : NormalAt V (place c) (typeLT A), Common (fil hE H)) ↔
    ∃ G : Ordinal.{u} → Filter (Iio c), (∀ a b, a ≤ b → b < typeLT A → G b ≤ G a) ∧
      ∀ a < typeLT A, Decides (G a) (levStrat c a fun b => G b).1 (levStrat c a fun b => G b).2 := by
  constructor
  · rintro ⟨V, H, hc⟩
    exact ⟨fun _ => fil hE H, fun _ _ _ _ => le_rfl, fun a ha => play_of_level hE H hc a ha⟩
  · rintro ⟨G, mono, dec⟩
    refine ⟨_, normalAt_play (hE.closed (pos_type c)).limit mono dec, fun S hS => ?_⟩
    choose Y h1 _ h3 using hS
    have h4 (n : ℕ) : ∃ a < typeLT A, Y n ∈ G a := by
      obtain ⟨_, ⟨a, ha, rfl⟩, m⟩ := (mem_fam (Y n)).mp (h3 n)
      exact ⟨a, ha, m⟩
    choose a ha hY using h4
    have hs : (⨆ n : ULift.{u} ℕ, a n.down) < typeLT A := iSup_lt_of_lt_cof (by simpa using cof) fun n => ha n.down
    have := (dec _ hs).common Y fun n => mono _ _ (Ordinal.le_iSup (fun n : ULift.{u} ℕ => a n.down) ⟨n⟩) hs (hY n)
    exact this.mono (iInter_mono h1)

end

end LogicUnity.CrossRepo.MainCoitPart.Page
