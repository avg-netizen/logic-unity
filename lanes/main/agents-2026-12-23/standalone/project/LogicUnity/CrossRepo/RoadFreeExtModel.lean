-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtModel; 384 of 414 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtTools

/-! # RoadFreeExtModel

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`O`, `Leg`, `Cert`, `Mod`, `finset_bound`, `ord_wf`, `good_reflect`, `cert_sub`, `Mod.rs`, `Mod.extend`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

abbrev O := Ordinal.{0}

/-- Q is legal over N for every fair list -/
def Leg (N : Str O) (Q : Tm O) : Prop := ∀ e, Fair N e → Legal N Q e

/-- **Certificate for v**: initial parts of S, strictly increasing to v, such that every closed
template over a part is realized above it in a later part, or is illegal over a later part. -/
def Cert (S : Str O) (v : O) : Prop :=
  ∃ α : ℕ → O, StrictMono α ∧ (∀ l, α l < v) ∧ (∀ x < v, ∃ l, x < α l) ∧
    (∀ l, Sub (rs S (α l)) S) ∧
    ∀ l Q, Clo (rs S (α l)) Q → ∃ l' ≥ l,
      (∃ g, Real (rs S (α l)) (rs S (α (l' + 1))) Q g) ∨ ¬ Leg (rs S (α l')) Q

/-- **Models**: countable, on an initial segment β of the ordinals; the laws hold, relations
reflect, and good points have certificates. -/
structure Mod (N : Str O) (β : O) : Prop where
  gd : Gd N
  E : ∀ x, x ∈ N.E ↔ x < β
  cnt : N.E.Countable
  cert : ∀ v ∈ N.G, Cert N v
  r1 : ∀ {a b}, N.R1 a b → Ref1 N a b
  r2 : ∀ {a b}, N.R2 a b → Refl2 N a b

theorem finset_bound {α : ℕ → O} (hα : StrictMono α) {v : O} (h : ∀ x < v, ∃ l, x < α l)
    (F : Finset O) (hF : ∀ x ∈ F, x < v) : ∃ l, ∀ x ∈ F, x < α l := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F _ ih =>
    obtain ⟨l, hl⟩ := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
    obtain ⟨k, hk⟩ := h a (hF a (Finset.mem_insert_self _ _))
    refine ⟨max l k, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hk.trans_le (hα.monotone (le_max_right _ _))
    · exact (hl x hx).trans_le (hα.monotone (le_max_left _ _))

theorem ord_wf (E : Set O) : E.WellFoundedOn (· < ·) :=
  (IsWellFounded.wf (r := ((· < ·) : O → O → Prop))).wellFoundedOn

theorem rs_gE {S : Str O} (hS : Gd S) (v : O) : ∀ c ∈ (rs S v).G, c ∈ (rs S v).E :=
  fun c hc => ⟨hS.gE c hc.1, hc.2⟩

theorem rs_gd {S : Str O} (hS : Gd S) {v : O} (h : Sub (rs S v) S) : Gd (rs S v) :=
  h.gd hS (rs_laws hS.laws v) (rs_gE hS v)

/-- **Lemma 3.** If the good points of S have certificates and all relations reflect, except
perhaps relation 1 from good points, then these reflect, too. -/
theorem good_reflect {S : Str O} {β : O} (hS : Gd S) (hE : ∀ x, x ∈ S.E ↔ x < β)
    (hC : ∀ v ∈ S.G, Cert S v) (h1 : ∀ {a b}, a ∉ S.G → S.R1 a b → Ref1 S a b)
    (h2 : ∀ {a b}, S.R2 a b → Refl2 S a b) : ∀ {a b}, S.R1 a b → Ref1 S a b := by
  have hK := hS.laws
  have key : ∀ b, Pt S.E b → ∀ c ∈ S.G, S.R1 c b → Ref1 S c b := by
    refine pt_induction (p := fun b => ∀ c ∈ S.G, S.R1 c b → Ref1 S c b) ?_
    intro b hb ih c hc hcb P hP g hg hgb ht H hH
    obtain ⟨F, hF⟩ := par_finite P
    have hcE := hS.gE c hc
    obtain ⟨α, hα, hα1, hα2, hα3, hα4⟩ := hC c hc
    obtain ⟨l, hl⟩ := finset_bound hα hα2 (F ∪ H) (by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hP x ((hF x).1 hx)
      · exact (hH x hx).2)
    have hFE : ∀ x ∈ F, x ∈ S.E := fun x hx => par_mem hK hg ((hF x).1 hx)
    have hclo : ∀ l' ≥ l, Clo (rs S (α l')) (tmpl S g P.tg F) := fun l' hl' =>
      tmpl_clo hK hg.mono hg.mem (fun x hx i => (hP x ((hF x).1 hx)).trans_le (hgb i).1)
        fun x hx => ⟨hFE x hx, (hl x (Finset.mem_union_left _ hx)).trans_le (hα.monotone hl')⟩
    obtain ⟨l', hl', ⟨g', h3, h4⟩ | h3⟩ := hα4 l _ (hclo l le_rfl)
    · have h5 : Rea S (tmpl S g P.tg F) id g' :=
        (rea_sub (hα3 (l' + 1)) hK (rs_laws hK _) (fun x hx => (hclo (l' + 1)
          (hl'.trans (Nat.le_succ _))).par x hx) h3.mem).2 h3
      refine ⟨g', rea_of_tmpl hg (fun i t h => mem_tg.2 ⟨i, h⟩) (fun x hx => (hF x).2 hx) h5,
        fun i => ⟨(h3.mem i).2.trans (hα1 _), fun x hx => h4 i x ⟨(hH x hx).1, ?_⟩⟩⟩
      exact hl x (Finset.mem_union_right _ hx)
    · refine absurd (fun e _ => ?_) h3
      have hpE : α l' ∈ S.E := (hE _).2 ((hα1 l').trans ((hE c).1 hcE))
      refine (legal_of_real (D := Iio b) (rs_gd hS (hα3 l')) (hα3 l') hK hS.g1 (ord_wf _)
        (isLowerSet_Iio b) ?_ (fun _ h => h2 h) (hclo l' hl')
        (g := g) ⟨tmpl_rea hg.mono hg.mem, Or.inr ⟨α l', hpE, fun h => lt_irrefl _ h.2,
          fun i => (hα1 l').trans_le (hgb i).1⟩⟩ (fun i => (hgb i).2) ?_).1
      · intro a b' _ hb' hab'
        by_cases ha : a ∈ S.G
        · exact ih b' (hK.s1 hab').2.1 hb' a ha hab'
        · exact h1 ha hab'
      · intro i t hit
        rcases (mem_tmpl1.1 hit).1 with h | ⟨j, rfl⟩
        · obtain ⟨i', h⟩ := mem_tg.1 h
          exact ht i' t h
        · exact (hgb j).2
  intro a b hab
  by_cases ha : a ∈ S.G
  · exact key b (hK.s1 hab).2.1 a ha hab
  · exact h1 ha hab

/-! ## Parts and wholes -/

theorem cert_sub {N S : Str O} (h : Sub N S) (hN : Gd N) (hS : Gd S) {v : O}
    (hv : ∀ x ∈ S.E, x < v → x ∈ N.E) : Cert N v ↔ Cert S v := by
  have h1 : ∀ α < v, rs N α = rs S α := fun α hα =>
    rs_eq h hN.laws hS.laws hN.gE hS.gE fun x hx hxα => hv x hx (hxα.trans hα)
  constructor
  · rintro ⟨α, h2, h3, h4, h5, h6⟩
    have h7 : ∀ l, rs N (α l) = rs S (α l) := fun l => h1 _ (h3 l)
    refine ⟨α, h2, h3, h4, fun l => h7 l ▸ (h5 l).trans h, fun l Q hQ => ?_⟩
    simp only [h7] at h6
    exact h6 l Q hQ
  · rintro ⟨α, h2, h3, h4, h5, h6⟩
    have h7 : ∀ l, rs S (α l) = rs N (α l) := fun l => (h1 _ (h3 l)).symm
    refine ⟨α, h2, h3, h4, fun l => h7 l ▸ (h5 l).of_le h hN.laws fun x hx =>
      hv x hx.1 (hx.2.trans (h3 l)), fun l Q hQ => ?_⟩
    simp only [h7] at h6
    exact h6 l Q hQ

/-- an initial part of a model is a model -/
theorem Mod.part {N S : Str O} {β γ : O} (hS : Mod S γ) (h : Sub N S) (hN : Laws N)
    (hG : ∀ c ∈ N.G, c ∈ N.E) (hE : ∀ x, x ∈ N.E ↔ x < β) : Mod N β := by
  have hg := h.gd hS.gd hN hG
  refine ⟨hg, hE, hS.cnt.mono h.sub, fun v hv => ?_, ?_, ?_⟩
  · refine (cert_sub h hg hS.gd fun x _ hxv => ?_).2 (hS.cert v ((h.g (hG v hv)).2 hv))
    exact (hE x).2 (hxv.trans ((hE v).1 (hG v hv)))
  · intro a b hab
    have := hN.s1 hab
    exact (ref1_sub h hS.gd.laws hN this.1 this.2.1).1 (hS.r1 ((h.r1 this.1 this.2.1).2 hab))
  · intro a b hab
    have := hN.s2 hab
    have h1 := hS.r2 ((h.r2 this.1 this.2.1).2 hab)
    exact ⟨(ref2_sub h hS.gd.laws hN this.1 this.2.1).1 h1.1,
      (up_sub h hS.gd.laws hN this.1 this.2.1 this.2.2).1 h1.2⟩

theorem Mod.rs {S : Str O} {γ : O} (hS : Mod S γ) {α : O} (h : Sub (rs S α) S) (hα : α ≤ γ) :
    Mod (RoadFree.rs S α) α :=
  hS.part h (rs_laws hS.gd.laws _) (rs_gE hS.gd _) fun x =>
    ⟨fun h => h.2, fun h => ⟨(hS.E x).2 (h.trans_le hα), h⟩⟩

/-! ## Collapse -/

theorem collapse {B : Type*} [LinearOrder B] {E : Set B} (hc : E.Countable)
    (hw : E.WellFoundedOn (· < ·)) : ∃ (h : B → O) (γ : O),
      (∀ x ∈ E, ∀ y ∈ E, x < y → h x < h y) ∧ ∀ o, (∃ x ∈ E, h x = o) ↔ o < γ := by
  classical
  have : Countable E := hc.to_subtype
  have hsm : Small.{0} E := Countable.toSmall E
  let σ : E ≃ Shrink.{0} E := @equivShrink E hsm
  let r : Shrink.{0} E → Shrink.{0} E → Prop := fun a b => (σ.symm a : B) < (σ.symm b : B)
  have hwf : WellFounded r := InvImage.wf σ.symm hw
  have hwo : IsWellOrder (Shrink.{0} E) r :=
    { wf := hwf
      trichotomous := by
        intro a b h1 h2
        have : (σ.symm a : B) = σ.symm b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
        exact σ.symm.injective (Subtype.ext this) }
  refine ⟨fun x => if hx : x ∈ E then Ordinal.typein r (σ ⟨x, hx⟩) else 0,
    Ordinal.type r, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [hx, hy, dif_pos]
    refine (Ordinal.typein_lt_typein r).2 ?_
    simpa [r] using hxy
  · intro o
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [hx, dif_pos]
      exact Ordinal.typein_lt_type r _
    · intro ho
      obtain ⟨a, ha⟩ := Ordinal.typein_surj r ho
      refine ⟨σ.symm a, (σ.symm a).2, ?_⟩
      simp only [Subtype.coe_prop, dif_pos, Subtype.coe_eta, Equiv.apply_symm_apply]
      exact ha

theorem free_gd {N : Str O} {Q : Tm O} {e} (hN : Gd N) (hQ : Sta N Q) : Gd (free N Q e) := by
  have hI := free_inv (e := e) hN hQ
  refine ⟨hI.laws, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hI.eo.2 (hN.gE x hx)
  · rintro _ l ⟨x, hx, rfl⟩ hl h; exact hI.gd hx hl h
  · rintro x _ ⟨y, hy, rfl⟩ h
    rcases io_or_iq x with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨x, hN.g2 hy ((hI.a1 (l := [y])).1 h), rfl⟩
    · exact absurd (single_lt_single.1 (hI.laws.s1 h).2.2) (not_lt.2 (io_lt_iq _ _).le)
  · rintro x _ ⟨y, hy, rfl⟩ h
    have hlow : ∀ z, z < io y → ∃ z', z = io z' := by
      intro z hz
      rcases io_or_iq z with h | ⟨q, rfl⟩
      · exact h
      · exact absurd hz (not_lt.2 (io_lt_iq _ _).le)
    obtain ⟨z, h1, h2, -⟩ := h ∅ (by simp [Bel])
    obtain ⟨x, rfl⟩ := hlow x ((hI.laws.s2 h1).2.2.trans h2)
    refine hI.a2.2 (hN.g3 hy fun H hH => ?_)
    classical
    obtain ⟨z, h1, h2, h3⟩ := h (H.image io) (by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨hI.eo.2 (hH u hu).1, io_lt.2 (hH u hu).2⟩)
    obtain ⟨z, rfl⟩ := hlow z h2
    exact ⟨z, hI.a2.1 h1, io_lt.1 h2, fun h hh => io_lt.1 (h3 _ (Finset.mem_image_of_mem _ hh))⟩

/-- **A legal template over a model is realized in a larger model**, with no new good points. -/
theorem Mod.extend {N : Str O} {β : O} (hN : Mod N β) {Q : Tm O} (hL : Leg N Q) :
    ∃ S γ g, Mod S γ ∧ Sub N S ∧ Real N S Q g ∧ ∀ x ∈ S.G, x ∈ N.G := by
  classical
  obtain ⟨e, he⟩ := exists_fair hN.cnt
  have hLe := hL e he
  have hQ := hLe.sta
  have hI := free_inv (e := e) hN.gd hQ
  have hKg := free_gd (e := e) hN.gd hQ
  let K := free N Q e
  have hcnt : K.E.Countable := by
    refine ((hN.cnt.image io).union (Set.countable_range (iq (A := O)))).mono ?_
    intro x hx
    rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨y, hI.eo.1 hx, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  obtain ⟨h, γ, hmono, hran⟩ := collapse hcnt hLe.wf
  have hle : ∀ x ∈ K.E, ∀ y ∈ K.E, h x = h y → x = y := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd hxy (hmono x hx y hy h1).ne
    · exact h1
    · exact absurd hxy (hmono y hy x hx h1).ne'
  -- the collapse is the identity on N
  have hid : ∀ x, x < β → h (io x) = x := by
    intro x
    induction x using WellFoundedLT.induction with | _ x ih =>
    intro hx
    have hxE : io x ∈ K.E := hI.eo.2 ((hN.E x).2 hx)
    rcases lt_trichotomy (h (io x)) x with h1 | h1 | h1
    · have h2 := ih _ h1 (h1.trans hx)
      have h3 := hle _ (hI.eo.2 ((hN.E _).2 (h1.trans hx))) _ hxE h2
      exact absurd (io_inj.1 h3) h1.ne
    · exact h1
    · obtain ⟨z, hz, hzx⟩ := (hran x).2 (h1.trans ((hran _).1 ⟨_, hxE, rfl⟩))
      have hlt : z < io x := by
        by_contra h2
        rcases (not_lt.1 h2).eq_or_lt with h3 | h3
        · rw [← h3] at hzx; exact h1.ne hzx.symm
        · have := hmono _ hxE z hz h3
          rw [hzx] at this
          exact lt_asymm this h1
      rcases io_or_iq z with ⟨y, rfl⟩ | ⟨q, rfl⟩
      · have hy := io_lt.1 hlt
        rw [ih y hy (hy.trans hx)] at hzx
        exact absurd hzx hy.ne
      · exact absurd hlt (not_lt.2 (io_lt_iq _ _).le)
  let h' : O → O ⊕ₗ ℚ := Function.invFunOn h K.E
  have hl : ∀ x ∈ K.E, h' (h x) = x := fun x hx =>
    hle _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) x hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  obtain ⟨hSL, hiso⟩ := push_iso (f := h) (f' := h') hI.laws hmono hl
  let S : Str O := push K h
  have hSE : ∀ x, x ∈ S.E ↔ x < γ := fun x => hran x
  have hNl : ∀ x ∈ N.E, h (io x) = x := fun x hx => hid x ((hN.E x).1 hx)
  have hNl' : ∀ x ∈ N.E, h' x = io x := fun x hx => by
    rw [← hl _ (hI.eo.2 hx), hNl x hx]
  have hlist : ∀ l, Pt N.E l → (l.map io).map h = l := by
    intro l hl
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => hNl x (hl.1 x hx)
  have hlist' : ∀ l, Pt N.E l → l.map h' = l.map io := fun l hl =>
    List.map_congr_left fun x hx => hNl' x (hl.1 x hx)
  have hSl : ∀ l, Pt S.E l → (l.map h').map h = l := by
    intro l hl
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => hiso.r x (hl.1 x hx)
  have hSG : ∀ x, x ∈ S.G ↔ x ∈ N.G := by
    intro x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hNl y (hN.gd.gE y hy)]; exact hy
    · intro hx; exact ⟨io x, ⟨x, hx, rfl⟩, hNl x (hN.gd.gE x hx)⟩
  have hSub : Sub N S := by
    refine ⟨fun x hx => ⟨io x, hI.eo.2 hx, hNl x hx⟩, fun x _ y hy hxy =>
      (hN.E x).2 (hxy.trans ((hN.E y).1 hy)), ?_, ?_, fun _ => hSG _, ?_⟩
    · intro x l hx hl'
      constructor
      · intro h1
        have h2 := hiso.c'.r1 h1
        rw [hNl' x hx, hlist' l hl'] at h2
        exact hI.a1.1 h2
      · intro h1
        have h2 := hiso.c.r1 (hI.a1.2 h1)
        rwa [hNl x hx, hlist l hl'] at h2
    · intro x y hx hy
      constructor
      · intro h1
        have h2 := hiso.c'.r2 h1
        rw [hNl' x hx, hNl' y hy] at h2
        exact hI.a2.1 h2
      · intro h1
        have h2 := hiso.c.r2 (hI.a2.2 h1)
        rwa [hNl x hx, hNl y hy] at h2
    · intro x l hx hxG h1
      have h2 := hiso.c'.r1 h1
      rw [hNl' x hx] at h2
      have h3 := (hI.laws.s1 h2).2.1
      have hK : Pt (io '' N.E ∪ {z | z ∈ K.E ∧ ∃ q, z = iq q}) (l.map h') := by
        refine h3.mono fun z hz => ?_
        rcases io_or_iq z with ⟨y, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨y, hI.eo.1 hz, rfl⟩
        · exact Or.inr ⟨hz, q, rfl⟩
      rcases pt_cases (fun z hz => hz.2) hK with ⟨m, h4, h5⟩ | ⟨z, ⟨-, q, rfl⟩, t, h4⟩
      · rw [← hSl l (hSL.s1 h1).2.1, h4, hlist m h5]; exact h5
      · rw [h4] at h2; exact absurd (hI.ng h2) hxG
  have hSgd : Gd S := by
    refine ⟨hSL, fun c hc => hSub.sub c (hN.gd.gE c ((hSG c).1 hc)), ?_, ?_, ?_⟩
    · intro c l hc hl' hcl
      have hcN := (hSG c).1 hc
      have hcE := hN.gd.gE c hcN
      have h1 : K.R1 (io c) (l.map h') := by
        refine hI.gd hcN (hl'.map hiso.c'.mono hiso.c'.mem) ?_
        have := map_lt_on (l := [c]) hiso.c'.mono (by simpa using hSub.sub c hcE) hl'.1 hcl
        simpa [hNl' c hcE] using this
      have h2 := hiso.c.r1 h1
      rwa [hNl c hcE, hSl l hl'] at h2
    · intro c g hg hcg
      have hgN := (hSG g).1 hg
      have hgE := hN.gd.gE g hgN
      have hcE : c ∈ N.E := hSub.ini c (hSL.s1 hcg).1 g hgE (single_lt_single.1 (hSL.s1 hcg).2.2)
      exact (hSG c).2 (hN.gd.g2 hgN ((hSub.r1 hcE (pt_single.2 hgE)).1 hcg))
    · intro x c hc hco
      have hcN := (hSG c).1 hc
      have hcE := hN.gd.gE c hcN
      have hlow : ∀ y, S.R2 x y → y < c → x ∈ N.E ∧ y ∈ N.E ∧ N.R2 x y := by
        intro y h1 h2
        have h3 := hSL.s2 h1
        have hy := hSub.ini y h3.2.1 c hcE h2
        have hx := hSub.ini x h3.1 y hy h3.2.2
        exact ⟨hx, hy, (hSub.r2 hx hy).1 h1⟩
      obtain ⟨y, h1, h2, -⟩ := hco ∅ (by simp [Bel])
      refine (hSub.r2 (hlow y h1 h2).1 hcE).2 (hN.gd.g3 hcN fun H hH => ?_)
      obtain ⟨y, h1, h2, h3⟩ := hco H fun z hz => ⟨hSub.sub z (hH z hz).1, (hH z hz).2⟩
      exact ⟨y, (hlow y h1 h2).2.2, h2, h3⟩
  have hcert : ∀ v ∈ S.G, Cert S v := by
    intro v hv
    have hvN := (hSG v).1 hv
    refine (cert_sub hSub hN.gd hSgd fun x _ hxv => ?_).1 (hN.cert v hvN)
    exact (hN.E x).2 (hxv.trans ((hN.E v).1 (hN.gd.gE v hvN)))
  have hr2 : ∀ {a b}, S.R2 a b → Refl2 S a b := by
    intro a b hab
    have h1 := hiso.c'.r2 hab
    have h2 := hSL.s2 hab
    rcases io_or_iq (h' b) with ⟨y, hy⟩ | ⟨u, hu⟩
    · -- both in N
      have hyE : y ∈ N.E := hI.eo.1 (hy ▸ hiso.c'.mem b h2.2.1)
      have hbN : b ∈ N.E := by
        have := hiso.r b h2.2.1
        rw [hy, hNl y hyE] at this
        exact this ▸ hyE
      have haN := hSub.ini a h2.1 b hbN h2.2.2
      have h3 := hN.r2 ((hSub.r2 haN hbN).1 hab)
      exact ⟨(ref2_sub hSub hSL hN.gd.laws haN hbN).2 h3.1,
        (up_sub hSub hSL hN.gd.laws haN hbN h2.2.2).2 h3.2⟩
    · rw [hu] at h1
      have h3 : Refl2 K (h' a) (h' b) := by
        rw [hu]
        rcases io_or_iq (h' a) with ⟨x, hx⟩ | ⟨q, hq⟩
        · rw [hx] at h1 ⊢
          exact ⟨hLe.ref h1, free_up_old hN.gd hQ he h1⟩
        · rw [hq] at h1 ⊢
          exact ⟨free_ref2 hN.gd hQ he h1, free_up hN.gd hQ he h1⟩
      exact ⟨iso_ref2 hiso hI.laws hSL hab h3.1, iso_up hiso hI.laws hSL hab h3.2⟩
  have hr1 : ∀ {a b}, a ∉ S.G → S.R1 a b → Ref1 S a b := by
    intro a b haG hab
    have h1 := hiso.c'.r1 hab
    have h2 := hSL.s1 hab
    rcases io_or_iq (h' a) with ⟨x, hx⟩ | ⟨q, hq⟩
    · have hxE : x ∈ N.E := hI.eo.1 (hx ▸ hiso.c'.mem a h2.1)
      have haN : a ∈ N.E := by
        have := hiso.r a h2.1
        rw [hx, hNl x hxE] at this
        exact this ▸ hxE
      have hbN := hSub.out haN (fun hh => haG ((hSG a).2 hh)) hab
      exact (ref1_sub hSub hSL hN.gd.laws haN hbN).2 (hN.r1 ((hSub.r1 haN hbN).1 hab))
    · refine iso_ref1 hiso hI.laws hSL h2.1 h2.2.1 ?_
      rw [hq] at h1 ⊢
      exact free_ref1 hN.gd hQ he h1
  have hmod : Mod S γ := ⟨hSgd, hSE, hcnt.image h, hcert,
    good_reflect hSgd hSE hcert hr1 hr2, hr2⟩
  -- the copy of Q
  have hstart : Rea K Q io w0 := by
    have h1 : Rea (st0 N Q) Q io w0 := by
      have hst := st0_laws hN.gd hQ
      refine ⟨w0_mono, fun i => Or.inr ⟨i, rfl⟩, fun i t ht => ?_, fun i j hij =>
        Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩), fun x i hx =>
        Or.inr (Or.inl ⟨x, i, rfl, rfl, x, Or.inl rfl, hx⟩)⟩
      have hc1 := hQ.clo.c1 ht
      refine ⟨⟨?_, ?_⟩, map_lt_on (l := [ir i]) (ev0_mono hQ) (ov_ir i) (ov_par ht) hc1.2,
        Or.inr ⟨i, t, rfl, ht, le_rfl⟩⟩
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        induction z using Lex.rec with | _ z =>
        rcases z with x | j
        · exact Or.inl ⟨x, hQ.clo.par x (Or.inr ⟨i, t, ht, hz⟩), rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rw [List.pairwise_map]
        refine hc1.1.imp_of_mem fun {a b} ha hb hab => ?_
        rcases (show b ≤ a from hab).lt_or_eq with h' | h'
        · exact (ev0_mono hQ b (ov_par ht b hb) a (ov_par ht a ha) h').le
        · rw [h']
    exact ⟨h1.mono, fun i => ⟨0, h1.mem i⟩, fun i t ht => ⟨0, h1.r1 i t ht⟩,
      fun i j hij => ⟨0, h1.r2 i j hij⟩, fun x i hx => ⟨0, h1.rx x i hx⟩⟩
  have hreal : Rea S Q (h ∘ io) (fun i => h (w0 i)) := rea_cov hiso.c hstart
  refine ⟨S, γ, fun i => h (w0 i), hmod, hSub, ⟨rea_congr (fun x hx => hNl x (hQ.clo.par x hx)) hreal,
    fun i x hx => ?_⟩, fun x hx => (hSG x).1 hx⟩
  have := hmono _ (hI.eo.2 hx) _ (hstart.mem i) (io_lt_w0 i x)
  rwa [hNl x hx] at this

end LogicUnity.CrossRepo.RoadFree
