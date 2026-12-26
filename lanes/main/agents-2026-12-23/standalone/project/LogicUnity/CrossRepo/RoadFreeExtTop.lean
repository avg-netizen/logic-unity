-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtTop; 454 of 490 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtClass

/-! # RoadFreeExtTop

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`Tp`, `top`, `Pre`, `Pre.lt`, `Pre.not_mem`, `top_sub`, `top_mod`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

/-! ## Relation 2 reflects along compositions -/

theorem ref2_trans {A : Type*} [LinearOrder A] {K : Str A} (hK : Laws K) {a h b : A}
    (hah : K.R2 a h) (hhb : K.R2 h b) (h1 : Ref2 K a h) (h2 : Ref2 K h b) : Ref2 K a b := by
  classical
  intro P hP g hg hgb H hH
  obtain ⟨F₀, hF₀⟩ := par_finite P
  have hahl := (hK.s2 hah).2.2
  have hex : ∃ k, ∀ i : Fin P.n, k ≤ (i : ℕ) → h ≤ g i := ⟨P.n, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  let k := Nat.find hex
  have hkU : ∀ i : Fin P.n, k ≤ (i : ℕ) → h ≤ g i := Nat.find_spec hex
  have hkL : ∀ i : Fin P.n, (i : ℕ) < k → g i < h := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    obtain ⟨j, hj, hj'⟩ := this
    exact (hg.mono.monotone (Fin.le_def.2 hj)).trans_lt hj'
  let g₂ : Fin (P.n - k) → A := fun j => g ⟨k + j, by omega⟩
  have hg₂ : StrictMono g₂ := fun i j hij => hg.mono (Fin.lt_def.2 (by
    have := Fin.lt_def.1 hij; simp only; omega))
  have hg₂h : ∀ j, h ≤ g₂ j := fun j => hkU _ (by simp)
  have hup : ∀ i : Fin P.n, k ≤ (i : ℕ) → ∃ j, g₂ j = g i := fun i hi =>
    ⟨⟨i - k, by omega⟩, by simp only [g₂]; congr 1; ext; simp; omega⟩
  let F : Finset A := F₀ ∪ (Finset.univ.filter fun i : Fin P.n => (i : ℕ) < k).image g
  have hFE : ∀ x ∈ F, x ∈ K.E ∧ x < h := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ⟨par_mem hK hg ((hF₀ x).1 hx), (hP x ((hF₀ x).1 hx)).trans hahl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hg.mem i, hkL i (Finset.mem_filter.1 hi).2⟩
  have hFp : ∀ x, P.Par x → x ∈ F := fun x hx => Finset.mem_union_left _ ((hF₀ x).2 hx)
  have hFl : ∀ i : Fin P.n, (i : ℕ) < k → g i ∈ F := fun i hi => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  let c : A ⊕ₗ Fin P.n → A ⊕ₗ Fin (P.n - k) := fun z => Sum.elim (fun x => il x)
    (fun i : Fin P.n => if hi : (i : ℕ) < k then il (g i) else ir ⟨i - k, by omega⟩) (ofLex z)
  have hc : ∀ z, ev id g₂ (c z) = ev id g z := by
    intro z
    induction z using Lex.rec with | _ z =>
    rcases z with x | i
    · rfl
    · by_cases hi : (i : ℕ) < k
      · simp [c, hi, ev]
      · simp only [c, ofLex_toLex, Sum.elim_inr, hi, dif_neg, not_false_eq_true, ev_ir]
        simp only [g₂]
        exact congrArg g (Fin.ext (by simp only; omega))
  let T : Finset (List (A ⊕ₗ Fin (P.n - k))) := P.P1.image fun p => p.2.map c
  obtain ⟨w, ⟨hw, hwb⟩, hwm⟩ := h2 (tmpl K g₂ T F) (fun x hx => (hFE x (tmpl_par hx)).2) g₂
    (tmpl_rea hg₂ fun j => hg.mem _) (fun j => ⟨hg₂h j, (hgb _).2⟩) (insert a F) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [⟨(hK.s2 hah).1, hahl⟩, hFE x hx])
  change Fin (P.n - k) → A at w
  -- the map that moves the upper points
  let θ : A → A := fun v => if hv : ∃ j, g₂ j = v then w hv.choose else v
  have hθ1 : ∀ j, θ (g₂ j) = w j := by
    intro j
    have hv : ∃ j', g₂ j' = g₂ j := ⟨j, rfl⟩
    simp only [θ, dif_pos hv]
    exact congrArg w (hg₂.injective hv.choose_spec)
  have hθ2 : ∀ v < h, θ v = v := by
    intro v hv
    have : ¬ ∃ j, g₂ j = v := by rintro ⟨j, rfl⟩; exact absurd hv (not_lt.2 (hg₂h j))
    simp only [θ, dif_neg this]
  let W : Set A := {v | v ∈ F ∨ ∃ j, g₂ j = v}
  have hθm : ∀ x ∈ W, ∀ y ∈ W, x < y → θ x < θ y := by
    rintro x (hx | ⟨i, rfl⟩) y (hy | ⟨j, rfl⟩) hxy
    · rwa [hθ2 x (hFE x hx).2, hθ2 y (hFE y hy).2]
    · rw [hθ2 x (hFE x hx).2, hθ1]; exact (hwb j).2 x (Finset.mem_insert_of_mem hx)
    · exact absurd ((hg₂h i).trans_lt hxy) (not_lt.2 (hFE y hy).2.le)
    · rw [hθ1, hθ1]; exact hw.mono (hg₂.lt_iff_lt.1 hxy)
  have hgW : ∀ i, g i ∈ W := fun i => by
    rcases lt_or_ge (i : ℕ) k with hi | hi
    exacts [Or.inl (hFl i hi), Or.inr (hup i hi)]
  have hθh : ∀ x ∈ W, θ x < h := by
    rintro x (hx | ⟨i, rfl⟩)
    · rw [hθ2 x (hFE x hx).2]; exact (hFE x hx).2
    · rw [hθ1]; exact (hwb i).1
  have hθE : ∀ x ∈ W, θ x ∈ K.E := by
    rintro x (hx | ⟨i, rfl⟩)
    · rw [hθ2 x (hFE x hx).2]; exact (hFE x hx).1
    · rw [hθ1]; exact hw.mem i
  have hrea : Rea K P id (fun i => θ (g i)) := by
    refine ⟨fun i j hij => hθm _ (hgW i) _ (hgW j) (hg.mono hij), fun i => hθE _ (hgW i),
      fun i t ht => ?_, fun i j hij => ?_, fun x i hx => ?_⟩
    · have hR := hg.r1 i t ht
      have hs := hK.s1 hR
      have hWt : ∀ e ∈ t.map (ev id g), e ∈ W := by
        intro e he
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
        induction z using Lex.rec with | _ z =>
        rcases z with x | j
        exacts [Or.inl (hFp x (Or.inr ⟨i, t, ht, hz⟩)), hgW j]
      have e1 : (t.map (ev id g)).map θ = t.map (ev id fun i => θ (g i)) :=
        map_ev (fun x hx => hθ2 x ((hP x (Or.inr ⟨i, t, ht, hx⟩)).trans hahl)) fun _ => rfl
      rw [← e1]
      rcases lt_or_ge (i : ℕ) k with hi | hi
      · rw [hθ2 _ (hkL i hi)]
        by_cases h' : t.map (ev id g) < [h]
        · have h3 := hs.2.1.lt_of_lt_single h'
          have : (t.map (ev id g)).map θ = t.map (ev id g) := by
            conv_rhs => rw [← List.map_id (t.map (ev id g))]
            exact List.map_congr_left fun x hx => hθ2 x (h3 x hx)
          rwa [this]
        · have h3 := hK.btw hR (pt_single.2 (hK.s2 hah).2.1) (single_lt_single.2 (hkL i hi))
            (not_lt.1 h')
          have h4 : Pt W (t.map (ev id g)) := ⟨hWt, hs.2.1.2⟩
          refine hK.btw h3 (h4.map hθm hθE) ?_ (le_of_lt ?_)
          · have := map_lt_on (l := [g i]) hθm (by simpa using hgW i) hWt hs.2.2
            simpa [hθ2 _ (hkL i hi)] using this
          · refine lt_single.2 fun e l he => ?_
            have : e ∈ (t.map (ev id g)).map θ := by rw [he]; simp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
            exact hθh x (hWt x hx)
      · obtain ⟨j, hj⟩ := hup i hi
        rw [← hj, hθ1]
        have h3 : (j, t.map c) ∈ (tmpl K g₂ T F).P1 := by
          refine mem_tmpl1.2 ⟨Or.inl (Finset.mem_image.2 ⟨(i, t), ht, rfl⟩), fun x hx => ?_, ?_⟩
          · obtain ⟨z, hz, hz'⟩ := List.mem_map.1 hx
            induction z using Lex.rec with | _ z =>
            rcases z with y | m
            · have : y = x := Sum.inl.inj (toLex.injective hz')
              exact this ▸ hFp y (Or.inr ⟨i, t, ht, hz⟩)
            · by_cases hm : (m : ℕ) < k
              · simp only [c, ofLex_toLex, Sum.elim_inr, hm, dif_pos] at hz'
                have : g m = x := Sum.inl.inj (toLex.injective hz')
                exact this ▸ hFl m hm
              · simp only [c, ofLex_toLex, Sum.elim_inr, hm, dif_neg, not_false_eq_true] at hz'
                exact absurd (toLex.injective hz') Sum.inr_ne_inl
          · rw [List.map_map, hj]
            have : (ev id g₂ ∘ c) = ev id g := funext hc
            rw [this]; exact hR
        have h4 : K.R1 (w j) ((t.map c).map (ev id w)) := hw.r1 j _ h3
        have e2 : (t.map c).map (ev id w) = (t.map (ev id g)).map θ := by
          have e3 : ((t.map c).map (ev id g₂)).map θ = (t.map c).map (ev id w) := by
            refine map_ev (fun x hx => hθ2 x ?_) hθ1
            exact (hFE x ((mem_tmpl1.1 h3).2.1 x hx)).2
          rw [← e3, List.map_map, List.map_map, List.map_map]
          exact List.map_congr_left fun z _ => by simp [hc]
        rwa [e2] at h4
    · have hR := hg.r2 i j hij
      have hlt := (hK.s2 hR).2.2
      rcases lt_or_ge (j : ℕ) k with hj | hj
      · rwa [hθ2 _ (hkL j hj), hθ2 _ (hlt.trans (hkL j hj))]
      · obtain ⟨j', hj'⟩ := hup j hj
        rcases lt_or_ge (i : ℕ) k with hi | hi
        · rw [← hj', hθ1, hθ2 _ (hkL i hi)]
          exact hw.rx _ j' (mem_tmplx.2 ⟨hFl i hi, hj' ▸ hR⟩)
        · obtain ⟨i', hi'⟩ := hup i hi
          rw [← hj', ← hi', hθ1, hθ1]
          exact hw.r2 i' j' (mem_tmpl2.2 (by rw [hj', hi']; exact hR))
    · have hR := hg.rx x i hx
      rcases lt_or_ge (i : ℕ) k with hi | hi
      · rwa [hθ2 _ (hkL i hi)]
      · obtain ⟨j, hj⟩ := hup i hi
        rw [← hj, hθ1]
        exact hw.rx _ j (mem_tmplx.2 ⟨hFp x (Or.inl ⟨i, hx⟩), hj ▸ hR⟩)
  have hge : ∀ i, a ≤ θ (g i) := by
    intro i
    rcases lt_or_ge (i : ℕ) k with hk | hk
    · rw [hθ2 _ (hkL i hk)]; exact (hgb i).1
    · obtain ⟨j, hj⟩ := hup i hk
      rw [← hj, hθ1]
      exact ((hwb j).2 a (Finset.mem_insert_self _ _)).le
  obtain ⟨g', h3, h4⟩ := h1 P hP _ hrea (fun i => ⟨hge i, hθh _ (hgW i)⟩) H hH
  refine ⟨g', h3, fun i hi => h4 i ?_⟩
  have hhE := (hK.s2 hah).2.1
  rcases lt_or_ge (i : ℕ) k with hk | hk
  · rw [hθ2 _ (hkL i hk)]
    exact hK.btw hi (pt_single.2 hhE) (single_lt_single.2 (hkL i hk))
      (single_le_single.2 (hK.s2 hhb).2.2.le)
  · obtain ⟨j, hj⟩ := hup i hk
    rw [← hj, hθ1]
    exact hwm j (hj ▸ hi)

/-! ## The new top -/

/-- relation 2 from x to the new top -/
def Tp (N : Str O) (β : O) (X : Finset O) (x : O) : Prop :=
  (∀ z < β, ∃ y, N.R2 x y ∧ z < y) ∨ ∃ h ∈ X, x = h ∨ N.R2 x h

/-- N with a new good point β on top -/
def top (N : Str O) (β : O) (X : Finset O) : Str O where
  E := {x | x ∈ N.E ∨ x = β}
  R1 x l := N.R1 x l ∨ ((x ∈ N.G ∨ x = β) ∧ Pt {x | x ∈ N.E ∨ x = β} l ∧ [β] ≤ l ∧ [x] < l)
  R2 x y := N.R2 x y ∨ (y = β ∧ Tp N β X x)
  G := {x | x ∈ N.G ∨ x = β}

/-- the conditions for a new top: the points in X are good and related (2) to all later good
points; N has a certificate at β; and each h ∈ X was itself put on top of a model with `Star`. -/
structure Pre (N : Str O) (β : O) (X : Finset O) : Prop where
  mod : Mod N β
  cert : Cert N β
  good : ∀ h ∈ X, h ∈ N.G
  rel : ∀ h ∈ X, ∀ g ∈ N.G, h < g → N.R2 h g
  star : ∀ h ∈ X, ∃ T' X' N', Mod N' h ∧ Kl T' X' N ∧ Sub T' N' ∧ Sub N' N ∧ Star T' X' N' h

section top

variable {N : Str O} {β : O} {X : Finset O} (hp : Pre N β X)

include hp

theorem Pre.lt {x} (hx : x ∈ N.E) : x < β := (hp.mod.E x).1 hx

theorem Pre.not_mem : β ∉ N.E := fun h => lt_irrefl _ (hp.lt h)

/-- the source of a relation 2 to the top is good -/
theorem Pre.tp_good {x} (hx : Tp N β X x) : x ∈ N.G := by
  have hN := hp.mod.gd
  rcases hx with h | ⟨h, hh, rfl | h1⟩
  · obtain ⟨α, h1, h2, h3, h4, -⟩ := hp.cert
    obtain ⟨y, h5, -⟩ := h _ (h2 0)
    have hxE := (hN.laws.s2 h5).1
    obtain ⟨l, hl⟩ := h3 x (hp.lt hxE)
    obtain ⟨y, h6, h7⟩ := h _ (h2 l)
    by_contra hG
    have := (h4 l).out (x := x) ⟨hxE, hl⟩ (fun h => hG h.1) (hN.laws.sub h6)
    exact lt_asymm h7 (pt_single.1 this).2
  · exact hp.good _ hh
  · exact hN.g2 (hp.good h hh) (hN.laws.sub h1)

theorem Pre.pt_top {l : List O} (hl : Pt {x | x ∈ N.E ∨ x = β} l) (h : ¬ [β] ≤ l) : Pt N.E l := by
  refine ⟨fun e he => ?_, hl.2⟩
  rcases hl.1 e he with h1 | h1
  · exact h1
  · exact absurd h1 (hl.lt_of_lt_single (not_le.1 h) e he).ne

theorem Pre.pt_lt {l : List O} (hl : Pt N.E l) : ¬ [β] ≤ l := by
  rw [not_le, lt_single]
  rintro h t rfl
  exact hp.lt (hl.1 h (by simp))

theorem top_laws : Laws (top N β X) := by
  have hN := hp.mod.gd
  have hL := hN.laws
  have hEG : ∀ {x}, (x ∈ N.G ∨ x = β) → x ∈ N.E ∨ x = β := fun h => h.imp (hN.gE _) id
  have hle : ∀ {x}, (x ∈ N.E ∨ x = β) → x ≤ β := by
    rintro x (h | rfl)
    exacts [(hp.lt h).le, le_rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l (h | ⟨h1, h2, -, h4⟩)
    · have := hL.s1 h
      exact ⟨Or.inl this.1, this.2.1.mono fun _ => Or.inl, this.2.2⟩
    · exact ⟨hEG h1, h2, h4⟩
  · rintro x y (h | ⟨rfl, h⟩)
    · have := hL.s2 h
      exact ⟨Or.inl this.1, Or.inl this.2.1, this.2.2⟩
    · have := hN.gE x (hp.tp_good h)
      exact ⟨Or.inl this, Or.inr rfl, hp.lt this⟩
  · rintro x l t h hl hx hlt
    by_cases hβ : [β] ≤ l
    · rcases h with h | ⟨h1, h2, h3, h4⟩
      · exact absurd (hβ.trans hlt) (hp.pt_lt (hL.s1 h).2.1)
      · exact Or.inr ⟨h1, hl, hβ, hx⟩
    · have hl' := hp.pt_top hl hβ
      rcases h with h | ⟨h1 | rfl, h2, h3, h4⟩
      · exact Or.inl (hL.btw h hl' hx hlt)
      · exact Or.inl (hN.g1 h1 hl' hx)
      · exact absurd hx.le hβ
  · rintro x y (h | ⟨rfl, h⟩)
    · exact Or.inl (hL.sub h)
    · have h1 := hp.tp_good h
      exact Or.inr ⟨Or.inl h1, pt_single.2 (Or.inr rfl), le_rfl, single_lt_single.2 (hp.lt (hN.gE x h1))⟩
  · rintro x y l h h'
    have hxy : [x] < [y] := by
      rcases h with h | h
      exacts [(hL.s1 h).2.2, h.2.2.2]
    rcases h' with h' | ⟨h1, h2, h3, h4⟩
    · have hy := (hL.s1 h').1
      rcases h with h | ⟨-, -, h, -⟩
      · exact Or.inl (hL.tr1 h h')
      · exact absurd (single_le_single.1 h) (not_le.2 (hp.lt hy))
    · refine Or.inr ⟨?_, h2, h3, hxy.trans h4⟩
      rcases h with h | h
      · have hy := pt_single.1 (hL.s1 h).2.1
        rcases h1 with h1 | rfl
        · exact Or.inl (hN.g2 h1 h)
        · exact absurd hy hp.not_mem
      · exact h.1
  · rintro x y z (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
    · exact Or.inl (hL.tr2 h h')
    · refine Or.inr ⟨rfl, ?_⟩
      rcases h' with h' | ⟨h1, h2, rfl | h3⟩
      · refine Or.inl fun z hz => ?_
        obtain ⟨w, h3, h4⟩ := h' z hz
        exact ⟨w, hL.tr2 h h3, h4⟩
      · exact Or.inr ⟨_, h2, Or.inr h⟩
      · exact Or.inr ⟨h1, h2, Or.inr (hL.tr2 h h3)⟩
    · exact absurd (hL.s2 h').1 hp.not_mem
    · exact absurd (hN.gE _ (hp.tp_good h')) hp.not_mem
  · rintro x y z (h | ⟨rfl, h⟩) h' hxy
    · have hz := (hL.s2 h).2.1
      rcases h' with h' | ⟨-, -, h', -⟩
      · exact Or.inl (hL.mix h h' hxy)
      · exact absurd (single_le_single.1 h') (not_le.2 (hp.lt hz))
    · rcases h' with h' | ⟨h1, -, -, h4⟩
      · exact absurd (pt_single.1 (hL.s1 h').2.1) hp.not_mem
      · have hyβ := single_lt_single.1 h4
        have hy : y ∈ N.G := h1.resolve_right hyβ.ne
        refine Or.inl ?_
        rcases h with h | ⟨h2, h3, rfl | h5⟩
        · obtain ⟨w, h5, h6⟩ := h y hyβ
          exact hL.mix h5 (hN.g1 hy (pt_single.2 (hL.s2 h5).2.1) (single_lt_single.2 h6)) hxy
        · exact hp.rel _ h3 y hy hxy
        · rcases lt_trichotomy y h2 with h6 | rfl | h6
          · exact hL.mix h5 (hN.g1 hy (pt_single.2 (hL.s2 h5).2.1) (single_lt_single.2 h6)) hxy
          · exact h5
          · exact hL.tr2 h5 (hp.rel _ h3 y hy h6)

theorem top_sub : Sub N (top N β X) := by
  have hN := hp.mod.gd
  refine ⟨fun x hx => Or.inl hx, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | rfl) y hy hxy
    exacts [hx, absurd hxy (not_lt.2 (hp.lt hy).le)]
  · exact fun {x l} _ hl => ⟨fun h => h.resolve_right fun h => hp.pt_lt hl h.2.2.1, Or.inl⟩
  · exact fun {x y} _ hy => ⟨fun h => h.resolve_right fun h => hp.not_mem (h.1 ▸ hy), Or.inl⟩
  · exact fun {x} hx => ⟨fun h => h.resolve_right fun h => hp.not_mem (h ▸ hx), Or.inl⟩
  · rintro x l hx hG (h | ⟨h, -⟩)
    · exact (hN.laws.s1 h).2.1
    · exact absurd (h.resolve_right fun h => hp.not_mem (h ▸ hx)) hG

theorem top_gd : Gd (top N β X) := by
  have hN := hp.mod.gd
  have hS := top_laws hp
  refine ⟨hS, fun c h => h.imp (hN.gE _) id, ?_, ?_, ?_⟩
  · intro c l hc hl hcl
    by_cases hβ : [β] ≤ l
    · exact Or.inr ⟨hc, hl, hβ, hcl⟩
    · rcases hc with hc | rfl
      · exact Or.inl (hN.g1 hc (hp.pt_top hl hβ) hcl)
      · exact absurd hcl.le hβ
  · rintro c g hg (h | h)
    · refine Or.inl (hN.g2 (hg.resolve_right fun e => ?_) h)
      exact hp.not_mem (e ▸ pt_single.1 (hN.laws.s1 h).2.1)
    · exact h.1
  · rintro x c hc h
    rcases hc with hc | rfl
    · have hcE := hN.gE c hc
      have hlow : ∀ y, (top N β X).R2 x y → y < c → N.R2 x y := by
        rintro y (h1 | ⟨rfl, -⟩) hy
        exacts [h1, absurd hy (not_lt.2 (hp.lt hcE).le)]
      refine Or.inl (hN.g3 hc fun H hH => ?_)
      obtain ⟨y, h1, h2, h3⟩ := h H fun z hz => ⟨Or.inl (hH z hz).1, (hH z hz).2⟩
      exact ⟨y, hlow y h1 h2, h2, h3⟩
    · refine Or.inr ⟨rfl, Or.inl fun z hz => ?_⟩
      obtain ⟨y, h1, h2, h3⟩ := h {z} fun w hw => by
        rw [Finset.mem_singleton.1 hw]; exact ⟨Or.inl ((hp.mod.E z).2 hz), hz⟩
      exact ⟨y, h1.resolve_right fun h => h2.ne h.1, h3 z (Finset.mem_singleton_self z)⟩

/-- relation 2 reflects at the points of X, by `Star` -/
theorem top_star {h : O} (hh : h ∈ X) : Refl2 (top N β X) h β := by
  have hN := hp.mod.gd
  have hsub := top_sub hp
  have hS := top_laws hp
  have hSg := top_gd hp
  have hhE := hN.gE h (hp.good h hh)
  have hhβ := hp.lt hhE
  obtain ⟨T', X', N', hN', hK, hTN', hs, hst⟩ := hp.star h hh
  have hs' := hs.trans hsub
  constructor
  · intro P hP g hg hgb H hH
    have hgN : ∀ i, g i ∈ N.E := fun i => (hp.mod.E _).2 (hgb i).2
    have hPN' : ∀ x, P.Par x → x ∈ N'.E := fun x hx => (hN'.E x).2 (hP x hx)
    have hg1 : Rea N P id g := (rea_sub hsub hS hN.laws (fun x hx => hs.sub x (hPN' x hx)) hgN).1 hg
    obtain ⟨g', h1, h2, h3⟩ := hst.dn N hK hs P hPN' g hg1 (fun i => (hgb i).1) H
      fun x hx => (hN'.E x).2 (hH x hx).2
    refine ⟨g', ⟨h1.sub_up hs' hN'.gd.laws, fun i => ⟨(hN'.E _).1 (h1.mem i), h2 i⟩⟩, fun i hi => ?_⟩
    have h4 : g i ∈ N.G := (hSg.g2 (Or.inr rfl) hi).resolve_right (hgb i).2.ne
    have h5 := (hs'.g (h1.mem i)).2 (h3 i h4)
    exact hSg.g1 h5 (pt_single.2 (hsub.sub h hhE)) (single_lt_single.2 ((hN'.E _).1 (h1.mem i)))
  · intro P hP hco
    obtain ⟨y, F, hF, hclo, hcoF, hback⟩ := cof_full hS hP hco
    have hPh : ∀ x, (tmpl (top N β X) y P.tg F).Par x → x < h := fun x hx => (hF x (tmpl_par hx)).2
    have hN'S : ∀ x, x ∈ N'.E → x < h := fun x hx => (hN'.E x).1 hx
    -- closed over each part that contains F
    have hcl : ∀ {M : Str O}, Sub M (top N β X) → (∀ x ∈ F, x ∈ M.E) →
        Clo M (tmpl (top N β X) y P.tg F) := by
      intro M hM hFM
      have hpar : ∀ x, (tmpl (top N β X) y P.tg F).Par x → x ∈ M.E := fun x hx => hFM x (tmpl_par hx)
      have hV : ∀ {x i}, x ∈ M.E → Via (top N β X) (tmpl (top N β X) y P.tg F) x i →
          Via M (tmpl (top N β X) y P.tg F) x i := by
        rintro x i hx ⟨x', h1, h2⟩
        exact ⟨x', h1.imp id (hM.r2 hx (hpar x' (Or.inl ⟨i, h2⟩))).1, h2⟩
      exact ⟨hpar, hclo.c1, hclo.c2, hclo.c3, hclo.c4, hclo.c5,
        fun h1 h2 => hV (hpar _ (Or.inl ⟨_, h1⟩)) (hclo.c7 h1 h2),
        fun h1 h2 h3 h4 => hV (hpar _ (Or.inl ⟨_, h1⟩)) (hclo.c8 h1 h2 h3 h4)⟩
    have hFN' : ∀ x ∈ F, x ∈ N'.E := fun x hx => (hN'.E x).2 (hF x hx).2
    have hleg := hst.up _ (hcl hs' hFN') (by
      intro H hH
      obtain ⟨g, h1, h2⟩ := hcoF H fun x hx => ⟨hs'.sub x (hH x hx), hN'S x (hH x hx)⟩
      refine ⟨g, (rea_sub hs' hS hN'.gd.laws (fun x hx => hFN' x (tmpl_par hx))
        fun i => (hN'.E _).2 (h2 i).1).1 h1, fun i => (h2 i).2⟩)
    obtain ⟨α, h1, h2, h3, h4, h5⟩ := hp.cert
    intro H hH
    obtain ⟨l, hl⟩ := finset_bound h1 h3 (insert h H) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hhβ, (hH x hx).2])
    have hlh := hl h (Finset.mem_insert_self _ _)
    have hFl : ∀ l' ≥ l, ∀ x ∈ F, x ∈ (rs N (α l')).E := fun l' hl' x hx =>
      ⟨hs.sub x (hFN' x hx), (hF x hx).2.trans (hlh.trans_le (h1.monotone hl'))⟩
    obtain ⟨l', hl', ⟨g, h6, h7⟩ | h6⟩ := h5 l _ (hcl ((h4 l).trans hsub) (hFl l le_rfl))
    · have h8 := h6.sub_up ((h4 (l' + 1)).trans hsub) (rs_laws hN.laws _)
      refine ⟨g, hback _ _ _ h8, fun i => ⟨(h6.mem i).2.trans (h2 _), fun x hx => h7 i x ?_⟩⟩
      have hx1 := hl x (Finset.mem_insert_of_mem hx)
      exact ⟨(hp.mod.E x).2 (hH x hx).2, hx1⟩
    · refine absurd (hleg (rs N (α l')) ?_ ?_) h6
      · refine ⟨⟨_, hp.mod.rs (h4 l') (h2 l').le⟩, ?_, ?_⟩
        · refine hK.2.1.of_le (h4 l') (rs_laws hN.laws _) fun x hx => ?_
          have hx1 := hTN'.sub x hx
          exact ⟨hs.sub x hx1, (hN'S x hx1).trans (hlh.trans_le (h1.monotone hl'))⟩
        · intro a ha g hg hag
          exact ⟨hK.2.2 a ha g hg.1 hag, hg.2⟩
      · refine hs.of_le (h4 l') (rs_laws hN.laws _) fun x hx => ?_
        exact ⟨hs.sub x hx, (hN'S x hx).trans (hlh.trans_le (h1.monotone hl'))⟩

theorem top_r2 {a b : O} (hab : (top N β X).R2 a b) : Refl2 (top N β X) a b := by
  have hN := hp.mod.gd
  have hsub := top_sub hp
  have hS := top_laws hp
  have hin : ∀ {a b}, N.R2 a b → Refl2 (top N β X) a b := by
    intro a b hab
    have := hN.laws.s2 hab
    exact ⟨(ref2_sub hsub hS hN.laws this.1 this.2.1).2 (hp.mod.r2 hab).1,
      (up_sub hsub hS hN.laws this.1 this.2.1 this.2.2).2 (hp.mod.r2 hab).2⟩
  have hab' := hab
  rcases hab with hab | ⟨rfl, h | ⟨h, hh, rfl | h1⟩⟩
  · exact hin hab
  · constructor
    · intro P hP g hg hgb H hH
      obtain ⟨α, h1, h2, h3, -, -⟩ := hp.cert
      classical
      obtain ⟨l, hl⟩ := finset_bound h1 h3 (Finset.univ.image g) (by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hgb i).2)
      obtain ⟨y, hy, hy'⟩ := h _ (h2 l)
      have hgy : ∀ i, g i < y := fun i =>
        (hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans hy'
      have hyE := (hN.laws.s2 hy).2.1
      obtain ⟨g', h4, h5⟩ := (hin hy).1 P hP g hg (fun i => ⟨(hgb i).1, hgy i⟩) H hH
      exact ⟨g', h4, fun i hi => h5 i (hS.btw hi (pt_single.2 (Or.inl hyE))
        (single_lt_single.2 (hgy i)) (single_le_single.2 (hp.lt hyE).le))⟩
    · intro P hP hco H hH
      obtain ⟨α, h1, h2, h3, -, -⟩ := hp.cert
      obtain ⟨l, hl⟩ := finset_bound h1 h3 H fun x hx => (hH x hx).2
      obtain ⟨y, hy, hy'⟩ := h _ (h2 l)
      have hyβ := hp.lt (hN.laws.s2 hy).2.1
      obtain ⟨g, h4, h5⟩ := (hin hy).2 P hP hco H fun x hx => ⟨(hH x hx).1, (hl x hx).trans hy'⟩
      exact ⟨g, h4, fun i => ⟨(h5 i).1.trans hyβ, (h5 i).2⟩⟩
  · exact top_star hp hh
  · have h2 := top_star hp hh
    have h3 : (top N b X).R2 h b := Or.inr ⟨rfl, Or.inr ⟨h, hh, Or.inl rfl⟩⟩
    exact ⟨ref2_trans hS (Or.inl h1) h3 (hin h1).1 h2.1, fun P hP hco =>
      h2.2 P (fun x hx => (hP x hx).trans (hN.laws.s2 h1).2.2) ((hin h1).2 P hP hco)⟩

/-- **N with the new top is a model.** -/
theorem top_mod : Mod (top N β X) (Order.succ β) := by
  have hN := hp.mod.gd
  have hsub := top_sub hp
  have hS := top_laws hp
  have hSg := top_gd hp
  have hE : ∀ x, x ∈ (top N β X).E ↔ x < Order.succ β := by
    intro x
    rw [Order.lt_succ_iff, le_iff_lt_or_eq]
    exact or_congr_left (hp.mod.E x)
  have hC : ∀ v ∈ (top N β X).G, Cert (top N β X) v := by
    rintro v (hv | rfl)
    · refine (cert_sub hsub hN hSg ?_).1 (hp.mod.cert v hv)
      exact fun x _ hx => (hp.mod.E x).2 (hx.trans (hp.lt (hN.gE v hv)))
    · exact (cert_sub hsub hN hSg fun x _ hx => (hp.mod.E x).2 hx).1 hp.cert
  refine ⟨hSg, hE, ?_, hC, good_reflect hSg hE hC ?_ (top_r2 hp), top_r2 hp⟩
  · have : (top N β X).E = N.E ∪ {β} := rfl
    rw [this]; exact hp.mod.cnt.union (Set.countable_singleton _)
  · rintro a b ha (h | h)
    · have := hN.laws.s1 h
      exact (ref1_sub hsub hS hN.laws this.1 this.2.1).2 (hp.mod.r1 h)
    · exact absurd h.1 ha

end top

end LogicUnity.CrossRepo.RoadFree
