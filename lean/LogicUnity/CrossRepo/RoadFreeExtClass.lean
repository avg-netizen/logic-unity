import LogicUnity.CrossRepo.RoadFreeExtChain

/-!
# The class of extensions, agreement, and the limit N_i (section 2.4)
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

/-- **The class 𝕂**: models that extend T and in which each h ∈ X is related (2) to every later
good point. -/
def Kl (T : Str O) (X : Finset O) (N : Str O) : Prop :=
  (∃ β, Mod N β) ∧ Sub T N ∧ ∀ h ∈ X, ∀ g ∈ N.G, h < g → N.R2 h g

/-- Q is realized in N' above N, with the points in D good. -/
def RealD (N N' : Str O) (Q : Tm O) (D : Finset (Fin Q.n)) : Prop :=
  ∃ g, Real N N' Q g ∧ ∀ i ∈ D, g i ∈ N'.G

/-- **Agreement.** The set M of models agrees with the truth on two kinds of existence statements,
for each N in M: "some model of the class that extends N realizes Q above N, with the points in D
good", and "Q is illegal over some model of the class that extends N". -/
structure Agr (M : Set (Str O)) (T : Str O) (X : Finset O) : Prop where
  t1 : ∀ N ∈ M, Kl T X N → ∀ (Q : Tm O) (D : Finset (Fin Q.n)), (∀ x, Q.Par x → x ∈ N.E) →
    (∃ N', Kl T X N' ∧ Sub N N' ∧ RealD N N' Q D) →
      ∃ N' ∈ M, Kl T X N' ∧ Sub N N' ∧ RealD N N' Q D
  t2 : ∀ N ∈ M, Kl T X N → ∀ Q : Tm O, (∀ x, Q.Par x → x ∈ N.E) →
    (∃ N', Kl T X N' ∧ Sub N N' ∧ ¬ Leg N' Q) → ∃ N' ∈ M, Kl T X N' ∧ Sub N N' ∧ ¬ Leg N' Q

theorem Kl.ext {T : Str O} {X : Finset O} {N S : Str O} (h : Kl T X N) (hS : ∃ γ, Mod S γ)
    (hs : Sub N S) (hG : ∀ x ∈ S.G, x ∈ N.G) : Kl T X S := by
  obtain ⟨⟨β, hN⟩, h1, h2⟩ := h
  refine ⟨hS, h1.trans hs, fun x hx g hg hxg => ?_⟩
  have h3 := h2 x hx g (hG g hg) hxg
  have h4 := hN.gd.laws.s2 h3
  exact (hs.r2 h4.1 h4.2.1).2 h3

theorem RealD.up {N N₁ N₂ : Str O} {Q : Tm O} {D : Finset (Fin Q.n)} (h : RealD N N₁ Q D)
    (h1 : Laws N₁) (hs : Sub N₁ N₂) : RealD N N₂ Q D := by
  obtain ⟨g, ⟨h2, h3⟩, h4⟩ := h
  exact ⟨g, ⟨h2.sub_up hs h1, h3⟩, fun i hi => (hs.g (h2.mem i)).2 (h4 i hi)⟩

theorem mod_le {N S : Str O} {β γ : O} (hN : Mod N β) (hS : Mod S γ) (h : Sub N S) : β ≤ γ := by
  by_contra h'
  have h1 := h.sub γ ((hN.E γ).2 (not_le.1 h'))
  exact lt_irrefl _ ((hS.E γ).1 h1)

/-- illegal templates stay illegal -/
theorem illegal_up {N S : Str O} {β γ : O} (hN : Mod N β) (hS : Mod S γ) (h : Sub N S) {Q : Tm O}
    (hQ : Clo N Q) (hL : ¬ Leg N Q) : ¬ Leg S Q := by
  intro hS'
  rcases (mod_le hN hS h).lt_or_eq with h1 | rfl
  · exact hL (Leg.down hN hS h h1 hQ hS')
  · have : S = N := by
      have h2 := rs_part h hN.gd.laws hS.gd.laws hN.gd.gE hS.gd.gE hN.E
      have h3 := rs_part (Sub.rfl' hS.gd.laws) hS.gd.laws hS.gd.laws hS.gd.gE hS.gd.gE hS.E
      rw [← h2, h3]
    exact hL (this ▸ hS')

/-- tasks: a template with marks to realize (true), or to make illegal (false) -/
abbrev Tsk := (Σ Q : Tm O, Finset (Fin Q.n)) × Bool

/-- what one step of the chain achieves -/
structure Spec (T : Str O) (X : Finset O) (N : Str O) (t : Tsk) (S : Str O) : Prop where
  sub : Sub N S
  lt : ∃ z ∈ S.E, z ∉ N.E
  t1 : t.2 = true → (∀ x, t.1.1.Par x → x ∈ N.E) → (∃ N', Kl T X N' ∧ Sub N N' ∧ RealD N N' t.1.1 t.1.2) →
    RealD N S t.1.1 t.1.2
  t2 : t.2 = false → Clo N t.1.1 → (∃ N', Kl T X N' ∧ Sub N N' ∧ ¬ Leg N' t.1.1) →
    ¬ Leg S t.1.1

theorem spec_step {M : Set (Str O)} {T : Str O} {X : Finset O} (hA : Agr M T X) {N : Str O}
    (hN : N ∈ M) (hK : Kl T X N) (t : Tsk) : ∃ S ∈ M, Kl T X S ∧ Spec T X N t S := by
  -- one point more is always possible
  have grow : ∀ N ∈ M, Kl T X N → ∃ S ∈ M, Kl T X S ∧ Sub N S ∧ ∃ z ∈ S.E, z ∉ N.E := by
    intro N hN hK
    obtain ⟨β, hβ⟩ := hK.1
    obtain ⟨S, γ, g, hS, hs, hg, hG⟩ := hβ.extend (pt_leg hβ)
    obtain ⟨N', h1, h2, h3, g', h4, -⟩ := hA.t1 N hN hK pt ∅ (fun x hx => absurd hx (pt_par x))
      ⟨S, hK.ext ⟨γ, hS⟩ hs hG, hs, g, hg, by simp⟩
    refine ⟨N', h1, h2, h3, g' (0 : Fin 1), h4.1.mem (0 : Fin 1), fun h => ?_⟩
    exact lt_irrefl _ (h4.2 (0 : Fin 1) _ h)
  obtain ⟨⟨Q, D⟩, b⟩ := t
  cases b with
  | true =>
    by_cases h : (∀ x, Q.Par x → x ∈ N.E) ∧ ∃ N', Kl T X N' ∧ Sub N N' ∧ RealD N N' Q D
    · obtain ⟨N1, h1, h2, h3, h4⟩ := hA.t1 N hN hK Q D h.1 h.2
      obtain ⟨S, h5, h6, h7, z, h8, h9⟩ := grow N1 h1 h2
      obtain ⟨β, hβ⟩ := h2.1
      exact ⟨S, h5, h6, h3.trans h7, ⟨z, h8, fun h => h9 (h3.sub z h)⟩,
        fun _ _ _ => h4.up hβ.gd.laws h7, by simp⟩
    · obtain ⟨S, h5, h6, h7, z, h8, h9⟩ := grow N hN hK
      exact ⟨S, h5, h6, h7, ⟨z, h8, h9⟩, fun _ h1 h2 => absurd ⟨h1, h2⟩ h, by simp⟩
  | false =>
    by_cases h : (∀ x, Q.Par x → x ∈ N.E) ∧ ∃ N', Kl T X N' ∧ Sub N N' ∧ ¬ Leg N' Q
    · obtain ⟨N1, h1, h2, h3, h4⟩ := hA.t2 N hN hK Q h.1 h.2
      obtain ⟨S, h5, h6, h7, z, h8, h9⟩ := grow N1 h1 h2
      obtain ⟨β, hβ⟩ := h2.1
      obtain ⟨γ, hγ⟩ := h6.1
      exact ⟨S, h5, h6, h3.trans h7, ⟨z, h8, fun h => h9 (h3.sub z h)⟩, by simp,
        fun _ hQ _ => illegal_up hβ hγ h7 (hQ.sub h3) h4⟩
    · obtain ⟨S, h5, h6, h7, z, h8, h9⟩ := grow N hN hK
      exact ⟨S, h5, h6, h7, ⟨z, h8, h9⟩, by simp, fun _ hQ h' => absurd ⟨hQ.par, h'⟩ h⟩

/-- **What a point γ on top of N has for all models of the class that extend N**: patterns
realized above come down below γ, with good points to good points; and a pattern with copies
cofinally below γ is legal over all of them. -/
structure Star (T : Str O) (X : Finset O) (N : Str O) (γ : O) : Prop where
  dn : ∀ N', Kl T X N' → Sub N N' → ∀ P : Tm O, (∀ x, P.Par x → x ∈ N.E) → ∀ g, Rea N' P id g →
    (∀ i, γ ≤ g i) → ∀ H : Finset O, (∀ h ∈ H, h ∈ N.E) →
      ∃ g', Rea N P id g' ∧ (∀ i, ∀ h ∈ H, h < g' i) ∧ ∀ i, g i ∈ N'.G → g' i ∈ N.G
  up : ∀ P : Tm O, Clo N P →
    (∀ H : Finset O, (∀ h ∈ H, h ∈ N.E) → ∃ g, Rea N P id g ∧ ∀ i, ∀ h ∈ H, h < g i) →
      ∀ N', Kl T X N' → Sub N N' → Leg N' P

/-- **The limit N_i.** From a set M of models that agrees with the truth on the class, and N₀ in
M and in the class: a model of the class extending N₀, whose top has a certificate and the
property `Star`. -/
theorem exists_limit {M : Set (Str O)} {T : Str O} {X : Finset O} (hA : Agr M T X) {N₀ : Str O}
    (hN₀ : N₀ ∈ M) (hK₀ : Kl T X N₀) : ∃ N γ, Mod N γ ∧ Kl T X N ∧ Sub N₀ N ∧ Cert N γ ∧
      Star T X N γ ∧ ∃ z ∈ N.E, z ∉ N₀.E := by
  classical
  let 𝕏 := {N : Str O // N ∈ M ∧ Kl T X N}
  let tasks : 𝕏 → Set Tsk := fun N => {t | ∀ x, t.1.1.Par x → x ∈ N.1.E}
  have : Nonempty Tsk := ⟨(⟨pt, ∅⟩, true)⟩
  have hcount : ∀ N, (tasks N).Countable := by
    rintro ⟨N, hN, ⟨β, hβ⟩, hK⟩
    have h1 := tm_set_countable hβ.cnt
    have h2 : tasks ⟨N, hN, ⟨β, hβ⟩, hK⟩ ⊆ ⋃ P ∈ {P : Tm O | ∀ x, P.Par x → x ∈ N.E},
        range fun p : Finset (Fin P.n) × Bool => ((⟨P, p.1⟩, p.2) : Tsk) := by
      rintro ⟨⟨P, D⟩, b⟩ h
      exact Set.mem_biUnion (show P ∈ _ from h) ⟨(D, b), rfl⟩
    exact Set.Countable.mono h2 (h1.biUnion fun P _ => Set.countable_range _)
  obtain ⟨c, hc0, hcs, hct⟩ := fair_chain tasks hcount
    (fun N t S => Spec T X N.1 t S.1) (fun N t => by
      obtain ⟨S, h1, h2, h3⟩ := spec_step hA N.2.1 N.2.2 t
      exact ⟨⟨S, h1, h2⟩, h3⟩) ⟨N₀, hN₀, hK₀⟩
  let d : ℕ → Str O := fun n => (c n).1
  have hK : ∀ n, Kl T X (d n) := fun n => (c n).2.2
  choose β hβ using fun n => (hK n).1
  have hs : ∀ n, Sub (d n) (d (n + 1)) := fun n => (hcs n).choose_spec.sub
  have hmono : StrictMono β := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨z, h1, h2⟩ := (hcs n).choose_spec.lt
    refine lt_of_not_ge fun h => h2 (((hβ n).E z).2 ?_)
    exact (((hβ (n + 1)).E z).1 h1).trans_le h
  let N := lim d
  let γ : O := ⨆ n, β n
  have hbd : BddAbove (range β) := Ordinal.bddAbove_of_small
  have hγ : ∀ x, x < γ ↔ ∃ n, x < β n := fun x => lt_ciSup_iff hbd
  have hNm : Mod N γ := lim_mod hβ hs hγ
  have hsub := lim_sub hβ hs
  have hβγ : ∀ n, β n < γ := fun n => (hγ _).2 ⟨n + 1, hmono n.lt_succ_self⟩
  have hrs : ∀ n, rs N (β n) = d n := fun n =>
    rs_part (hsub n) (hβ n).gd.laws hNm.gd.laws (hβ n).gd.gE hNm.gd.gE (hβ n).E
  have hNK : Kl T X N := by
    refine ⟨⟨γ, hNm⟩, (hK 0).2.1.trans (hsub 0), ?_⟩
    rintro h hh g ⟨n, hg⟩ hhg
    exact ⟨n, (hK n).2.2 h hh g hg hhg⟩
  have hbound : ∀ H : Finset O, (∀ h ∈ H, h ∈ N.E) → ∃ n, ∀ h ∈ H, h ∈ (d n).E := by
    intro H hH
    obtain ⟨n, hn⟩ := finset_bound hmono (fun x hx => (hγ x).1 hx) H fun x hx => (hNm.E x).1 (hH x hx)
    exact ⟨n, fun x hx => ((hβ n).E x).2 (hn x hx)⟩
  refine ⟨N, γ, hNm, hNK, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · have : N₀ = d 0 := by simp [d, hc0]
    rw [this]; exact hsub 0
  · -- the certificate
    refine ⟨β, hmono, hβγ, fun x hx => (hγ x).1 hx, fun l => hrs l ▸ hsub l, ?_⟩
    intro l Q hQ
    simp only [hrs] at hQ ⊢
    obtain ⟨m, hm, hm'⟩ := hct l (⟨Q, ∅⟩, true) (fun x hx => hQ.par x hx)
    refine ⟨m, hm, ?_⟩
    by_cases hL : Leg (d m) Q
    · left
      obtain ⟨S, δ, g, hS, h1, h2, h3⟩ := (hβ m).extend hL
      obtain ⟨g', h4, -⟩ := hm'.t1 rfl (fun x hx =>
        (chain_sub hβ hs hm).sub x (hQ.par x hx)) ⟨S, (hK m).ext ⟨δ, hS⟩ h1 h3, h1, g, h2, by simp⟩
      exact ⟨g', h4.1, fun i x hx => h4.2 i x ((chain_sub hβ hs hm).sub x hx)⟩
    · exact Or.inr hL
  · -- downwards
    intro N' hN'K hNN' P hP g hg hgγ H hH
    obtain ⟨F, hF⟩ := par_finite P
    obtain ⟨n, hn⟩ := hbound (F ∪ H) fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx
      exacts [hP x ((hF x).1 hx), hH x hx]
    let D : Finset (Fin P.n) := Finset.univ.filter fun i => g i ∈ N'.G
    obtain ⟨m, hm, hm'⟩ := hct n (⟨P, D⟩, true)
      (fun x hx => hn x (Finset.mem_union_left _ ((hF x).2 hx)))
    obtain ⟨g', h4, h5⟩ := hm'.t1 rfl (fun x hx => (chain_sub hβ hs hm).sub x
      (hn x (Finset.mem_union_left _ ((hF x).2 hx)))) ⟨N', hN'K, (hsub m).trans hNN', g, ⟨hg, fun i x hx =>
      (((hβ m).E x).1 hx).trans ((hβγ m).trans_le (hgγ i))⟩,
      fun i hi => (Finset.mem_filter.1 hi).2⟩
    refine ⟨g', h4.1.sub_up (hsub (m + 1)) (hβ _).gd.laws, fun i h hh => ?_, fun i hi => ?_⟩
    · exact h4.2 i h ((chain_sub hβ hs hm).sub h (hn h (Finset.mem_union_right _ hh)))
    · exact ((hsub (m + 1)).g (h4.1.mem i)).2 (h5 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  · -- upwards
    intro P hP hco N' hN'K hNN'
    by_contra hL
    obtain ⟨F, hF⟩ := par_finite P
    obtain ⟨n, hn⟩ := hbound F fun x hx => hP.par x ((hF x).1 hx)
    have hPn : ∀ m ≥ n, Clo (d m) P := by
      intro m hm
      have hpar : ∀ x, P.Par x → x ∈ (d m).E := fun x hx =>
        (chain_sub hβ hs hm).sub x (hn x ((hF x).2 hx))
      have hV : ∀ {x i}, x ∈ (d m).E → Via N P x i → Via (d m) P x i := by
        rintro x i hx ⟨x', h1, h2⟩
        exact ⟨x', h1.imp id ((hsub m).r2 hx (hpar x' (Or.inl ⟨i, h2⟩))).1, h2⟩
      exact ⟨hpar, hP.c1, hP.c2, hP.c3, hP.c4, hP.c5,
        fun h1 h2 => hV (hpar _ (Or.inl ⟨_, h1⟩)) (hP.c7 h1 h2),
        fun h1 h2 h3 h4 => hV (hpar _ (Or.inl ⟨_, h1⟩)) (hP.c8 h1 h2 h3 h4)⟩
    obtain ⟨m, hm, hm'⟩ := hct n (⟨P, ∅⟩, false) (fun x hx => hn x ((hF x).2 hx))
    have h1 := hm'.t2 rfl (hPn m hm) ⟨N', hN'K, (hsub m).trans hNN', hL⟩
    -- but a copy above a point outside this stage makes it legal
    obtain ⟨g, h2, h3⟩ := hco {β (m + 1)} (by
      intro h hh
      rw [Finset.mem_singleton.1 hh]
      exact (hNm.E _).2 (hβγ _))
    refine h1 fun e _ => (legal_of_real (D := univ) (hβ (m + 1)).gd (hsub (m + 1)) hNm.gd.laws
      hNm.gd.g1 (ord_wf _) isLowerSet_univ (fun _ _ h => hNm.r1 h) (fun _ h => hNm.r2 h)
      (hPn (m + 1) (hm.trans m.le_succ)) (g := g) ⟨h2, Or.inr ⟨β (m + 1), (hNm.E _).2 (hβγ _), ?_,
        fun i => h3 i _ (Finset.mem_singleton_self _)⟩⟩ (fun _ => mem_univ _)
        fun _ _ _ => mem_univ _).1
    exact fun hh => lt_irrefl _ (((hβ (m + 1)).E _).1 hh)
  · have : N₀ = d 0 := by simp [d, hc0]
    rw [this]
    obtain ⟨z, h1, h2⟩ := (hcs 0).choose_spec.lt
    exact ⟨z, (hsub 1).sub z h1, h2⟩

theorem exists_closed {X : Type*} (W : X → Set X) (hW : ∀ x, (W x).Countable) (x0 : X) :
    ∃ M : Set X, M.Countable ∧ x0 ∈ M ∧ ∀ x ∈ M, W x ⊆ M := by
  let F : ℕ → Set X := fun n => Nat.rec {x0} (fun _ s => ⋃ x ∈ s, W x) n
  refine ⟨⋃ n, F n, Set.countable_iUnion fun n => ?_, Set.mem_iUnion.2 ⟨0, rfl⟩, ?_⟩
  · induction n with
    | zero => exact Set.countable_singleton x0
    | succ n ih => exact ih.biUnion fun x _ => hW x
  · intro x hx y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨n + 1, Set.mem_biUnion hn hy⟩

/-- **Every model lies in a countable set of models that agrees with the truth.** (Here this is a
theorem of ZFC. In second order arithmetic a coded β₂-model gives such a set.) -/
theorem exists_agr (T : Str O) (X : Finset O) : ∃ M : Set (Str O), M.Countable ∧ T ∈ M ∧ Agr M T X := by
  classical
  let p1 : Str O → (Σ Q : Tm O, Finset (Fin Q.n)) → Str O → Prop := fun N q N' =>
    Kl T X N' ∧ Sub N N' ∧ RealD N N' q.1 q.2
  let p2 : Str O → Tm O → Str O → Prop := fun N Q N' => Kl T X N' ∧ Sub N N' ∧ ¬ Leg N' Q
  let w1 : Str O → (Σ Q : Tm O, Finset (Fin Q.n)) → Str O := fun N q =>
    if h : ∃ N', p1 N q N' then h.choose else N
  let w2 : Str O → Tm O → Str O := fun N Q => if h : ∃ N', p2 N Q N' then h.choose else N
  let W : Str O → Set (Str O) := fun N => if N.E.Countable then
    (⋃ P ∈ {P : Tm O | ∀ x, P.Par x → x ∈ N.E}, range fun D : Finset (Fin P.n) => w1 N ⟨P, D⟩) ∪
      w2 N '' {P : Tm O | ∀ x, P.Par x → x ∈ N.E} else ∅
  obtain ⟨M, h1, h2, h3⟩ := exists_closed W (fun N => by
    by_cases h : N.E.Countable
    · simp only [W, h, if_true]
      exact ((tm_set_countable h).biUnion fun P _ => Set.countable_range _).union
        ((tm_set_countable h).image _)
    · simp only [W, h, if_false]; exact Set.countable_empty) T
  refine ⟨M, h1, h2, ⟨fun N hN hK Q D hQ hex => ?_, fun N hN hK Q hQ hex => ?_⟩⟩
  · obtain ⟨β, hβ⟩ := hK.1
    have hex' : ∃ N', p1 N ⟨Q, D⟩ N' := hex
    refine ⟨w1 N ⟨Q, D⟩, h3 N hN ?_, ?_⟩
    · simp only [W, hβ.cnt, if_true]
      exact Or.inl (Set.mem_biUnion (show Q ∈ _ from hQ) ⟨D, rfl⟩)
    · simp only [w1, dif_pos hex']; exact hex'.choose_spec
  · obtain ⟨β, hβ⟩ := hK.1
    have hex' : ∃ N', p2 N Q N' := hex
    refine ⟨w2 N Q, h3 N hN ?_, ?_⟩
    · simp only [W, hβ.cnt, if_true]
      exact Or.inr ⟨Q, hQ, rfl⟩
    · simp only [w2, dif_pos hex']; exact hex'.choose_spec

/-- the set of all models agrees with the truth -/
theorem agr_univ (T : Str O) (X : Finset O) : Agr univ T X :=
  ⟨fun _ _ _ _ _ _ ⟨N', h⟩ => ⟨N', mem_univ _, h⟩, fun _ _ _ _ _ ⟨N', h⟩ => ⟨N', mem_univ _, h⟩⟩

/-- **Lemma 4.** Every model has a larger one such that a new top point has a certificate. -/
theorem exists_cert_top {N : Str O} {β : O} (hN : Mod N β) :
    ∃ S γ, Mod S γ ∧ Sub N S ∧ β < γ ∧ Cert S γ := by
  obtain ⟨S, γ, h1, -, h3, h4, -, z, h5, h6⟩ := exists_limit (agr_univ N ∅) (mem_univ N)
    ⟨⟨β, hN⟩, Sub.rfl' hN.gd.laws, by simp⟩
  refine ⟨S, γ, h1, h3, ?_, h4⟩
  exact (not_lt.1 fun h => h6 ((hN.E z).2 h)).trans_lt ((h1.E z).1 h5)

end LogicUnity.CrossRepo.RoadFree
