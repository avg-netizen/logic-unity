-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtChain; 257 of 296 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtModel

/-! # RoadFreeExtChain

18 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`Clo.sub`, `Rea.sub_up`, `Leg.down`, `pt`, `pt_par`, `pt_leg`, `fair_chain`, `lim`, `rs_part`, `chain_sub`,
`lim_sub`, `lim_mod`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

/-! ## Lemma 2 -/

theorem Clo.sub {N N' : Str O} (h : Sub N N') {Q : Tm O} (hQ : Clo N Q) : Clo N' Q := by
  have hV : ∀ {x i}, x ∈ N.E → Via N Q x i → Via N' Q x i := by
    rintro x i hx ⟨x', h1, h2⟩
    exact ⟨x', h1.imp id (h.r2 hx (hQ.par x' (Or.inl ⟨i, h2⟩))).2, h2⟩
  exact ⟨fun x hx => h.sub x (hQ.par x hx), hQ.c1, hQ.c2, hQ.c3, hQ.c4, hQ.c5,
    fun h1 h2 => hV (hQ.par _ (Or.inl ⟨_, h1⟩)) (hQ.c7 h1 h2),
    fun h1 h2 h3 h4 => hV (hQ.par _ (Or.inl ⟨_, h1⟩)) (hQ.c8 h1 h2 h3 h4)⟩

theorem Rea.sub_up {N S : Str O} (h : Sub N S) (hN : Laws N) {P : Tm O} {φ : O → O}
    {g : Fin P.n → O} (hg : Rea N P φ g) : Rea S P φ g :=
  hg.up h.sub (fun h1 => (h.r1 (hN.s1 h1).1 (hN.s1 h1).2.1).2 h1)
    (fun h1 => (h.r2 (hN.s2 h1).1 (hN.s2 h1).2.1).2 h1)

/-- **Lemma 2 (a).** A template that is legal over a larger model is legal over the smaller one. -/
theorem Leg.down {N N' : Str O} {β β' : O} (hN : Mod N β) (hN' : Mod N' β') (h : Sub N N')
    (hlt : β < β') {Q : Tm O} (hQ : Clo N Q) (hL : Leg N' Q) : Leg N Q := by
  obtain ⟨S, γ, g, hS, hsub, hg, -⟩ := hN'.extend hL
  have hNS := h.trans hsub
  have hβ : β ∈ N'.E := (hN'.E β).2 hlt
  intro e _
  refine (legal_of_real (D := univ) hN.gd hNS hS.gd.laws hS.gd.g1 (ord_wf _) isLowerSet_univ
    (fun _ _ h => hS.r1 h) (fun _ h => hS.r2 h) hQ (g := g) ⟨hg.1, Or.inr ⟨β, hsub.sub β hβ, ?_, ?_⟩⟩
    (fun _ => mem_univ _) fun _ _ _ => mem_univ _).1
  · exact fun hh => lt_irrefl _ ((hN.E β).1 hh)
  · exact fun i => hg.2 i β hβ

/-- one new point without relations -/
def pt : Tm O := ⟨1, ∅, ∅, ∅⟩

theorem pt1 {i t} : (i, t) ∉ pt.P1 := Finset.notMem_empty _

theorem pt2 {i j} : (i, j) ∉ pt.P2 := Finset.notMem_empty _

theorem ptx {x i} : (x, i) ∉ pt.Px := Finset.notMem_empty _

theorem pt_par (x : O) : ¬ pt.Par x := by
  rintro (⟨i, h⟩ | ⟨i, t, h, -⟩)
  exacts [ptx h, pt1 h]

theorem pt_clo (N : Str O) : Clo N pt :=
  ⟨fun x hx => absurd hx (pt_par x), fun h => (pt1 h).elim, fun h => (pt1 h).elim,
    fun h => (pt2 h).elim, fun h => (pt2 h).elim, fun h => (pt2 h).elim, fun h => (ptx h).elim,
    fun h => (ptx h).elim⟩

theorem no_move {N : Str O} {s : Stg O} (h1 : ∀ a l, ¬ s.K.R1 (iq a) l)
    (h2 : ∀ x b, ¬ s.K.R2 x (iq b)) {d P μ} : ¬ Move N s d P μ := by
  intro hm
  cases hm with
  | d1 _ b n g T F hab => exact h1 _ _ hab
  | d2 _ b n g T F hab => exact h2 _ _ hab
  | u M a _ n g T F hM ha hab => exact h2 _ _ hab
  | v c _ P hc hcb => exact h2 _ _ hcb

/-- **Lemma 2 (b).** One new point without relations is legal over every model. -/
theorem pt_leg {N : Str O} {β : O} (hN : Mod N β) : Leg N pt := by
  intro e _
  have hst : Sta N pt := ⟨pt_clo N, fun h => (ptx h).elim, fun h => (ptx h).elim⟩
  have hno1 : ∀ a l, ¬ (st0 N pt).R1 (iq a) l := by
    rintro a l ⟨-, -, ⟨x, h, -⟩ | ⟨i, t, -, h, -⟩⟩
    · exact io_ne_iq h.symm
    · exact pt1 h
  have hno2 : ∀ x b, ¬ (st0 N pt).R2 x (iq b) := by
    rintro x b (⟨x', y', -, h, -⟩ | ⟨x', i, -, -, x'', -, h⟩ | ⟨i, j, -, -, h⟩)
    · exact io_ne_iq h.symm
    · exact ptx h
    · exact pt2 h
  have hrun : ∀ n, run N pt e n = run N pt e 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change act N (run N pt e n) (e n) = _
      rw [ih]
      unfold act
      rw [if_neg]
      exact no_move hno1 hno2
  have hK : ∀ {x y}, (free N pt e).R2 x (iq y) → False := by
    rintro x y ⟨n, h⟩
    rw [hrun n] at h
    exact hno2 _ _ h
  refine ⟨hst, ?_, fun h => (hK h).elim⟩
  have hE : ∀ x ∈ (free N pt e).E, x ∈ (st0 N pt).E := by
    rintro x ⟨n, h⟩; rw [hrun n] at h; exact h
  let f : O ⊕ₗ ℚ → O := fun z => Sum.elim id (fun _ => β) (ofLex z)
  have hf : ∀ x ∈ (st0 N pt).E, ∀ y ∈ (st0 N pt).E, x < y → f x < f y := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨i, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨j, rfl⟩) h
    · exact io_lt.1 h
    · exact (hN.E x).1 hx
    · exact absurd h (not_lt.2 (io_lt_w0 i y).le)
    · exact absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)
  rw [Set.wellFoundedOn_iff]
  refine Subrelation.wf ?_ (InvImage.wf f (IsWellFounded.wf (r := ((· < ·) : O → O → Prop))))
  rintro x y ⟨h4, h5, h6⟩
  exact hf x (hE x h5) y (hE y h6) h4

/-! ## Fair chains -/

/-- a chain along which every task that comes up is treated at a later step -/
theorem fair_chain {X T : Type*} [Nonempty T] (tasks : X → Set T)
    (hc : ∀ x, (tasks x).Countable) (Spec : X → T → X → Prop) (hs : ∀ x t, ∃ y, Spec x t y) (x0 : X) :
    ∃ c : ℕ → X, c 0 = x0 ∧ (∀ n, ∃ t, Spec (c n) t (c (n + 1))) ∧
      ∀ n, ∀ t ∈ tasks (c n), ∃ m ≥ n, Spec (c m) t (c (m + 1)) := by
  classical
  have h1 : ∀ x, ∃ e : ℕ → T, ∀ t ∈ tasks x, ∃ j, e j = t := by
    intro x
    obtain ⟨e, he⟩ := exists_often (hc x)
    exact ⟨e, fun t ht => (he t ht 0).imp fun _ h => h.2⟩
  choose en hen using h1
  choose nxt hnxt using hs
  let tk : ℕ → (ℕ → X) → T := fun n h => en (h n.unpair.1) n.unpair.2.unpair.1
  let H : ℕ → ℕ → X := fun n => Nat.rec (fun _ => x0)
    (fun n h => Function.update h (n + 1) (nxt (h n) (tk n h))) n
  have hH : ∀ n, H (n + 1) = Function.update (H n) (n + 1) (nxt (H n n) (tk n (H n))) := fun _ => rfl
  have hst : ∀ n k, k ≤ n → H n k = H k k := by
    intro n
    induction n with
    | zero => intro k hk; rw [Nat.le_zero.1 hk]
    | succ n ih =>
      intro k hk
      rcases hk.eq_or_lt with rfl | hk
      · rfl
      · rw [hH, Function.update_of_ne hk.ne]
        exact ih k (Nat.lt_succ_iff.1 hk)
  have hstep : ∀ n, H (n + 1) (n + 1) = nxt (H n n) (tk n (H n)) := fun n => by
    rw [hH, Function.update_self]
  refine ⟨fun n => H n n, rfl, fun n => ⟨tk n (H n), ?_⟩, fun n t ht => ?_⟩
  · change Spec (H n n) _ (H (n + 1) (n + 1))
    rw [hstep]; exact hnxt _ _
  · obtain ⟨j, hj⟩ := hen _ t ht
    let m := Nat.pair n (Nat.pair j 0)
    have hnm : n ≤ m := Nat.left_le_pair _ _
    refine ⟨m, hnm, ?_⟩
    change Spec (H m m) t (H (m + 1) (m + 1))
    have h2 : tk m (H m) = t := by
      change en (H m m.unpair.1) m.unpair.2.unpair.1 = t
      have e1 : m.unpair.1 = n := by simp [m]
      have e2 : m.unpair.2.unpair.1 = j := by simp [m]
      rw [e1, e2, hst m n hnm]
      exact hj
    rw [hstep, h2]
    exact hnxt _ _

/-! ## Unions of chains of models -/

/-- the union of a chain -/
def lim (c : ℕ → Str O) : Str O where
  E := {x | ∃ n, x ∈ (c n).E}
  R1 x l := ∃ n, (c n).R1 x l
  R2 x y := ∃ n, (c n).R2 x y
  G := {x | ∃ n, x ∈ (c n).G}

/-- a part of S on α is the restriction of S to α -/
theorem rs_part {N S : Str O} {β : O} (h : Sub N S) (hN : Laws N) (hS : Laws S)
    (hG : ∀ c ∈ N.G, c ∈ N.E) (hG' : ∀ c ∈ S.G, c ∈ S.E) (hE : ∀ x, x ∈ N.E ↔ x < β) :
    rs S β = N := by
  rw [← rs_eq h hN hS hG hG' fun x _ hx => (hE x).2 hx]
  have h1 : {x | x ∈ N.E ∧ x < β} = N.E := Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, (hE x).1 h⟩⟩
  apply Str.ext
  · exact h1
  · funext x l
    simp only [rs, eq_iff_iff]
    rw [h1]
    exact ⟨fun h => h.1, fun h => ⟨h, (hE x).1 (hN.s1 h).1, (hN.s1 h).2.1⟩⟩
  · funext x y
    simp only [rs, eq_iff_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, (hE y).1 (hN.s2 h).2.1⟩⟩
  · exact Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, (hE x).1 (hG x h)⟩⟩

section lim

variable {c : ℕ → Str O} {β : ℕ → O} (hc : ∀ n, Mod (c n) (β n)) (hs : ∀ n, Sub (c n) (c (n + 1)))

include hc hs

theorem chain_sub {m n : ℕ} (h : m ≤ n) : Sub (c m) (c n) := by
  induction n, h using Nat.le_induction with
  | base => exact Sub.rfl' (hc m).gd.laws
  | succ n _ ih => exact ih.trans (hs n)

theorem lim_sub (n : ℕ) : Sub (c n) (lim c) := by
  have hS := fun {m n} (h : m ≤ n) => chain_sub hc hs h
  have hL := fun n => (hc n).gd.laws
  refine ⟨fun x hx => ⟨n, hx⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x - y hy hxy
    exact ((hc n).E x).2 (hxy.trans (((hc n).E y).1 hy))
  · intro x l hx hl
    refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨n, h⟩⟩
    rcases le_total m n with h1 | h1
    · exact ((hS h1).r1 ((hL m).s1 h).1 ((hL m).s1 h).2.1).2 h
    · exact ((hS h1).r1 hx hl).1 h
  · intro x y hx hy
    refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨n, h⟩⟩
    rcases le_total m n with h1 | h1
    · exact ((hS h1).r2 ((hL m).s2 h).1 ((hL m).s2 h).2.1).2 h
    · exact ((hS h1).r2 hx hy).1 h
  · intro x hx
    refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨n, h⟩⟩
    rcases le_total m n with h1 | h1
    · exact ((hS h1).g ((hc m).gd.gE x h)).2 h
    · exact ((hS h1).g hx).1 h
  · rintro x l hx hG ⟨m, h⟩
    rcases le_total m n with h1 | h1
    · exact ((hL m).s1 h).2.1.mono (hS h1).sub
    · exact (hS h1).out hx hG h

theorem lim_laws : Laws (lim c) := by
  have hS := fun {m n} (h : m ≤ n) => chain_sub hc hs h
  have hL := fun n => (hc n).gd.laws
  have hu1 : ∀ {m n x l}, m ≤ n → (c m).R1 x l → (c n).R1 x l := fun {m n x l} h h1 =>
    ((hS h).r1 ((hL m).s1 h1).1 ((hL m).s1 h1).2.1).2 h1
  have hu2 : ∀ {m n x l}, m ≤ n → (c m).R2 x l → (c n).R2 x l := fun {m n x l} h h1 =>
    ((hS h).r2 ((hL m).s2 h1).1 ((hL m).s2 h1).2.1).2 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨n, h⟩
    have := (hL n).s1 h
    exact ⟨⟨n, this.1⟩, this.2.1.mono (E' := (lim c).E) fun y hy => ⟨n, hy⟩, this.2.2⟩
  · rintro x l ⟨n, h⟩
    have := (hL n).s2 h
    exact ⟨⟨n, this.1⟩, ⟨n, this.2.1⟩, this.2.2⟩
  · rintro x l t ⟨n, h⟩ hl hx hlt
    rcases hlt.eq_or_lt with rfl | hlt'
    · exact ⟨n, h⟩
    · exact ⟨n, (hL n).btw h ((lim_sub hc hs n).pt_lt hl ((hL n).s1 h).2.1 hlt') hx hlt⟩
  · rintro x y ⟨n, h⟩; exact ⟨n, (hL n).sub h⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    exact ⟨max m n, (hL _).tr1 (hu1 (le_max_left m n) h) (hu1 (le_max_right m n) h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    exact ⟨max m n, (hL _).tr2 (hu2 (le_max_left m n) h) (hu2 (le_max_right m n) h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩ hxy
    exact ⟨max m n, (hL _).mix (hu2 (le_max_left m n) h) (hu1 (le_max_right m n) h') hxy⟩

/-- **The union of a chain of models is a model.** -/
theorem lim_mod {γ : O} (hγ : ∀ x, x < γ ↔ ∃ n, x < β n) : Mod (lim c) γ := by
  have hL := lim_laws hc hs
  have hsub := lim_sub hc hs
  have hSG : ∀ x ∈ (lim c).G, x ∈ (lim c).E := fun x ⟨n, h⟩ => ⟨n, (hc n).gd.gE x h⟩
  have hgood : ∀ {x n}, x ∈ (c n).E → x ∈ (lim c).G → x ∈ (c n).G := fun {x n} hx h =>
    ((hsub n).g hx).1 h
  have hpt : ∀ l, Pt (lim c).E l → ∃ n, Pt (c n).E l := by
    intro l hl
    cases l with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons a l =>
      obtain ⟨n, hn⟩ := hl.1 a (by simp)
      exact ⟨n, fun e he => ((hc n).E e).2 ((hl.le_head e he).trans_lt (((hc n).E a).1 hn)), hl.2⟩
  have hgd : Gd (lim c) := by
    refine ⟨hL, hSG, ?_, ?_, ?_⟩
    · rintro x l ⟨n, hx⟩ hl hxl
      obtain ⟨m, hm⟩ := hpt l hl
      have h1 := chain_sub hc hs (le_max_left m n)
      have h2 := chain_sub hc hs (le_max_right m n)
      exact ⟨max m n, (hc _).gd.g1 ((h2.g ((hc n).gd.gE x hx)).2 hx) (hm.mono h1.sub) hxl⟩
    · rintro x g ⟨n, hg⟩ h
      have h1 := hL.s1 h
      have hgE := (hc n).gd.gE g hg
      have hxE := (hsub n).ini x h1.1 g hgE (single_lt_single.1 h1.2.2)
      exact ⟨n, (hc n).gd.g2 hg (((hsub n).r1 hxE (pt_single.2 hgE)).1 h)⟩
    · rintro x v ⟨n, hv⟩ h
      have hvE := (hc n).gd.gE v hv
      have hlow : ∀ y, (lim c).R2 x y → y < v → (c n).R2 x y := by
        intro y h1 h2
        have h3 := hL.s2 h1
        have hy := (hsub n).ini y h3.2.1 v hvE h2
        exact ((hsub n).r2 ((hsub n).ini x h3.1 y hy h3.2.2) hy).1 h1
      refine ⟨n, (hc n).gd.g3 hv fun H hH => ?_⟩
      obtain ⟨y, h1, h2, h3⟩ := h H fun z hz => ⟨(hsub n).sub z (hH z hz).1, (hH z hz).2⟩
      exact ⟨y, hlow y h1 h2, h2, h3⟩
  refine ⟨hgd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hγ]
    exact exists_congr fun n => (hc n).E x
  · have : (lim c).E = ⋃ n, (c n).E := by ext x; simp [lim]
    rw [this]
    exact Set.countable_iUnion fun n => (hc n).cnt
  · rintro v ⟨n, hv⟩
    refine (cert_sub (hsub n) (hc n).gd hgd fun x _ hx => ?_).1 ((hc n).cert v hv)
    exact ((hc n).E x).2 (hx.trans (((hc n).E v).1 ((hc n).gd.gE v hv)))
  · rintro a b ⟨n, h⟩
    have := (hc n).gd.laws.s1 h
    exact (ref1_sub (hsub n) hL (hc n).gd.laws this.1 this.2.1).2 ((hc n).r1 h)
  · rintro a b ⟨n, h⟩
    have := (hc n).gd.laws.s2 h
    exact ⟨(ref2_sub (hsub n) hL (hc n).gd.laws this.1 this.2.1).2 ((hc n).r2 h).1,
      (up_sub (hsub n) hL (hc n).gd.laws this.1 this.2.1 this.2.2).2 ((hc n).r2 h).2⟩

end lim

end LogicUnity.CrossRepo.RoadFree
