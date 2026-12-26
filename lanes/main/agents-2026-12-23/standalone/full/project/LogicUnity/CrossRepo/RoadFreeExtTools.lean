-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtTools; 503 of 576 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtReal

/-! # RoadFreeExtTools

34 of the 34 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`tm_set_countable`, `exists_often`, `exists_fair`, `pt_induction`, `Sub.rfl'`, `Sub.trans`, `Sub.of_le`, `rs`,
`rs_laws`, `rs_eq`, `Sub.gd`, `rea_sub`, `Sub.pt_lt`, `ref1_sub`, `ref2_sub`, `up_sub`, `Iso`, `iso_ref1`,
`iso_ref2`, `iso_up` and 2 more.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

universe u

variable {A : Type u} [LinearOrder A]

/-! ## Fair lists exist over a countable set -/

theorem map_id_of {P : Tm A} {f : A → A} (h : ∀ x, P.Par x → f x = x) : P.map f = P := by
  classical
  obtain ⟨n, P1, P2, Px⟩ := P
  unfold Tm.map
  congr 1
  · conv_rhs => rw [← Finset.image_id (s := P1)]
    refine Finset.image_congr fun p hp => ?_
    refine Prod.ext rfl ?_
    change p.2.map _ = p.2
    conv_rhs => rw [← List.map_id p.2]
    refine List.map_congr_left fun z hz => ?_
    induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · change (il (f x) : A ⊕ₗ Fin n) = il x
      rw [h x (Or.inr ⟨p.1, p.2, hp, hz⟩)]
    · rfl
  · conv_rhs => rw [← Finset.image_id (s := Px)]
    refine Finset.image_congr fun p hp => ?_
    exact Prod.ext (h p.1 (Or.inl ⟨p.2, hp⟩)) rfl

theorem map_map {B C : Type*} [LinearOrder B] [LinearOrder C] {P : Tm A} {f : A → B} {g : B → C} :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  obtain ⟨n, P1, P2, Px⟩ := P
  unfold Tm.map
  congr 1
  · refine Finset.image_image.trans (Finset.image_congr fun p _ => ?_)
    exact Prod.ext rfl (ev_ev _ _ _ _)
  · exact Finset.image_image

instance tm_countable {X : Type*} [Countable X] : Countable (Tm X) := by
  have h1 : ∀ n, Countable (X ⊕ₗ Fin n) := fun n => inferInstanceAs (Countable (X ⊕ Fin n))
  let F : Tm X → Σ n : ℕ, Finset (Fin n × List (X ⊕ₗ Fin n)) × Finset (Fin n × Fin n) ×
    Finset (X × Fin n) := fun P => ⟨P.n, P.P1, P.P2, P.Px⟩
  have hF : Function.Injective F := by
    rintro ⟨n, a, b, c⟩ ⟨n', a', b', c'⟩ h
    simp only [F, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  exact hF.countable

/-- templates with parameters in a countable set are countably many -/
theorem tm_set_countable {X : Set A} (hX : X.Countable) : {P : Tm A | ∀ x, P.Par x → x ∈ X}.Countable := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · -- no parameters
    let F : Tm A → Tm PEmpty.{1} := fun P => ⟨P.n, P.P1.image fun p => (p.1, p.2.filterMap fun z =>
      Sum.elim (fun _ => none) (fun i => some (ir i)) (ofLex z)), P.P2, ∅⟩
    have hinj : Set.InjOn F {P : Tm A | ∀ x, P.Par x → x ∈ (∅ : Set A)} := by
      rintro ⟨n, a, b, c⟩ hP ⟨n', a', b', c'⟩ hP' h
      simp only [F, Tm.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, and_true] at h
      obtain ⟨h1, rfl⟩ := h
      have hc : c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨x, i⟩ hx; exact hP x (Or.inl ⟨i, hx⟩)
      have hc' : c' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨x, i⟩ hx; exact hP' x (Or.inl ⟨i, hx⟩)
      subst hc hc'
      have hl : ∀ (l : List (A ⊕ₗ Fin n)), (∀ x, il x ∉ l) →
          (l.filterMap fun z => Sum.elim (fun _ => none) (fun i => some (ir i : PEmpty.{1} ⊕ₗ Fin n))
            (ofLex z)).map (ev (fun x => x.elim) ir) = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons z l ih =>
          intro hl
          induction z using Lex.rec with | _ z =>
          rcases z with x | j
          · exact absurd (List.mem_cons_self) (hl x)
          · have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
            simp only [List.filterMap_cons, ofLex_toLex, Sum.elim_inr, List.map_cons, this]
            rfl
      have key : ∀ s : Finset (Fin n × List (A ⊕ₗ Fin n)), (∀ p ∈ s, ∀ x, il x ∉ p.2) →
          (s.image fun p => (p.1, p.2.filterMap fun z => Sum.elim (fun _ => none)
            (fun i => some (ir i : PEmpty.{1} ⊕ₗ Fin n)) (ofLex z))).image
            (fun p => (p.1, p.2.map (ev (fun x => x.elim) ir))) = s := by
        intro s hs
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := s)]
        exact Finset.image_congr fun p hp => Prod.ext rfl (hl p.2 (hs p hp))
      have h2 := key a fun p hp x hx => hP x (Or.inr ⟨p.1, p.2, hp, hx⟩)
      have h3 := key a' fun p hp x hx => hP' x (Or.inr ⟨p.1, p.2, hp, hx⟩)
      rw [h1, h3] at h2
      rw [h2]
    exact Set.MapsTo.countable_of_injOn (t := univ) (fun _ _ => mem_univ _) hinj (Set.countable_univ)
  · have : Countable X := hX.to_subtype
    let r : A → X := fun x => if h : x ∈ X then ⟨x, h⟩ else ⟨x0, hx0⟩
    refine (Set.countable_range fun P : Tm X => P.map Subtype.val).mono ?_
    intro P hP
    refine ⟨P.map r, ?_⟩
    change (P.map r).map Subtype.val = P
    rw [map_map]
    refine map_id_of fun x hx => ?_
    have : x ∈ X := hP x hx
    simp [r, this]

/-- a sequence that meets each element of a countable set infinitely often -/
theorem exists_often {T : Type*} [Nonempty T] {s : Set T} (hs : s.Countable) :
    ∃ e : ℕ → T, ∀ t ∈ s, ∀ m, ∃ n ≥ m, e n = t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary T, by simp⟩
  · obtain ⟨f, hf⟩ := hs.exists_eq_range hne
    refine ⟨fun n => f n.unpair.1, fun t ht m => ?_⟩
    rw [hf] at ht
    obtain ⟨k, rfl⟩ := ht
    exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

theorem exists_fair {N : Str A} (hN : N.E.Countable) : ∃ e, Fair N e := by
  let X : Set (A ⊕ₗ ℚ) := io '' N.E ∪ range (iq (A := A))
  have hX : X.Countable := (hN.image _).union (Set.countable_range _)
  have h1 := tm_set_countable hX
  let 𝓣 : Set (Tri A) := {t | ∀ x, t.2.1.Par x → x ∈ X}
  have h2 : 𝓣.Countable := by
    have : 𝓣 ⊆ ⋃ d : ℚ, ⋃ P ∈ {P : Tm (A ⊕ₗ ℚ) | ∀ x, P.Par x → x ∈ X},
        range fun μ : Finset (Fin P.n) => ((d, ⟨P, μ⟩) : Tri A) := by
      rintro ⟨d, P, μ⟩ h
      exact Set.mem_iUnion.2 ⟨d, Set.mem_biUnion (show P ∈ _ from h) ⟨μ, rfl⟩⟩
    refine Set.Countable.mono this (Set.countable_iUnion fun d => h1.biUnion fun P _ => ?_)
    exact Set.countable_range _
  have : Nonempty (Tri A) := ⟨(0, ⟨⟨0, ∅, ∅, ∅⟩, ∅⟩)⟩
  obtain ⟨e, he⟩ := exists_often h2
  refine ⟨e, fun t ht m => he t (fun x hx => ?_) m⟩
  rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨y, ht y hx, rfl⟩
  · exact Or.inr ⟨q, rfl⟩

/-! ## Sums over ordinals are well-ordered -/

open Ordinal in
/-- the ordinal of a sum -/
noncomputable def vl (l : List Ordinal.{u}) : Ordinal.{u} := (l.map fun e => ω ^ e).sum

open Ordinal in
theorem vl_lt {E : Set Ordinal.{u}} : ∀ {l : List Ordinal.{u}}, Pt E l → ∀ {b}, (∀ e ∈ l, e < b) →
    vl l < ω ^ b
  | [], _, b, _ => by simpa [vl] using opow_pos b omega0_pos
  | a :: l, h, b, hb => by
    have h1 := vl_lt (E := E) (l := l) ⟨fun e he => h.1 e (by simp [he]), (List.pairwise_cons.1 h.2).2⟩
      fun e he => hb e (by simp [he])
    have h2 : (ω : Ordinal.{u}) ^ a < ω ^ b := (opow_lt_opow_iff_right one_lt_omega0).2 (hb a (by simp))
    have h3 : vl (a :: l) = ω ^ a + vl l := by simp [vl]
    rw [h3]
    exact isPrincipal_add_omega0_opow b h2 h1

open Ordinal in
theorem vl_mono {E : Set Ordinal.{u}} : ∀ {l l' : List Ordinal.{u}}, Pt E l → Pt E l' → l < l' →
    vl l < vl l'
  | [], [], _, _, h => absurd h (lt_irrefl _)
  | [], b :: l', _, _, _ => by
    have h3 : vl (b :: l') = ω ^ b + vl l' := by simp [vl]
    rw [h3]
    exact lt_of_lt_of_le (by simpa [vl] using opow_pos b omega0_pos) (le_self_add)
  | _ :: _, [], _, _, h => absurd h (List.not_lt_nil _)
  | a :: l, b :: l', h1, h2, h0 => by
    have h3 : ∀ (a : Ordinal.{u}) l, vl (a :: l) = ω ^ a + vl l := fun a l => by simp [vl]
    rcases List.cons_lt_cons_iff.1 h0 with h | ⟨rfl, h⟩
    · refine (vl_lt h1 fun e he => (h1.le_head e he).trans_lt h).trans_le ?_
      rw [h3]; exact le_self_add
    · rw [h3, h3]
      exact (add_lt_add_iff_left _).2 (vl_mono
        ⟨fun e he => h1.1 e (by simp [he]), (List.pairwise_cons.1 h1.2).2⟩
        ⟨fun e he => h2.1 e (by simp [he]), (List.pairwise_cons.1 h2.2).2⟩ h)

/-- induction along sums over ordinals -/
theorem pt_induction {E : Set Ordinal.{u}} {p : List Ordinal.{u} → Prop}
    (h : ∀ l, Pt E l → (∀ l', Pt E l' → l' < l → p l') → p l) : ∀ l, Pt E l → p l := by
  have h1 : ∀ o : Ordinal.{u}, ∀ l, Pt E l → vl l = o → p l := by
    intro o
    induction o using WellFoundedLT.induction with | _ o ih =>
    rintro l hl rfl
    exact h l hl fun l' hl' hlt => ih _ (vl_mono hl' hl hlt) l' hl' rfl
  exact fun l hl => h1 _ l hl rfl

/-! ## Initial parts -/

theorem Sub.rfl' {N : Str A} (hN : Laws N) : Sub N N :=
  ⟨fun _ h => h, fun _ h _ _ _ => h, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ h => (hN.s1 h).2.1⟩

theorem Sub.trans {N N' S : Str A} (h : Sub N N') (h' : Sub N' S) : Sub N S := by
  refine ⟨fun x hx => h'.sub x (h.sub x hx), fun x hx y hy hxy =>
    h.ini x (h'.ini x hx y (h.sub y hy) hxy) y hy hxy, ?_, ?_, ?_, ?_⟩
  · intro x l hx hl
    exact (h'.r1 (h.sub x hx) (hl.mono h.sub)).trans (h.r1 hx hl)
  · intro x y hx hy
    exact (h'.r2 (h.sub x hx) (h.sub y hy)).trans (h.r2 hx hy)
  · intro x hx
    exact (h'.g (h.sub x hx)).trans (h.g hx)
  · intro x l hx hG hl
    have h1 := h'.out (h.sub x hx) (fun hh => hG ((h.g hx).1 hh)) hl
    exact h.out hx hG ((h'.r1 (h.sub x hx) h1).1 hl)

/-- an earlier part of a part -/
theorem Sub.of_le {N N' S : Str A} (h : Sub N S) (h' : Sub N' S) (hN' : Laws N')
    (hle : ∀ x ∈ N.E, x ∈ N'.E) :
    Sub N N' := by
  refine ⟨hle, fun x hx y hy hxy => h.ini x (h'.sub x hx) y hy hxy, ?_, ?_, ?_, ?_⟩
  · intro x l hx hl
    exact (h'.r1 (hle x hx) (hl.mono hle)).symm.trans (h.r1 hx hl)
  · intro x y hx hy
    exact (h'.r2 (hle x hx) (hle y hy)).symm.trans (h.r2 hx hy)
  · intro x hx
    exact (h'.g (hle x hx)).symm.trans (h.g hx)
  · intro x l hx hG hl
    exact h.out hx hG ((h'.r1 (hle x hx) (hN'.s1 hl).2.1).2 hl)

/-- the part of S below v -/
def rs (S : Str A) (v : A) : Str A where
  E := {x | x ∈ S.E ∧ x < v}
  R1 x l := S.R1 x l ∧ x < v ∧ Pt {x | x ∈ S.E ∧ x < v} l
  R2 x y := S.R2 x y ∧ y < v
  G := {x | x ∈ S.G ∧ x < v}

theorem rs_laws {S : Str A} (hS : Laws S) (v : A) : Laws (rs S v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨h1, h2, h3⟩; exact ⟨⟨(hS.s1 h1).1, h2⟩, h3, (hS.s1 h1).2.2⟩
  · rintro x y ⟨h1, h2⟩
    have := hS.s2 h1
    exact ⟨⟨this.1, this.2.2.trans h2⟩, ⟨this.2.1, h2⟩, this.2.2⟩
  · rintro x l t ⟨h1, h2, h3⟩ hl hx hlt
    exact ⟨hS.btw h1 (hl.mono fun _ h => h.1) hx hlt, h2, hl⟩
  · rintro x y ⟨h1, h2⟩
    have := hS.s2 h1
    exact ⟨hS.sub h1, this.2.2.trans h2, pt_single.2 ⟨this.2.1, h2⟩⟩
  · rintro x y l ⟨h1, h2, -⟩ ⟨h4, -, h6⟩; exact ⟨hS.tr1 h1 h4, h2, h6⟩
  · rintro x y l ⟨h1, -⟩ ⟨h4, h5⟩; exact ⟨hS.tr2 h1 h4, h5⟩
  · rintro x y z ⟨h1, -⟩ ⟨h4, h5, -⟩ hxy; exact ⟨hS.mix h1 h4 hxy, h5⟩

theorem rs_eq {N S : Str A} (h : Sub N S) (hN : Laws N) (hS : Laws S) (hG : ∀ c ∈ N.G, c ∈ N.E)
    (hG' : ∀ c ∈ S.G, c ∈ S.E) {v : A} (hv : ∀ x ∈ S.E, x < v → x ∈ N.E) : rs N v = rs S v := by
  have hE : ∀ x, (x ∈ N.E ∧ x < v) ↔ (x ∈ S.E ∧ x < v) := fun x =>
    ⟨fun h1 => ⟨h.sub x h1.1, h1.2⟩, fun h1 => ⟨hv x h1.1 h1.2, h1.2⟩⟩
  have hE' : {x | x ∈ N.E ∧ x < v} = {x | x ∈ S.E ∧ x < v} := Set.ext hE
  apply Str.ext
  · exact hE'
  · funext x l
    simp only [rs, eq_iff_iff]
    rw [hE']
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(h.r1 (hN.s1 h1).1 (hN.s1 h1).2.1).2 h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hxE := hv x (hS.s1 h1).1 h2
      exact ⟨(h.r1 hxE (h3.mono fun y hy => hv y hy.1 hy.2)).1 h1, h2, h3⟩
  · funext x y
    simp only [rs, eq_iff_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(h.r2 (hN.s2 h1).1 (hN.s2 h1).2.1).2 h1, h2⟩
    · rintro ⟨h1, h2⟩
      have := hS.s2 h1
      exact ⟨(h.r2 (hv x this.1 (this.2.2.trans h2)) (hv y this.2.1 h2)).1 h1, h2⟩
  · ext x
    simp only [rs, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h.g (hG x h1)).2 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h.g (hv x (hG' x h1) h2)).1 h1, h2⟩

/-- a part of a structure with good points is one -/
theorem Sub.gd {N S : Str A} (h : Sub N S) (hS : Gd S) (hN : Laws N) (hG : ∀ c ∈ N.G, c ∈ N.E) :
    Gd N := by
  refine ⟨hN, hG, ?_, ?_, ?_⟩
  · intro c l hc hl hcl
    exact (h.r1 (hG c hc) hl).1 (hS.g1 ((h.g (hG c hc)).2 hc) (hl.mono h.sub) hcl)
  · intro c g hg hcg
    have hcE := (hN.s1 hcg).1
    exact (h.g hcE).1 (hS.g2 ((h.g (hG g hg)).2 hg) ((h.r1 hcE (hN.s1 hcg).2.1).2 hcg))
  · intro x c hc hco
    have hcE := hG c hc
    obtain ⟨y, hy, hyc, -⟩ := hco ∅ (by simp [Bel])
    refine (h.r2 (hN.s2 hy).1 hcE).1 (hS.g3 ((h.g hcE).2 hc) fun H hH => ?_)
    obtain ⟨y, h1, h2, h3⟩ := hco H fun z hz => ⟨h.ini z (hH z hz).1 c hcE (hH z hz).2, (hH z hz).2⟩
    exact ⟨y, (h.r2 (hN.s2 h1).1 (hN.s2 h1).2.1).2 h1, h2, h3⟩

/-- realizations inside a part are the same in the whole -/
theorem rea_sub {N S : Str A} (h : Sub N S) (hS : Laws S) (hN : Laws N) {B : Type*} [LinearOrder B]
    {P : Tm B} {φ : B → A} {g : Fin P.n → A} (hφ : ∀ x, P.Par x → φ x ∈ N.E)
    (hg : ∀ i, g i ∈ N.E) : Rea S P φ g ↔ Rea N P φ g := by
  constructor
  · intro h7
    refine ⟨h7.mono, hg, fun i t ht => ?_, fun i j hij => (h.r2 (hg i) (hg j)).1 (h7.r2 i j hij),
      fun x i hx => (h.r2 (hφ x (Or.inl ⟨i, hx⟩)) (hg i)).1 (h7.rx x i hx)⟩
    have h9 := h7.r1 i t ht
    refine (h.r1 (hg i) ⟨?_, (hS.s1 h9).2.1.2⟩).1 h9
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · exact hφ x (Or.inr ⟨i, t, ht, hz⟩)
    · exact hg j
  · intro h7
    exact h7.up h.sub (fun h1 => (h.r1 (hN.s1 h1).1 (hN.s1 h1).2.1).2 h1)
      (fun h1 => (h.r2 (hN.s2 h1).1 (hN.s2 h1).2.1).2 h1)

/-- a sum below one over an initial part lies over this part -/
theorem Sub.pt_lt {N S : Str A} (h : Sub N S) {l l' : List A} (hl : Pt S.E l) (hl' : Pt N.E l')
    (hlt : l < l') : Pt N.E l := by
  refine ⟨fun e he => ?_, hl.2⟩
  cases l' with
  | nil => exact absurd hlt (List.not_lt_nil _)
  | cons b l' =>
    cases l with
    | nil => simp at he
    | cons a l =>
      have h1 := hl.le_head e he
      have h2 : a ≤ b := by
        rcases List.cons_lt_cons_iff.1 hlt with h | ⟨h, -⟩
        exacts [h.le, h.le]
      have hb := hl'.1 b (by simp)
      rcases (h1.trans h2).lt_or_eq with h3 | h3
      · exact h.ini e (hl.1 e he) b hb h3
      · exact h3 ▸ hb

section subref

variable {N S : Str A} (h : Sub N S) (hS : Laws S) (hN : Laws N)

include h hS hN

theorem cop_sub {P : Tm A} {a : A} (ha : a ∈ N.E) {H : Finset A} {g : Fin P.n → A}
    (hP : ∀ x, P.Par x → x < a) : Cop S P a H g ↔ Cop N P a H g := by
  refine and_congr_left fun h1 => ?_
  constructor
  · intro h2
    exact (rea_sub h hS hN (fun x hx => h.ini x (par_mem hS h2 hx) a ha (hP x hx))
      fun i => h.ini _ (h2.mem i) a ha (h1 i).1).1 h2
  · intro h2
    exact (rea_sub h hS hN (fun x hx => par_mem hN h2 hx) h2.mem).2 h2

theorem bel_sub {a : A} (ha : a ∈ N.E) {H : Finset A} : Bel S a H ↔ Bel N a H :=
  ⟨fun h1 x hx => ⟨h.ini x (h1 x hx).1 a ha (h1 x hx).2, (h1 x hx).2⟩,
    fun h1 x hx => ⟨h.sub x (h1 x hx).1, (h1 x hx).2⟩⟩

theorem cof_sub {P : Tm A} {a : A} (ha : a ∈ N.E) (hP : ∀ x, P.Par x → x < a) :
    Cof S P a ↔ Cof N P a := by
  refine forall_congr' fun H => ?_
  rw [bel_sub h hS hN ha]
  exact imp_congr_right fun _ => exists_congr fun g => cop_sub h hS hN ha hP

theorem ref1_sub {a : A} {b : List A} (ha : a ∈ N.E) (hb : Pt N.E b) :
    Ref1 S a b ↔ Ref1 N a b := by
  constructor
  · intro h1 P hP g hg hgb ht
    exact (cof_sub h hS hN ha hP).1
      (h1 P hP g ((rea_sub h hS hN (fun x hx => par_mem hN hg hx) hg.mem).2 hg) hgb ht)
  · intro h1 P hP g hg hgb ht
    refine (cof_sub h hS hN ha hP).2 (h1 P hP g ?_ hgb ht)
    exact (rea_sub h hS hN (fun x hx => h.ini x (par_mem hS hg hx) a ha (hP x hx))
      fun i => (h.pt_lt (pt_single.2 (hg.mem i)) hb (hgb i).2).1 _ (by simp)).1 hg

theorem ref2_sub {a b : A} (ha : a ∈ N.E) (hb : b ∈ N.E) : Ref2 S a b ↔ Ref2 N a b := by
  constructor
  · intro h1 P hP g hg hgb H hH
    obtain ⟨g', h2, h3⟩ := h1 P hP g
      ((rea_sub h hS hN (fun x hx => par_mem hN hg hx) hg.mem).2 hg) hgb H ((bel_sub h hS hN ha).2 hH)
    have h4 := (cop_sub h hS hN ha hP).1 h2
    exact ⟨g', h4, fun i hi => (h.r1 (h4.1.mem i) (pt_single.2 ha)).1
      (h3 i ((h.r1 (hg.mem i) (pt_single.2 hb)).2 hi))⟩
  · intro h1 P hP g hg hgb H hH
    have hgN : ∀ i, g i ∈ N.E := fun i => h.ini _ (hg.mem i) b hb (hgb i).2
    obtain ⟨g', h2, h3⟩ := h1 P hP g
      ((rea_sub h hS hN (fun x hx => h.ini x (par_mem hS hg hx) a ha (hP x hx)) hgN).1 hg) hgb H
      ((bel_sub h hS hN ha).1 hH)
    exact ⟨g', (cop_sub h hS hN ha hP).2 h2, fun i hi => (h.r1 (h2.1.mem i) (pt_single.2 ha)).2
      (h3 i ((h.r1 (hgN i) (pt_single.2 hb)).1 hi))⟩

theorem up_sub {a b : A} (ha : a ∈ N.E) (hb : b ∈ N.E) (hab : a < b) : Up S a b ↔ Up N a b := by
  refine forall_congr' fun P => forall_congr' fun hP => ?_
  rw [cof_sub h hS hN ha hP, cof_sub h hS hN hb fun x hx => (hP x hx).trans hab]

end subref

/-! ## Isomorphic copies -/

/-- f and f' are inverse coverings -/
structure Iso {B : Type*} [LinearOrder B] (K : Str B) (S : Str A) (f : B → A) (f' : A → B) :
    Prop where
  c : Cov K S f
  c' : Cov S K f'
  l : ∀ x ∈ K.E, f' (f x) = x
  r : ∀ y ∈ S.E, f (f' y) = y

section iso

variable {B : Type*} [LinearOrder B] {K : Str B} {S : Str A} {f : B → A} {f' : A → B}
  (h : Iso K S f f') (hK : Laws K) (hS : Laws S)

include h hK hS

theorem iso_cop {P : Tm A} {a : A} (ha : a ∈ S.E) (hP : ∀ x, P.Par x → x ∈ S.E) {H : Finset B}
    {g : Fin P.n → B} (hg : Cop K (P.map f') (f' a) H g) (H' : Finset A)
    (hH' : ∀ x ∈ H', x ∈ S.E ∧ f' x ∈ H) (hHE : ∀ x ∈ H, x ∈ K.E) :
    Cop S P a H' fun i => f (g i) := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨?_, fun i => ⟨?_, fun x hx => ?_⟩⟩
  · have h3 : Rea S P (f ∘ f') (fun i => f (g i)) := (rea_map (f := f') (φ := f)).1 (rea_cov h.c h1)
    exact rea_congr (fun x hx => h.r x (hP x hx)) h3
  · rw [← h.r a ha]
    exact h.c.mono _ (h1.mem i) _ (h.c'.mem a ha) (h2 i).1
  · obtain ⟨h3, h4⟩ := hH' x hx
    rw [← h.r x h3]
    exact h.c.mono _ (hHE _ h4) _ (h1.mem i) ((h2 i).2 _ h4)

theorem iso_par {P : Tm A} {a : A} (ha : a ∈ S.E) (hP : ∀ x, P.Par x → x ∈ S.E ∧ x < a) :
    ∀ x, (P.map f').Par x → x < f' a := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := map_par.1 hy
  exact h.c'.mono x (hP x hx).1 a ha (hP x hx).2

theorem iso_bel {a : A} (ha : a ∈ S.E) {H : Finset A} (hH : Bel S a H) [DecidableEq B] :
    Bel K (f' a) (H.image f') := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨h.c'.mem x (hH x hx).1, h.c'.mono x (hH x hx).1 a ha (hH x hx).2⟩

theorem iso_ref1 {a : A} {b : List A} (ha : a ∈ S.E) (hb : Pt S.E b)
    (h1 : Ref1 K (f' a) (b.map f')) : Ref1 S a b := by
  classical
  intro P hP g hg hgb ht H hH
  have hPE : ∀ x, P.Par x → x ∈ S.E := fun x hx => par_mem hS hg hx
  have hK' : Rea K (P.map f') id (fun i => f' (g i)) := rea_map.2 (rea_cov h.c' hg)
  obtain ⟨g', hg'⟩ := h1 (P.map f') (iso_par h hK hS ha fun x hx => ⟨hPE x hx, hP x hx⟩) _ hK' (by
      intro i
      refine ⟨?_, map_lt_on (l := [g i]) h.c'.mono (by simpa using hg.mem i) hb.1 (hgb i).2⟩
      rcases (hgb i).1.eq_or_lt with h3 | h3
      · rw [h3]
      · exact (h.c'.mono _ ha _ (hg.mem i) h3).le) (by
      intro i t hit
      obtain ⟨r, hr, rfl⟩ := mem_map1.1 hit
      have h2 := map_lt_on h.c'.mono (hS.s1 (hg.r1 i r hr)).2.1.1 hb.1 (ht i r hr)
      rw [map_ev (φ := id) (w := g) (ψ := f') (g := fun i => f' (g i))
        (fun _ _ => rfl) fun _ => rfl] at h2
      exact (ev_ev id (fun i => f' (g i)) f' r).trans_lt h2) _ (iso_bel h hK hS ha hH)
  exact ⟨_, iso_cop h hK hS ha hPE hg' H (fun x hx => ⟨(hH x hx).1, Finset.mem_image_of_mem _ hx⟩)
    fun x hx => (iso_bel h hK hS ha hH x hx).1⟩

theorem iso_ref2 {a b : A} (hab : S.R2 a b) (h1 : Ref2 K (f' a) (f' b)) : Ref2 S a b := by
  classical
  intro P hP g hg hgb H hH
  obtain ⟨ha, hb, -⟩ := hS.s2 hab
  have hPE : ∀ x, P.Par x → x ∈ S.E := fun x hx => par_mem hS hg hx
  have hK' : Rea K (P.map f') id (fun i => f' (g i)) := rea_map.2 (rea_cov h.c' hg)
  obtain ⟨g', hg', hm⟩ := h1 (P.map f') (iso_par h hK hS ha fun x hx => ⟨hPE x hx, hP x hx⟩) _ hK'
    (by
      intro i
      refine ⟨?_, h.c'.mono _ (hg.mem i) _ hb (hgb i).2⟩
      rcases (hgb i).1.eq_or_lt with h3 | h3
      · rw [h3]
      · exact (h.c'.mono _ ha _ (hg.mem i) h3).le) _ (iso_bel h hK hS ha hH)
  refine ⟨_, iso_cop h hK hS ha hPE hg' H (fun x hx => ⟨(hH x hx).1, Finset.mem_image_of_mem _ hx⟩)
    (fun x hx => (iso_bel h hK hS ha hH x hx).1), fun i hi => ?_⟩
  have h5 := h.c.r1 (hm i (h.c'.r1 hi))
  simp only [List.map_cons, List.map_nil] at h5
  rwa [h.r a ha] at h5

theorem iso_up {a b : A} (hab : S.R2 a b) (h1 : Up K (f' a) (f' b)) : Up S a b := by
  classical
  intro P hP hco H hH
  obtain ⟨ha, hb, hlt⟩ := hS.s2 hab
  have hPE : ∀ x, P.Par x → x ∈ S.E := by
    obtain ⟨g, hg, -⟩ := hco ∅ (by simp [Bel])
    exact fun x hx => par_mem hS hg hx
  obtain ⟨g', hg'⟩ := h1 (P.map f') (iso_par h hK hS ha fun x hx => ⟨hPE x hx, hP x hx⟩) (by
      intro H' hH'
      obtain ⟨g, hg1, hg2⟩ := hco (H'.image f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        refine ⟨h.c.mem x (hH' x hx).1, ?_⟩
        rw [← h.r a ha]
        exact h.c.mono _ (hH' x hx).1 _ (h.c'.mem a ha) (hH' x hx).2)
      refine ⟨fun i => f' (g i), rea_map.2 (rea_cov h.c' hg1), fun i => ⟨h.c'.mono _ (hg1.mem i) _ ha
        (hg2 i).1, fun x hx => ?_⟩⟩
      rw [← h.l x (hH' x hx).1]
      exact h.c'.mono _ (h.c.mem x (hH' x hx).1) _ (hg1.mem i)
        ((hg2 i).2 _ (Finset.mem_image_of_mem _ hx))) _ (iso_bel h hK hS hb hH)
  exact ⟨_, iso_cop h hK hS hb hPE hg' H (fun x hx => ⟨(hH x hx).1, Finset.mem_image_of_mem _ hx⟩)
    fun x hx => (iso_bel h hK hS hb hH x hx).1⟩

end iso

/-- the image of a structure under f -/
def push {B : Type*} [LinearOrder B] (K : Str B) (f : B → A) : Str A where
  E := f '' K.E
  R1 y l := ∃ x m, y = f x ∧ l = m.map f ∧ K.R1 x m
  R2 y z := ∃ x x', y = f x ∧ z = f x' ∧ K.R2 x x'
  G := f '' K.G

theorem push_iso {B : Type*} [LinearOrder B] {K : Str B} {f : B → A} {f' : A → B} (hK : Laws K)
    (hf : ∀ x ∈ K.E, ∀ y ∈ K.E, x < y → f x < f y) (hl : ∀ x ∈ K.E, f' (f x) = x) :
    Laws (push K f) ∧ Iso K (push K f) f f' := by
  have hinj : ∀ x ∈ K.E, ∀ y ∈ K.E, f x = f y → x = y := fun x hx y hy h => by
    rw [← hl x hx, h, hl y hy]
  have hlist : ∀ m m', Pt K.E m → Pt K.E m' → m.map f = m'.map f → m = m' := by
    intro m m' hm hm' h
    have h1 : ∀ m, Pt K.E m → (m.map f).map f' = m := by
      intro m hm
      rw [List.map_map]
      conv_rhs => rw [← List.map_id m]
      exact List.map_congr_left fun x hx => hl x (hm.1 x hx)
    rw [← h1 m hm, h, h1 m' hm']
  have hf' : ∀ y ∈ f '' K.E, ∀ z ∈ f '' K.E, y < z → f' y < f' z := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hl x hx, hl y hy]
    by_contra h'
    rcases (not_lt.1 h').eq_or_lt with h1 | h1
    · exact lt_irrefl _ (h1 ▸ h)
    · exact lt_asymm h (hf y hy x hx h1)
  have hs : ∀ {x l}, Pt K.E l → x ∈ K.E → ([f x] < l.map f ↔ [x] < l) := fun {x l} hl hx =>
    map_lt_iff (l := [x]) hf (by simpa using hx) hl.1
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨x, m, rfl, rfl, h⟩
      obtain ⟨h1, h2, h3⟩ := hK.s1 h
      exact ⟨⟨x, h1, rfl⟩, h2.map hf fun x hx => ⟨x, hx, rfl⟩, (hs h2 h1).2 h3⟩
    · rintro _ _ ⟨x, y, rfl, rfl, h⟩
      obtain ⟨h1, h2, h3⟩ := hK.s2 h
      exact ⟨⟨x, h1, rfl⟩, ⟨y, h2, rfl⟩, hf x h1 y h2 h3⟩
    · rintro _ l _ ⟨x, m, rfl, rfl, h⟩ hlp hx hlt
      obtain ⟨h1, h2, h3⟩ := hK.s1 h
      have hl1 : (l.map f').map f = l := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id l]
        refine List.map_congr_left fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := hlp.1 y hy
        change f (f' (f z)) = f z
        rw [hl z hz]
      have hl2 : Pt K.E (l.map f') := hlp.map hf' (by rintro _ ⟨z, hz, rfl⟩; rw [hl z hz]; exact hz)
      rw [← hl1] at hx hlt
      exact ⟨x, l.map f', rfl, hl1.symm, hK.btw h hl2 ((hs hl2 h1).1 hx)
        ((map_le_iff hf hl2.1 h2.1).1 hlt)⟩
    · rintro _ _ ⟨x, y, rfl, rfl, h⟩; exact ⟨x, [y], rfl, rfl, hK.sub h⟩
    · rintro _ _ _ ⟨x, m, rfl, h1, h2⟩ ⟨y, m', rfl, rfl, h3⟩
      have h4 : m = [y] := hlist m [y] (hK.s1 h2).2.1 (pt_single.2 (hK.s1 h3).1) h1.symm
      subst h4
      exact ⟨x, m', rfl, rfl, hK.tr1 h2 h3⟩
    · rintro _ _ _ ⟨x, y, rfl, rfl, h⟩ ⟨y', z, h1, rfl, h2⟩
      cases hinj y (hK.s2 h).2.1 y' (hK.s2 h2).1 h1
      exact ⟨x, z, rfl, rfl, hK.tr2 h h2⟩
    · rintro _ _ _ ⟨x, z, rfl, rfl, h⟩ ⟨y, m, rfl, h1, h2⟩ hxy
      have h4 : m = [z] := hlist m [z] (hK.s1 h2).2.1 (pt_single.2 (hK.s2 h).2.1) h1.symm
      subst h4
      refine ⟨x, y, rfl, rfl, hK.mix h h2 ?_⟩
      by_contra h'
      rcases (not_lt.1 h').eq_or_lt with h1 | h1
      · exact lt_irrefl _ (h1 ▸ hxy)
      · exact lt_asymm hxy (hf y (hK.s1 h2).1 x (hK.s2 h).1 h1)
  · refine ⟨⟨hf, fun x hx => ⟨x, hx, rfl⟩, fun h => ⟨_, _, rfl, rfl, h⟩, fun h => ⟨_, _, rfl, rfl, h⟩⟩,
      ⟨hf', ?_, ?_, ?_⟩, hl, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [hl x hx]; exact hx
    · rintro _ _ ⟨x, m, rfl, rfl, h⟩
      rw [hl x (hK.s1 h).1]
      have : (m.map f).map f' = m := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id m]
        exact List.map_congr_left fun x hx => hl x ((hK.s1 h).2.1.1 x hx)
      rwa [this]
    · rintro _ _ ⟨x, y, rfl, rfl, h⟩
      rwa [hl x (hK.s2 h).1, hl y (hK.s2 h).2.1]
    · rintro _ ⟨x, hx, rfl⟩; rw [hl x hx]

end LogicUnity.CrossRepo.RoadFree
