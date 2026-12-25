import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrAction
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily

/-!
# Names over all linear orders from the tower rule

* `Pointed n X`: a diagram over the linear order X with one of its points. `Pointed.site`: its name, in the linear order `Site n X`: low ordinals, then pairs
  (x,ρ) with x in X, then the n+2 points of the end chain.
* `common`: **finitely many names over X are the names of points of one diagram, and there their order and both relations are those of the finite
  pattern.** So order and relations are read from diagrams; the relations `Site.one` and `Site.two` only write them down by cases.
* `site_map`: the rule moves the names. `one_map`, `two_map`, `map_lt`: every order embedding preserves and reflects the order and both relations.
  `site_supp`: supports, with at most one point.
* `site_wf`: over a well-order the names are well-ordered.
* `ord_onto`: over ℕ the names are the ordinals below the end of the marks and the n+2 ordinals of the end chain; `ord_rel`: with their order, R₁ and R₂.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal
open Chain

universe u v w

namespace Twr

/-! ### Sites -/

/-- The values over X. -/
inductive Site (n : ℕ) (X : Type u) where
  | low (a : Ordinal.{0})
  | mid (x : X) (a : Ordinal.{0})
  | tail (i : Fin (n+2))

namespace Site
variable {n : ℕ} {X : Type u} {Y : Type v} {Z : Type w}

def enc : Site n X → Ordinal.{0} ⊕ₗ ((X ×ₗ Ordinal.{0}) ⊕ₗ Fin (n+2))
  | .low a => toLex (.inl a)
  | .mid x a => toLex (.inr (toLex (.inl (toLex (x,a)))))
  | .tail i => toLex (.inr (toLex (.inr i)))

theorem enc_injective : Function.Injective (enc (n := n) (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enc]

noncomputable instance [LinearOrder X] : LinearOrder (Site n X) := LinearOrder.lift' enc enc_injective

/-- **Over a well-order the names are well-ordered.** -/
instance wf [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (Site n X) := by
  haveI a : WellFoundedLT (X ×ₗ Ordinal.{0}) := ⟨InvImage.wf ofLex (WellFounded.prod_lex wellFounded_lt wellFounded_lt)⟩
  haveI b : WellFoundedLT ((X ×ₗ Ordinal.{0}) ⊕ₗ Fin (n+2)) := ⟨InvImage.wf ofLex (Sum.lex_wf wellFounded_lt wellFounded_lt)⟩
  haveI c : WellFoundedLT (Ordinal.{0} ⊕ₗ ((X ×ₗ Ordinal.{0}) ⊕ₗ Fin (n+2))) :=
    ⟨InvImage.wf ofLex (Sum.lex_wf wellFounded_lt wellFounded_lt)⟩
  exact ⟨InvImage.wf enc c.wf⟩

/-- The move of the values. -/
def map (e : X → Y) : Site n X → Site n Y
  | .low a => .low a
  | .mid x a => .mid (e x) a
  | .tail i => .tail i

theorem map_id (a : Site n X) : a.map id = a := by cases a <;> rfl
theorem map_comp (d : Y → Z) (e : X → Y) (a : Site n X) : a.map (d ∘ e) = (a.map e).map d := by cases a <;> rfl

variable [LinearOrder X] [LinearOrder Y]

theorem lt_def (a b : Site n X) : a < b ↔ enc a < enc b := Iff.rfl

theorem map_lt (e : X ↪o Y) (a b : Site n X) : a.map e < b.map e ↔ a < b := by
  cases a <;> cases b <;> simp [lt_def,map,enc,Prod.Lex.toLex_lt_toLex]

theorem map_inj (e : X ↪o Y) {a b : Site n X} (h : a.map e = b.map e) : a = b := by
  cases a <;> cases b <;> simp_all [map]

/-- The relation R₁ between values. -/
def one : Site n X → Site n X → Prop
  | .low a, .low b => R1 a b
  | .mid x a, .mid y b => (a = 0 ∧ x ≤ y) ∨ (x = y ∧ 0 < a ∧ R1 a b)
  | .mid _ a, .tail _ => a = 0
  | .tail i, .tail j => i ≤ j
  | _, _ => False

/-- The relation R₂ between values. -/
def two : Site n X → Site n X → Prop
  | .low a, .low b => R2 a b
  | .mid x a, .mid y b => x = y ∧ R2 a b
  | .tail i, .tail j => i ≤ j
  | _, _ => False

/-- **All maps preserve and reflect both relations.** -/
theorem one_map (e : X ↪o Y) (a b : Site n X) : one (a.map e) (b.map e) ↔ one a b := by
  cases a <;> cases b <;> simp [one,map]
theorem two_map (e : X ↪o Y) (a b : Site n X) : two (a.map e) (b.map e) ↔ two a b := by
  cases a <;> cases b <;> simp [two,map]

/-- The parameters in a value. -/
def supp : Site n X → Set X
  | .mid x _ => {x}
  | _ => ∅

omit [LinearOrder X] [LinearOrder Y] in
theorem map_supp (p q : X → Y) (a : Site n X) : a.map p = a.map q ↔ ∀ x ∈ a.supp, p x = q x := by
  cases a <;> simp [map,supp]

/-- The ordinal of a value over ℕ. -/
noncomputable def ord : Site n ℕ → Ordinal.{0}
  | .low a => a
  | .mid k a => post n k + a
  | .tail i => ends n i

end Site

/-! ### Names -/

/-- A diagram over X with one of its points. -/
structure Pointed (n : ℕ) (X : Type u) [LinearOrder X] where
  D : Tower n X
  point : Spot n X
  mem : ∃ S, point ∈ (pict D S).U

section
variable {n : ℕ} {X : Type u} {Y : Type v} {Z : Type w} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

noncomputable def site (D : Tower n X) : Spot n X → Site n X
  | .low q => .low (D.low.lab q)
  | .mark x => .mid x 0
  | .inner x q => .mid x (1 + (D.block x).lab q)
  | .tail i => .tail i

noncomputable def Pointed.site (N : Pointed n X) : Site n X := Twr.site N.D N.point

/-- The rule on names. -/
noncomputable def Pointed.map (e : X ↪o Y) (N : Pointed n X) : Pointed n Y :=
  ⟨N.D.map e,N.point.map e,by
    classical
    obtain ⟨S,h⟩ := N.mem
    exact ⟨S.image e,in_map e N.D (fun x hx => Finset.mem_image_of_mem _ hx) h⟩⟩

/-- **The rule moves the name.** -/
theorem site_map (e : X ↪o Y) (N : Pointed n X) : (N.map e).site = N.site.map e := by
  obtain ⟨D,p,h⟩ := N
  change site (D.map e) (p.map e) = (site D p).map e
  cases p with
  | inner x q =>
    change Site.mid (e x) (1 + ((D.map e).block (e x)).lab q) = Site.mid (e x) _
    rw [Tower.map_block]
  | _ => rfl

theorem site_supp (p q : X ↪o Y) (N : Pointed n X) : (N.map p).site = (N.map q).site ↔ ∀ x ∈ N.site.supp, p x = q x := by
  rw [site_map,site_map]; exact Site.map_supp _ _ _

/-- Within a diagram the order of the values is the order of the points. -/
theorem site_lt {D : Tower n X} {S : Finset X} {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) (l : a < b) :
    site D a < site D b := by
  cases a <;> cases b <;> simp only [in_low,in_mark,in_inner,Spot.low_low,Spot.mark_low,Spot.mark_mark,Spot.mark_inner,
    Spot.inner_low,Spot.inner_mark,Spot.inner_inner,Spot.tail_low,Spot.tail_mark,Spot.tail_inner,Spot.tail_tail] at ha hb l <;>
    simp only [site,Site.lt_def,Site.enc,Sum.Lex.inl_lt_inl_iff,Sum.Lex.inr_lt_inr_iff,Sum.Lex.inl_lt_inr,
      Prod.Lex.toLex_lt_toLex]
  case low.low => exact Piece.lab_lt ha hb l
  case mark.mark => exact Or.inl l
  case mark.inner => rcases l.lt_or_eq with l|l; exacts [Or.inl l,Or.inr ⟨l,one_add_pos _⟩]
  case inner.mark => exact Or.inl l
  case inner.inner =>
    rcases l with l|⟨rfl,l⟩
    · exact Or.inl l
    · exact Or.inr ⟨rfl,(add_lt_add_iff_left _).mpr (Piece.lab_lt ha.2 hb.2 l)⟩
  case tail.tail => exact l

/-- **Within a diagram the relations between the values are the relations of the finite pattern.** -/
theorem site_rel {D : Tower n X} {S : Finset X} {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) :
    ((site D a).one (site D b) ↔ D.one a b) ∧ ((site D a).two (site D b) ↔ D.two a b) := by
  have no (c : Ordinal.{0}) : (1 : Ordinal.{0}) + c ≠ 0 := (one_add_pos c).ne'
  have down {c : Ordinal.{0}} : ¬ R1 (1 + c) 0 := fun h => absurd (R1_le h) (not_le.mpr (one_add_pos c))
  cases a <;> cases b <;> (try simp only [in_low,in_mark,in_inner] at ha hb) <;>
    simp only [site,Site.one,Site.two,Tower.one,Tower.two]
  case low.low => exact ⟨(Piece.lab_one ha hb).symm,(Piece.lab_two ha hb).symm⟩
  case low.mark => simp
  case low.inner => simp
  case low.tail => simp
  case mark.low => simp
  case mark.mark => exact ⟨by simp,⟨fun h => h.1,fun h => ⟨h,R2_refl _⟩⟩⟩
  case mark.inner => exact ⟨by simp,iff_of_false (fun h => zero_free (one_add_pos _) (R2_R1 h.2)) id⟩
  case mark.tail => simp
  case inner.low => simp
  case inner.mark =>
    refine ⟨iff_of_false ?_ id,iff_of_false (fun h => down (R2_R1 h.2)) id⟩
    rintro (h|⟨-,-,h⟩)
    · exact no _ h.1
    · exact down h
  case inner.inner x p y q =>
    constructor
    · constructor
      · rintro (h|⟨rfl,-,h⟩)
        · exact (no _ h.1).elim
        · exact ⟨rfl,(Piece.lab_one ha.2 hb.2).mpr ((one_add_rel _ _).1.mp h)⟩
      · rintro ⟨rfl,h⟩
        exact Or.inr ⟨rfl,one_add_pos _,(one_add_rel _ _).1.mpr ((Piece.lab_one ha.2 hb.2).mp h)⟩
    · constructor
      · rintro ⟨rfl,h⟩; exact ⟨rfl,(Piece.lab_two ha.2 hb.2).mpr ((one_add_rel _ _).2.mp h)⟩
      · rintro ⟨rfl,h⟩; exact ⟨rfl,(one_add_rel _ _).2.mpr ((Piece.lab_two ha.2 hb.2).mp h)⟩
  case inner.tail => exact ⟨iff_of_false (no _) id,trivial⟩
  case tail.low => simp
  case tail.mark => simp
  case tail.inner => simp
  case tail.tail => simp

end

/-! ### Finitely many names in one diagram -/

/-- Finitely many ordinals below `block n` are values of one piece. -/
theorem piece_values {n : ℕ} (F : Finset Ordinal.{0}) (h : ∀ a ∈ F, a < block n) : ∃ A : Piece n, ∀ a ∈ F, ∃ q ∈ A.P.U, A.lab q = a := by
  classical
  have ex : ∃ U : Finset Ordinal.{0}, IsominimalOrdinalSet U ∧ insert 0 F ⊆ U := by
    have core {a : Ordinal.{0}} (l : a < block n) : ∃ U : Finset Ordinal.{0}, a ∈ U ∧ IsominimalOrdinalSet U :=
      (isominimal_core_iff_lt a).mpr (l.trans ((block_lt_tip n).trans (tip_core n)))
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨U,m,i⟩ := core (block_pos n)
      exact ⟨U,i,by simpa using m⟩
    | insert a F _ ih =>
      obtain ⟨U,i,s⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
      obtain ⟨V,m,j⟩ := core (h a (Finset.mem_insert_self _ _))
      refine ⟨U ∪ V,i.union j,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_union_left _ (s (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_union_right _ m
      · exact Finset.mem_union_left _ (s (Finset.mem_insert_of_mem hx))
  obtain ⟨U,iU,sU⟩ := ex
  let V := U.filter (· < block n)
  have sub : V ⊆ U := Finset.filter_subset _ _
  have low : ∀ x ∈ U, ∀ y ∈ V, x ≤ y → x ∈ V := fun x hx y hy l =>
    Finset.mem_filter.mpr ⟨hx,l.trans_lt (Finset.mem_filter.mp hy).2⟩
  have iV : IsominimalOrdinalSet V := iU.of_initial_correct sub low ((Str.kCorrect_one_iff_no_crossing sub low).mpr
    fun x hx y hy r => by
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      by_contra t
      exact under_free n (Finset.mem_filter.mp hx).2 (not_lt.mp t) r)
  obtain ⟨g,mg⟩ := numbering V
  let f : Ordinal.{0} → ℚ := fun x => g x
  have mf : ∀ x ∈ V, ∀ y ∈ V, x < y → f x < f y := fun x hx y hy l => Nat.cast_lt.mpr (mg hx hy l)
  have inj : Set.InjOn f V := by
    intro x hx y hy e
    rcases lt_trichotomy x y with l|l|l
    · exact absurd e (mf x hx y hy l).ne
    · exact l
    · exact absurd e (mf y hy x hx l).ne'
  have e := Str.map_isIso (Str.ofOrdinals V) f mf
  let i : ℚ → Ordinal.{0} := Function.invFunOn f V
  have iv {x} (hx : x ∈ V) : i (f x) = x := inj (Function.invFunOn_mem ⟨x,hx,rfl⟩) hx (Function.invFunOn_eq ⟨x,hx,rfl⟩)
  have pre {q} (hq : q ∈ ((Str.ofOrdinals V).map f).U) : ∃ x ∈ V, f x = q := Finset.mem_image.mp hq
  let A : Piece n := ⟨(Str.ofOrdinals V).map f,e.isPattern (Str.ofOrdinals_isPattern V),by
    intro Y hY line
    by_contra t
    have m : ∀ x ∈ Y, ∀ y ∈ Y, x < y → i x < i y := by
      intro x hx y hy l
      obtain ⟨u,hu,rfl⟩ := pre (hY hx)
      obtain ⟨v,hv,rfl⟩ := pre (hY hy)
      rw [iv hu,iv hv]; exact (e.lt_iff hu hv).mp l
    refine tip_least n (Long.less (n := Y.card) ⟨Y.image i,card_image_of_mono Y i m,?_,?_⟩ (by omega))
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := pre (hY hq)
      rw [iv hx]; exact (Finset.mem_filter.mp hx).2.trans (block_lt_tip n)
    · intro x hx y hy l
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      have pq : p ≤ q := by
        by_contra t
        exact absurd (m q hq p hp (not_le.mp t)) (not_lt.mpr l)
      have r := line p hp q hq pq
      obtain ⟨u,hu,rfl⟩ := pre (hY hp)
      obtain ⟨v,hv,rfl⟩ := pre (hY hq)
      rw [iv hu,iv hv]; exact (e.2.2 u hu v hv).2.mpr r⟩
  refine ⟨A,fun a ha => ?_⟩
  have av : a ∈ V := Finset.mem_filter.mpr ⟨sU (Finset.mem_insert_of_mem ha),h a ha⟩
  refine ⟨f a,e.mem av,le_antisymm ?_ ?_⟩
  · have cov : A.P.CoveringR i := by
      refine ⟨?_,?_,?_⟩ <;> intro p hp q hq r <;> obtain ⟨x,hx,rfl⟩ := pre hp <;>
        obtain ⟨y,hy,rfl⟩ := pre hq <;> rw [iv hx,iv hy]
      · exact (e.lt_iff hx hy).mp r
      · exact (e.2.2 x hx y hy).1.mpr r
      · exact (e.2.2 x hx y hy).2.mpr r
    exact (A.lab_least cov (e.mem av)).trans (iv av).le
  · refine iV.le_covering (g := fun x => A.lab (f x)) ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ av
    · exact Piece.lab_lt (e.mem hx) (e.mem hy) (mf x hx y hy l)
    · exact (Piece.lab_one (e.mem hx) (e.mem hy)).mp ((e.2.2 x hx y hy).1.mp r)
    · exact (Piece.lab_two (e.mem hx) (e.mem hy)).mp ((e.2.2 x hx y hy).2.mp r)

section
variable {n : ℕ} {X : Type u} [LinearOrder X]

/-- The values that are names. -/
def Site.Fine : Site n X → Prop
  | .low a => a < block n
  | .mid _ a => a < block n
  | .tail _ => True

theorem site_fine (N : Pointed n X) : N.site.Fine := by
  obtain ⟨D,p,S,h⟩ := N
  cases p with
  | low q => exact Piece.lab_block (in_low.mp h)
  | mark x => exact block_pos n
  | inner x q => exact one_add_block (Piece.lab_block (in_inner.mp h).2)
  | tail i => trivial

/-- **Finitely many values are the values of points of one diagram.** -/
theorem fine_common (F : Finset (Site n X)) (h : ∀ s ∈ F, s.Fine) :
    ∃ (D : Tower n X) (S : Finset X), ∀ s ∈ F, ∃ a ∈ (pict D S).U, site D a = s := by
  classical
  let val : Site n X → Ordinal.{0} := fun | .low a => a | .mid _ a => a - 1 | .tail _ => 0
  let par : Site n X → Finset X := fun | .mid x _ => {x} | _ => ∅
  obtain ⟨A,hA⟩ := piece_values (n := n) (F.image val) (by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    have := h s hs
    cases s with
    | low a => exact this
    | mid x a => exact (Ordinal.sub_le_self a 1).trans_lt this
    | tail i => exact block_pos n)
  refine ⟨⟨A,fun _ => A⟩,F.biUnion par,fun s hs => ?_⟩
  obtain ⟨q,hq,e⟩ := hA _ (Finset.mem_image_of_mem val hs)
  cases s with
  | low a => exact ⟨.low q,in_low.mpr hq,congrArg Site.low e⟩
  | mid x a =>
    have mx : x ∈ F.biUnion par := Finset.mem_biUnion.mpr ⟨_,hs,Finset.mem_singleton_self x⟩
    rcases zero_or a with p|rfl
    · refine ⟨.inner x q,in_inner.mpr ⟨mx,hq⟩,?_⟩
      change Site.mid x (1 + A.lab q) = _
      rw [e]; exact congrArg _ (add_split (one_le_of p))
    · exact ⟨.mark x,in_mark.mpr mx,rfl⟩
  | tail i => exact ⟨.tail i,in_tail,rfl⟩

theorem fine_name {s : Site n X} (h : s.Fine) : ∃ N : Pointed n X, N.site = s := by
  classical
  obtain ⟨D,S,k⟩ := fine_common {s} fun t ht => by rw [Finset.mem_singleton.mp ht]; exact h
  obtain ⟨a,ha,e⟩ := k s (Finset.mem_singleton_self s)
  exact ⟨⟨D,a,S,ha⟩,e⟩

/-- **The support condition**: a name whose parameter lies in the range of e comes from there. -/
theorem site_whole {Y : Type v} [LinearOrder Y] (e : X ↪o Y) (N : Pointed n Y) (h : ∀ y ∈ N.site.supp, y ∈ Set.range e) :
    ∃ M : Pointed n X, (M.map e).site = N.site := by
  have f := site_fine N
  suffices k : ∃ s : Site n X, s.Fine ∧ s.map e = N.site by
    obtain ⟨s,fs,q⟩ := k
    obtain ⟨M,rfl⟩ := fine_name fs
    exact ⟨M,(site_map _ _).trans q⟩
  revert f h
  cases N.site with
  | low a => exact fun _ f => ⟨.low a,f,rfl⟩
  | tail i => exact fun _ f => ⟨.tail i,f,rfl⟩
  | mid y a =>
    intro h f
    obtain ⟨x,rfl⟩ := h y rfl
    exact ⟨.mid x a,f,rfl⟩

/-- **Order and both relations between names are read from a diagram**: finitely many names over X are the names of points of one diagram D on finitely many
marks S, and between these points the order and the relations are those of the finite pattern `pict D S`. -/
theorem common {ι : Type} [Finite ι] (N : ι → Pointed n X) : ∃ (D : Tower n X) (S : Finset X) (a : ι → Spot n X),
    (∀ i, a i ∈ (pict D S).U ∧ site D (a i) = (N i).site) ∧
    ∀ i j, ((N i).site = (N j).site ↔ a i = a j) ∧ ((N i).site < (N j).site ↔ a i < a j) ∧
      ((N i).site.one (N j).site ↔ (pict D S).r₁ (a i) (a j)) ∧ ((N i).site.two (N j).site ↔ (pict D S).r₂ (a i) (a j)) := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨D,S,k⟩ := fine_common (Finset.univ.image fun i => (N i).site) fun s hs => by
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hs; exact site_fine _
  choose a ha e using fun i => k (N i).site (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨D,S,a,fun i => ⟨ha i,e i⟩,fun i j => ?_⟩
  rw [← e i,← e j]
  have up (i j) (l : a i < a j) := site_lt (ha i) (ha j) l
  refine ⟨⟨fun h => ?_,congrArg _⟩,⟨fun h => ?_,up i j⟩,(site_rel (ha i) (ha j)).1,(site_rel (ha i) (ha j)).2⟩
  · rcases lt_trichotomy (a i) (a j) with l|l|l
    · exact absurd h (up _ _ l).ne
    · exact l
    · exact absurd h (up _ _ l).ne'
  · rcases lt_trichotomy (a i) (a j) with l|l|l
    · exact l
    · rw [l] at h; exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (up _ _ l)).elim

end

/-! ### Over ℕ -/

variable {n : ℕ}

theorem site_ord (D : Tower n ℕ) (a : Spot n ℕ) : (site D a).ord = val id D a := by
  cases a with
  | mark k => exact add_zero _
  | _ => rfl

/-- **Over ℕ the order and the relations of names are those of the ordinals.** -/
theorem ord_rel (M N : Pointed n ℕ) : (M.site = N.site ↔ M.site.ord = N.site.ord) ∧ (M.site < N.site ↔ M.site.ord < N.site.ord) ∧
    (M.site.one N.site ↔ R1 M.site.ord N.site.ord) ∧ (M.site.two N.site ↔ R2 M.site.ord N.site.ord) := by
  obtain ⟨D,S,a,h,k⟩ := common (fun i : Bool => cond i M N)
  have e := (h true).2
  have e' := (h false).2
  have q := k true false
  simp only [cond_true,cond_false] at e e' q
  have iso := pict_iso (n := n) (D := D) (g := id) (S := S) fun _ _ _ _ l => l
  have r := iso.2.2 _ (h true).1 _ (h false).1
  have l := iso.lt_iff (h true).1 (h false).1
  have l' := iso.lt_iff (h false).1 (h true).1
  rw [← site_ord,← site_ord,e,e'] at l l' r
  refine ⟨⟨fun h => h ▸ rfl,fun h => q.1.mpr ?_⟩,q.2.1.trans l.symm,q.2.2.1.trans r.1,q.2.2.2.trans r.2⟩
  rcases lt_trichotomy (a true) (a false) with t|t|t
  · exact absurd h (l.mpr t).ne
  · exact t
  · exact absurd h (l'.mpr t).ne'

/-- **Over ℕ the names are the ordinals below the end of the marks, and the ordinals of the end chain.** -/
theorem ord_onto (a : Ordinal.{0}) : (∃ N : Pointed n ℕ, N.site.ord = a) ↔ (∃ k, a < post n k) ∨ ∃ i, a = ends n i := by
  constructor
  · rintro ⟨N,rfl⟩
    have f := site_fine N
    revert f
    cases N.site with
    | low a => exact fun f => Or.inl ⟨0,by rw [post_zero]; exact f⟩
    | mid k a => exact fun f => Or.inl ⟨k+1,in_block k f⟩
    | tail i => exact fun _ => Or.inr ⟨i,rfl⟩
  · have mk {s : Site n ℕ} (h : s.Fine) (e : s.ord = a) : ∃ N : Pointed n ℕ, N.site.ord = a := by
      obtain ⟨N,q⟩ := fine_name h; exact ⟨N,by rw [q,e]⟩
    rintro (⟨k,l⟩|⟨i,rfl⟩)
    · rcases spots (n := n) a with t|⟨j,ρ,t,rfl⟩|t
      · exact mk (s := .low a) t rfl
      · exact mk (s := .mid j ρ) t rfl
      · exact absurd (t k) (not_le.mpr l)
    · exact mk (s := .tail i) trivial rfl

/-- The move of the names over ℕ is `shove`. -/
theorem ord_map (h : ℕ ↪o ℕ) (N : Pointed n ℕ) : (N.map h).site.ord = shove n h N.site.ord := by
  obtain ⟨D,a,S,m⟩ := N
  change (site (D.map h) (a.map h)).ord = shove n h (site D a).ord
  rw [site_ord,site_ord]; exact val_move h m

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.common
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.ord_rel
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.ord_onto
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.ord_map
