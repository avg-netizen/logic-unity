import TorFind

/-!
# The plan read off a pattern gives the name
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal
open Chain

namespace Twr

/-- g is the least copy of the pattern c. -/
structure Code.Best (c : Code) (g : ℕ → Ordinal.{0}) : Prop where
  iso : c.str.IsIso (Str.ofOrdinals (c.str.U.image g)) g
  least : ∀ f, c.str.CoveringR f → ∀ u < c.size, g u ≤ f u

namespace Code.Best
variable {c : Code} {g : ℕ → Ordinal.{0}} (G : c.Best g)
include G

theorem lt {u w : ℕ} (hu : u < c.size) (hw : w < c.size) (l : u < w) : g u < g w :=
  G.iso.2.1 u (Finset.mem_range.mpr hu) w (Finset.mem_range.mpr hw) l
theorem mono {u w : ℕ} (hu : u < c.size) (hw : w < c.size) (l : u ≤ w) : g u ≤ g w := by
  rcases l.lt_or_eq with l|rfl
  · exact (G.lt hu hw l).le
  · exact le_rfl
theorem one {u w : ℕ} (hu : u < c.size) (hw : w < c.size) : (u,w) ∈ c.one ↔ R1 (g u) (g w) :=
  (G.iso.2.2 u (Finset.mem_range.mpr hu) w (Finset.mem_range.mpr hw)).1
theorem two {u w : ℕ} (hu : u < c.size) (hw : w < c.size) : (u,w) ∈ c.two ↔ R2 (g u) (g w) :=
  (G.iso.2.2 u (Finset.mem_range.mpr hu) w (Finset.mem_range.mpr hw)).2
theorem pat : c.str.IsPattern := isPattern_of_iso G.iso (Str.ofOrdinals_isPattern _)

/-- A pattern without a chain of n+2 points has its least copy below `block n`. -/
theorem low {n : ℕ} (h : Low (n+1) c.str) {u : ℕ} (hu : u < c.size) : g u < block n := by
  obtain ⟨f,F⟩ := low_cover n G.pat h (block_pos n)
  exact (G.least f ⟨F.mono,F.one,F.two⟩ u hu).trans_lt (F.below u (Finset.mem_range.mpr hu))

/-- The end of a chain of n+2 points is not below `tip n`. -/
theorem tip_le {n e : ℕ} (he : e < c.size) (t : c.tall (n+1) e = true) : tip n ≤ g e := by
  classical
  obtain ⟨Y,s,k,m,b,line⟩ := (tall_iff G.pat he).mp t
  have sz {y : ℕ} (hy : y ∈ Y) : y < c.size := Finset.mem_range.mp (s hy)
  by_contra l
  refine tip_least n ⟨Y.image g,?_,?_,?_⟩
  · rw [card_image_of_mono Y g fun x hx y hy l => G.lt (sz hx) (sz hy) l,k]
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact (G.mono (sz hu) he (b u hu)).trans_lt (not_le.mp l)
  · intro x hx y hy l
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have uw : u ≤ w := by
      by_contra t
      exact absurd (G.lt (sz hw) (sz hu) (not_le.mp t)) (not_lt.mpr l)
    exact (G.two (sz hu) (sz hw)).mp (line u hu w hw uw)

end Code.Best

/-- An ordinal ≤₁ some ordinal that is not below `tip n` is a mark or lies above all marks. -/
theorem spot_one {n : ℕ} {a b : Ordinal.{0}} (r : R1 a b) (t : tip n ≤ b) : (∃ k, a = post n k) ∨ ∀ k, post n k ≤ a := by
  rcases spots (n := n) a with l|⟨m,ρ,l,e⟩|l
  · exact (under_free n l ((block_lt_tip n).le.trans t) r).elim
  · rcases zero_or ρ with p|rfl
    · rw [e] at r
      exact (inside_free n m p l ((post_lt n _).le.trans t) r).elim
    · exact Or.inl ⟨m,by rw [e,add_zero]⟩
  · exact Or.inr l

theorem dots_mem_of {n : ℕ} {C : Plan} (g : C.ok n = true) {a : Dot} (ha : a ∈ C.dots n) :
    a.spot n ∈ (pict (C.read n) (Finset.range C.blocks.length)).U := (Plan.dots_mem g).mpr ⟨a,ha,rfl⟩

theorem spot_of_not_tail {n : ℕ} (C : Plan) {a : Dot} (g : C.ok n = true) (ha : a ∈ C.dots n) (t : ¬ a.isTail) (i : Fin (n+2)) :
    a.spot n < .tail i ∧ ∃ k, val id (C.read n) (a.spot n) < post n k := by
  have m := (dots_mem_of g ha)
  cases a with
  | tail i => exact (t trivial).elim
  | low q =>
    exact ⟨by simp [Dot.spot],0,by
      have := Piece.lab_block (in_low.mp m)
      rw [post_zero]; exact this⟩
  | mark k => exact ⟨by simp [Dot.spot],k+1,post_mono n (Nat.lt_succ_self k)⟩
  | inner k q => exact ⟨by simp [Dot.spot],k+1,inner_next (Piece.lab_block (in_inner.mp m).2)⟩

namespace Cuts
variable {c : Code} {e v m : ℕ} {z : ℕ → ℕ} (K : Cuts c e v m z)
include K

theorem split_ok {n : ℕ} (first : ∀ j < e, c.tall (n+1) j = false) : (c.split m z).ok n = true := by
  rw [Plan.ok,Bool.and_eq_true]
  refine ⟨cut_ok K.pat K.he.le first ((K.le (Nat.zero_le m) le_rfl).trans (K.last.le.trans K.hv)),
    List.all_eq_true.mpr fun d hd => ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact cut_ok K.pat K.he.le first ((K.next_le (List.mem_range.mp hk)).trans K.hv)

/-- **If the first mark goes to a mark, and v above all marks, then the plan gives the least copy of all points before v.** -/
theorem copy_eq {n : ℕ} (first : ∀ j < e, c.tall (n+1) j = false) (t : c.tall (n+1) e = true)
    {g : ℕ → Ordinal.{0}} (G : c.Best g) (vE : ∀ k, post n k ≤ g v) {j : ℕ} (pm : 0 < m) (zE : g (z 0) = post n j)
    {u : ℕ} (hu : u < v) : (c.split m z).copy n u = g u := by
  classical
  revert u
  let C := c.split m z
  have ok : C.ok n = true := K.split_ok first
  have ev := K.hv
  have es := K.he
  have vs : v < c.size := ev.trans_lt es
  have D {u : ℕ} (hu : u < v) := K.dot_num (n := n) hu
  have mD {u : ℕ} (hu : u < v) : C.dot n u ∈ C.dots n := Plan.dot_mem (D hu).1
  have mU {u : ℕ} (hu : u < v) : (C.dot n u).spot n ∈ (pict (C.read n) (Finset.range C.blocks.length)).U := dots_mem_of ok (mD hu)
  have iso := pict_iso (n := n) (D := C.read n) (g := id) (S := Finset.range C.blocks.length) fun _ _ _ _ l => l
  have R {u w : ℕ} (hu : u < v) (hw : w < v) : ((u,w) ∈ c.one ↔ (C.read n).one ((C.dot n u).spot n) ((C.dot n w).spot n)) ∧
      ((u,w) ∈ c.two ↔ (C.read n).two ((C.dot n u).spot n) ((C.dot n w).spot n)) := by
    have a := K.rel (mD hu) (mD hw) (D hu).2.1 (D hw).2.1
    have b := Plan.dots_rel ok (mD hu) (mD hw)
    rw [(D hu).2.2,(D hw).2.2] at a
    exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  have O {u w : ℕ} (hu : u < v) (hw : w < v) (l : u < w) : (C.dot n u).spot n < (C.dot n w).spot n := by
    rw [Plan.dot_get (D hu).1,Plan.dot_get (D hw).1]
    exact List.pairwise_iff_getElem.mp (Plan.dots_sorted n C) u w _ _ l
  have V {u : ℕ} (hu : u < v) : ∃ k, C.copy n u < post n k := (spot_of_not_tail C ok (mD hu) (D hu).2.1 0).2
  -- the copy on the points before v, with g on the others, is a covering
  have up : ∀ u < v, g u ≤ C.copy n u := by
    intro u hu
    let f : ℕ → Ordinal.{0} := fun u => if u < v then C.copy n u else g u
    have f₁ {u : ℕ} (h : u < v) : f u = C.copy n u := if_pos h
    have f₂ {u : ℕ} (h : ¬ u < v) : f u = g u := if_neg h
    have z0v := K.lt_v pm
    have cross {x y : ℕ} (hx : x < v) (hy : ¬ y < v) (ys : y < c.size) (r : (x,y) ∈ c.one) :
        ∃ k < m, z k = x ∧ R1 (C.copy n x) (g y) := by
      have ex : ∃ k < m, z k = x := by
        by_contra no
        exact K.free hx (fun k hk q => no ⟨k,hk,q⟩) hx.le (not_lt.mp hy) ev ys K.stop r
      obtain ⟨k,hk,q⟩ := ex
      refine ⟨k,hk,q,?_⟩
      have cp : C.copy n x = post n k := by
        have a := D hx
        have : C.dot n x = .mark k := by
          have mk : (Dot.mark k) ∈ C.dots n := mem_split.mpr hk
          rcases lt_trichotomy ((C.dot n x).spot n) ((Dot.mark k).spot n) with l|l|l
          · have := K.num_mono (mD hx) mk a.2.1 id l; rw [a.2.2] at this; exact absurd q.symm this.ne
          · obtain ⟨i,hi,e⟩ := List.getElem_of_mem mk
            have hl := a.1
            rw [Plan.dot_get a.1,← e] at l ⊢
            rcases lt_trichotomy x i with r|r|r
            · exact absurd l (List.pairwise_iff_getElem.mp (Plan.dots_sorted n C) x i hl hi r).ne
            · subst r; rfl
            · exact absurd l (List.pairwise_iff_getElem.mp (Plan.dots_sorted n C) i x hi hl r).ne'
          · have := K.num_mono mk (mD hx) id a.2.1 l; rw [a.2.2] at this; exact absurd q this.ne
        rw [Plan.copy,this]; rfl
      rw [cp]
      have h0 := K.mark_one pm (K.le (Nat.zero_le k) hk.le) ((K.lt_v hk).le.trans ev)
      have h1 : R1 (g (z 0)) (g y) := (G.one (z0v.trans vs) ys).mp (K.pat.trans₁ _ (Finset.mem_range.mpr (z0v.trans vs)) _
        (Finset.mem_range.mpr (hx.trans vs)) _ (Finset.mem_range.mpr ys) (q ▸ h0) r)
      have gy : post n k ≤ g y := (vE k).trans (G.mono vs ys (not_lt.mp hy))
      rw [zE] at h1
      exact (post_one n k gy).mpr ((post_one n j (R1_le h1)).mp h1)
    have cov : c.str.CoveringR f := by
      refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
      · have hx := Finset.mem_range.mp hx
        have hy := Finset.mem_range.mp hy
        by_cases yv : y < v
        · rw [f₁ yv,f₁ (l.trans yv)]; exact iso.2.1 _ (mU (l.trans yv)) _ (mU yv) (O (l.trans yv) yv l)
        · rw [f₂ yv]
          by_cases xv : x < v
          · rw [f₁ xv]
            obtain ⟨k,hk⟩ := V xv
            exact hk.trans_le ((vE k).trans (G.mono vs hy (not_lt.mp yv)))
          · rw [f₂ xv]; exact G.lt hx hy l
      · have l := K.pat.le₁ x hx y hy r
        have hx := Finset.mem_range.mp hx
        have hy := Finset.mem_range.mp hy
        by_cases yv : y < v
        · have xv := l.trans_lt yv
          rw [f₁ yv,f₁ xv]; exact (iso.2.2 _ (mU xv) _ (mU yv)).1.mp ((R xv yv).1.mp r)
        · rw [f₂ yv]
          by_cases xv : x < v
          · rw [f₁ xv]; obtain ⟨k,-,-,q⟩ := cross xv yv hy r; exact q
          · rw [f₂ xv]; exact (G.one hx hy).mp r
      · have r₁ := K.pat.sub₂ x hx y hy r
        have l := K.pat.le₁ x hx y hy r₁
        have hx := Finset.mem_range.mp hx
        have hy := Finset.mem_range.mp hy
        by_cases yv : y < v
        · have xv := l.trans_lt yv
          rw [f₁ yv,f₁ xv]; exact (iso.2.2 _ (mU xv) _ (mU yv)).2.mp ((R xv yv).2.mp r)
        · rw [f₂ yv]
          by_cases xv : x < v
          · obtain ⟨k,hk,q,-⟩ := cross xv yv hy r₁
            exact (K.succ x xv ((K.spine x xv).mpr ⟨k,hk,q⟩) y hy (xv.trans_le (not_lt.mp yv)) r).elim
          · rw [f₂ xv]; exact (G.two hx hy).mp r
    have := G.least f cov u (hu.trans vs)
    rwa [f₁ hu] at this
  -- and g gives a covering of the diagram
  let q : Spot n ℕ → Ordinal.{0} := fun
    | .low q => g q.num.toNat
    | .mark k => g (z k)
    | .inner k q => g (z k + 1 + q.num.toNat)
    | .tail i => ends n i
  have qn {a : Dot} (h : ¬ a.isTail) : q (a.spot n) = g (a.num z) := by
    cases a with
    | tail i => exact (h trivial).elim
    | low i => simp [q,Dot.spot,Dot.num]
    | mark k => rfl
    | inner k i => simp [q,Dot.spot,Dot.num]
  have sz {a : Dot} (ha : a ∈ C.dots n) (h : ¬ a.isTail) : a.num z < c.size := (K.num_lt ha h).trans vs
  have qt {a : Dot} (ha : a ∈ C.dots n) (h : ¬ a.isTail) (i : Fin (n+2)) : g (a.num z) < ends n i := by
    have l := K.num_lt ha h
    obtain ⟨k,hk⟩ := V l
    exact ((up _ l).trans_lt hk).trans (post_ends k i)
  have tl {a : Dot} (h : a.isTail) : ∃ i, a.spot n = .tail i := by
    cases a with
    | tail i => exact ⟨_,rfl⟩
    | _ => exact h.elim
  have T := G.tip_le es t
  have cov : (pict (C.read n) (Finset.range C.blocks.length)).CoveringR q := by
    refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ <;>
      obtain ⟨a,ha,rfl⟩ := (Plan.dots_mem ok).mp hx <;> obtain ⟨b,hb,rfl⟩ := (Plan.dots_mem ok).mp hy <;>
      by_cases ta : a.isTail <;> by_cases tb : b.isTail
    · obtain ⟨i,ei⟩ := tl ta; obtain ⟨j,ej⟩ := tl tb
      rw [ei,ej] at l ⊢; exact ends_mono n (Spot.tail_tail.mp l)
    · obtain ⟨i,ei⟩ := tl ta
      rw [ei] at l; exact absurd l (lt_asymm (spot_of_not_tail C ok hb tb i).1)
    · obtain ⟨j,ej⟩ := tl tb
      rw [ej,qn ta]; exact qt ha ta j
    · rw [qn ta,qn tb]; exact G.lt (sz ha ta) (sz hb tb) (K.num_mono ha hb ta tb l)
    · obtain ⟨i,ei⟩ := tl ta; obtain ⟨j,ej⟩ := tl tb
      rw [ei,ej] at r ⊢; exact R2_R1 (ends_two r)
    · obtain ⟨i,ei⟩ := tl ta
      rw [ei] at r
      cases b with
      | tail i => exact (tb trivial).elim
      | _ => exact r.elim
    · obtain ⟨j,ej⟩ := tl tb
      rw [ej] at r ⊢
      cases a with
      | mark k =>
        have hk := mem_split.mp ha
        have a1 : R1 (g (z k)) (g e) := (G.one ((K.lt_v hk).trans vs) es).mp (K.mark_one hk ((K.lt_v hk).le.trans ev) le_rfl)
        exact R1_between a1 (qt ha ta j).le ((ends_le j).trans T)
      | tail i => exact (ta trivial).elim
      | _ => exact r.elim
    · rw [qn ta,qn tb]
      exact (G.one (sz ha ta) (sz hb tb)).mp ((K.rel ha hb ta tb).1.mpr ((Plan.dots_rel ok ha hb).1.mpr r))
    · obtain ⟨i,ei⟩ := tl ta; obtain ⟨j,ej⟩ := tl tb
      rw [ei,ej] at r ⊢; exact ends_two r
    · obtain ⟨i,ei⟩ := tl ta
      rw [ei] at r
      cases b with
      | tail i => exact (tb trivial).elim
      | _ => exact r.elim
    · obtain ⟨j,ej⟩ := tl tb
      rw [ej] at r
      cases a with
      | tail i => exact (ta trivial).elim
      | _ => exact r.elim
    · rw [qn ta,qn tb]
      exact (G.two (sz ha ta) (sz hb tb)).mp ((K.rel ha hb ta tb).2.mpr ((Plan.dots_rel ok ha hb).2.mpr r))
  intro u hu
  refine le_antisymm ?_ (up u hu)
  have := pict_least cov (mU hu)
  rw [qn (D hu).2.1,(D hu).2.2] at this
  exact this

end Cuts

/-- An ordinal in the block of a mark: the ordinals that move. -/
def InBlock (n : ℕ) (a : Ordinal.{0}) : Prop := ∃ k, ∃ ρ < block n, a = post n k + ρ

theorem InBlock.lt {n : ℕ} {a : Ordinal.{0}} (h : InBlock n a) : ∃ k, a < post n k := by
  obtain ⟨k,ρ,l,rfl⟩ := h; exact ⟨k+1,in_block k l⟩

theorem InBlock.ge {n : ℕ} {a : Ordinal.{0}} (h : InBlock n a) : block n ≤ a := by
  obtain ⟨k,ρ,l,rfl⟩ := h; exact (block_post k).trans le_self_add

theorem inBlock_of_moved {n : ℕ} {h : ℕ → ℕ} {a : Ordinal.{0}} (m : shove n h a ≠ a) : InBlock n a := by
  rcases spots (n := n) a with l|h'|l
  · exact (m (go_low (h := h) (post_mono n) (by rwa [post_zero]))).elim
  · exact h'
  · exact (m (go_high (h := h) (post_mono n) l)).elim

/-- The ordinals in the blocks are those that some h moves. -/
theorem inBlock_iff {n : ℕ} {a : Ordinal.{0}} : InBlock n a ↔ ∃ h : ℕ → ℕ, StrictMono h ∧ shove n h a ≠ a := by
  constructor
  · rintro ⟨k,ρ,l,rfl⟩
    refine ⟨Nat.succ,fun _ _ h => Nat.succ_lt_succ h,?_⟩
    rw [shove_at k l]
    exact ((in_block k l).trans_le le_self_add).ne'
  · rintro ⟨h,-,m⟩; exact inBlock_of_moved m

/-! ### The program -/

/-- The first point that ends a chain of n+2 points in the relation R₂. -/
def Code.peak (n : ℕ) (c : Code) : Option ℕ := (List.range c.size).find? fun j => c.tall (n+1) j

/-- The first point u < e with u ≤₁ e that is ≤₂ a later point. -/
def Code.stop (c : Code) (e : ℕ) : Option ℕ := (List.range e).find? fun u =>
  decide ((u,e) ∈ c.one) && (List.range c.size).any fun j => decide (u < j) && decide ((u,j) ∈ c.two)

/-- The points before v that are ≤₁ e. -/
def Code.marks (c : Code) (e v : ℕ) : List ℕ := (List.range v).filter fun u => decide ((u,e) ∈ c.one)

/-- **The plan of a pattern**: cut it at its marks. No search. -/
def extract (n : ℕ) (c : Code) : Option Plan :=
  match c.peak n with
  | Option.none => Option.none
  | some e => match c.stop e with
    | Option.none => Option.none
    | some v => some (c.split (c.marks e v).length fun k => (c.marks e v).getD k v)

theorem find_range {N j : ℕ} {p : ℕ → Bool} (h : (List.range N).find? p = some j) : j < N ∧ p j = true ∧ ∀ i < j, p i = false := by
  rw [List.find?_range_eq_some] at h
  exact ⟨List.mem_range.mp h.2.1,h.1,fun i hi => by simpa using h.2.2 i hi⟩

theorem cuts_of {c : Code} (pat : c.str.IsPattern) {e v : ℕ} (he : e < c.size) (hv : c.stop e = some v) :
    Cuts c e v (c.marks e v).length (fun k => (c.marks e v).getD k v) := by
  obtain ⟨ve,pv,nv⟩ := find_range hv
  have get {k : ℕ} (h : k < (c.marks e v).length) : (c.marks e v).getD k v = (c.marks e v)[k] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; rfl
  have off {k : ℕ} (h : (c.marks e v).length ≤ k) : (c.marks e v).getD k v = v := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]; rfl
  have mem {u : ℕ} : u ∈ c.marks e v ↔ u < v ∧ (u,e) ∈ c.one := by simp [Code.marks]
  refine ⟨pat,he,ve.le,off le_rfl,fun k hk => ?_,fun u hu => ?_,fun u hu r j hj l t => ?_,?_⟩
  · rw [get hk]
    rcases lt_or_ge (k+1) (c.marks e v).length with h|h
    · rw [get h]
      exact List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _ : (c.marks e v).Pairwise (· < ·)) k (k+1) hk h (Nat.lt_succ_self k)
    · rw [off h]; exact (mem.mp (List.getElem_mem hk)).1
  · constructor
    · intro r
      obtain ⟨k,hk,q⟩ := List.getElem_of_mem (mem.mpr ⟨hu,r⟩)
      exact ⟨k,hk,(get hk).trans q⟩
    · rintro ⟨k,hk,rfl⟩
      rw [get hk]; exact (mem.mp (List.getElem_mem hk)).2
  · have := nv u hu
    simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not] at this
    rcases this with h|h
    · exact h r
    · have := List.any_eq_false.mp h j (List.mem_range.mpr hj)
      simp [l,t] at this
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at pv; exact pv.1

/-- **The plan of the pattern gives the name of every point that moves.** c is a pattern with least copy g; the name g(p) of the point p is moved by some h.
Then `extract n c` is a plan C, and its point number p has the value g(p). The plan does not depend on p. -/
theorem extract_correct {n : ℕ} {c : Code} {g : ℕ → Ordinal.{0}} (G : c.Best g) {p : ℕ} (hp : p < c.size) (h : InBlock n (g p)) :
    ∃ C, extract n c = some C ∧ C.ok n = true ∧ p < (C.render n).size ∧ C.copy n p = g p := by
  classical
  have pat := G.pat
  have hge := h.ge
  obtain ⟨kp,hlt⟩ := h.lt
  -- a chain of n+2 points exists
  rcases he : c.peak n with _|e
  · have : Low (n+1) c.str := fun Y hY line => low_before pat (e := c.size) le_rfl (fun j hj => by
      have := List.find?_eq_none.mp he j (List.mem_range.mpr hj)
      simpa using this) (fun y hy => Finset.mem_range.mp (hY hy)) line
    exact absurd (G.low this hp) (not_lt.mpr hge)
  obtain ⟨es,te,first⟩ := find_range he
  have T := G.tip_le es te
  rcases hv : c.stop e with _|v
  · obtain ⟨i,hi,r,-⟩ := tall_succ.mp te
    have := List.find?_eq_none.mp hv i (List.mem_range.mpr hi)
    refine (this ?_).elim
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
    exact ⟨pat.sub₂ i (Finset.mem_range.mpr (hi.trans es)) e (Finset.mem_range.mpr es) r,e,es,hi,r⟩
  have K := cuts_of pat es hv
  obtain ⟨-,pv,-⟩ := find_range hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range] at pv
  obtain ⟨-,j,js,vj,tj⟩ := pv
  have vs := K.hv.trans_lt es
  have vE : ∀ k, post n k ≤ g v := by
    rcases spot_one ((G.one vs es).mp K.stop) T with ⟨k,q⟩|h
    · exact (post_wall n k _ le_rfl _ (q ▸ G.lt vs js vj) (q ▸ (G.two vs js).mp tj)).elim
    · exact h
  have pv : p < v := by
    by_contra t
    exact absurd ((vE kp).trans (G.mono vs hp (not_lt.mp t))) (not_le.mpr hlt)
  -- the points before the first mark have low names
  let z : ℕ → ℕ := fun k => (c.marks e v).getD k v
  have z0v : z 0 ≤ v := (K.le (Nat.zero_le _) le_rfl).trans K.last.le
  have z0e : (z 0,e) ∈ c.one := by
    rcases Nat.eq_zero_or_pos (c.marks e v).length with q|q
    · have : z 0 = v := by have := K.last; rwa [q] at this
      rw [this]; exact K.stop
    · exact K.mark_one q (z0v.trans K.hv) le_rfl
  have z0s := z0v.trans_lt vs
  have z0b : block n ≤ g (z 0) := by
    rcases spot_one ((G.one z0s es).mp z0e) T with ⟨k,q⟩|h
    · rw [q]; exact block_post k
    · exact (block_post 0).trans (h 0)
  have zp : z 0 ≤ p := by
    by_contra t
    have t := not_le.mp t
    have ok := (ok_iff n _).mp (cut_ok pat es.le first (a := 0) (z0v.trans K.hv))
    obtain ⟨f,F⟩ := low_cover n ok.1 ok.2 (block_pos n)
    have mem {u : ℕ} (h : u < z 0) : u ∈ (c.cut 0 (z 0)).str.U := Finset.mem_range.mpr h
    let k : ℕ → Ordinal.{0} := fun u => if u < z 0 then f u else g u
    have k₁ {u : ℕ} (h : u < z 0) : k u = f u := if_pos h
    have k₂ {u : ℕ} (h : ¬ u < z 0) : k u = g u := if_neg h
    have no {x y : ℕ} (hx : x < z 0) (hy : ¬ y < z 0) (ys : y < c.size) : (x,y) ∉ c.one :=
      K.free (hx.trans_le z0v) (K.not_first hx) hx.le (not_lt.mp hy) (z0v.trans K.hv) ys z0e
    have cov : c.str.CoveringR k := by
      refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
      · by_cases yv : y < z 0
        · rw [k₁ yv,k₁ (l.trans yv)]; exact F.mono x (mem (l.trans yv)) y (mem yv) l
        · rw [k₂ yv]
          have gy := G.mono z0s (Finset.mem_range.mp hy) (not_lt.mp yv)
          by_cases xv : x < z 0
          · rw [k₁ xv]; exact (F.below x (mem xv)).trans_le (z0b.trans gy)
          · rw [k₂ xv]; exact G.lt (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) l
      · have l := pat.le₁ x hx y hy r
        by_cases yv : y < z 0
        · have xv := l.trans_lt yv
          rw [k₁ yv,k₁ xv]; exact F.one x (mem xv) y (mem yv) (cut_one.mpr ⟨xv,yv,by simpa only [Nat.zero_add] using (show (x,y) ∈ c.one from r)⟩)
        · by_cases xv : x < z 0
          · exact (no xv yv (Finset.mem_range.mp hy) r).elim
          · rw [k₂ yv,k₂ xv]; exact (G.one (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)).mp r
      · have r₁ := pat.sub₂ x hx y hy r
        have l := pat.le₁ x hx y hy r₁
        by_cases yv : y < z 0
        · have xv := l.trans_lt yv
          rw [k₁ yv,k₁ xv]; exact F.two x (mem xv) y (mem yv) (cut_two.mpr ⟨xv,yv,by simpa only [Nat.zero_add] using (show (x,y) ∈ c.two from r)⟩)
        · by_cases xv : x < z 0
          · exact (no xv yv (Finset.mem_range.mp hy) r₁).elim
          · rw [k₂ yv,k₂ xv]; exact (G.two (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)).mp r
    have a := G.least k cov p hp
    rw [k₁ t] at a
    exact absurd (a.trans_lt (F.below p (mem t))) (not_lt.mpr hge)
  have pm : 0 < (c.marks e v).length := by
    by_contra t
    have q : (c.marks e v).length = 0 := by omega
    have : z 0 = v := by have := K.last; rwa [q] at this
    omega
  have zE : ∃ j, g (z 0) = post n j := by
    rcases spot_one ((G.one z0s es).mp z0e) T with h|h
    · exact h
    · exact absurd ((h kp).trans (G.mono z0s hp zp)) (not_le.mpr hlt)
  obtain ⟨j,zE⟩ := zE
  refine ⟨_,by simp only [extract,he,hv],K.split_ok first,(K.dot_num pv).1,K.copy_eq first te G vE pm zE pv⟩

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.extract_correct
