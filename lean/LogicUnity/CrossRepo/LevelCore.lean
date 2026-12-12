import LogicUnity.CrossRepo.CapClosure
import LogicUnity.CrossRepo.IntersectionScale
import Proofs.N61.FiniteSourceBridge

/-! Downward copies into the signed additive core, and the first
possible gap in that core. The proof uses all signed tests. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {n m : ℕ} {a b : O} {S T : Finset O}

/-- The extra condition on decomposability is hereditary under restriction.
It is recovered from the closedness of the image of the *whole* sample. -/
structure CoreCopy (R : Rows) (n : ℕ) (S : Finset O) (g : O → O) : Prop where
  mono : StrictMonoOn g (S : Set O)
  zero : ∀ x ∈ S, x = 0 ↔ g x = 0
  add : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y=z ↔ g x+g y=g z
  row : ∀ j ≤ n, ∀ x ∈ S, ∀ y ∈ S, R j x y ↔ R j (g x) (g y)
  split : ∀ x ∈ S, (∃ u v, u<g x ∧ v<g x ∧ u+v=g x) → ∃ u v, u<x ∧ v<x ∧ u+v=x
  down : ∀ x ∈ S, g x ≤ x
  mem : ∀ x ∈ S, g x ∈ sourceCore n true R

theorem CoreCopy.restrict {g : O → O} (cp : CoreCopy R n T g) (st : S ⊆ T) :
    CoreCopy R n S g :=
  ⟨fun _ h _ k => cp.mono (st h) (st k), fun _ h => cp.zero _ (st h),
    fun _ h _ k _ l => cp.add _ (st h) _ (st k) _ (st l),
    fun j hj _ h _ k => cp.row j hj _ (st h) _ (st k),
    fun _ h => cp.split _ (st h),fun _ h => cp.down _ (st h),fun _ h => cp.mem _ (st h)⟩

private theorem close_point (a : O) : ∃ T : Finset O, a ∈ T ∧ AddClosed (T : Set O) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : ∃ x y, x<a ∧ y<a ∧ x+y=a
    · obtain ⟨x,y,hx,hy,eq⟩ := h
      obtain ⟨X,mx,C⟩ := ih x hx
      obtain ⟨Y,my,D⟩ := ih y hy
      exact ⟨insert (x+y) (X ∪ Y),eq ▸ Finset.mem_insert_self _ _,
        addClosed_insert_sum (addClosed_union C D) (Finset.mem_union_left _ mx)
          (Finset.mem_union_right _ my)⟩
    · refine ⟨{a},by simp,?_⟩
      intro x hx hd
      exact (h ((Finset.mem_singleton.mp hx) ▸ hd)).elim

private theorem close_finite (S : Finset O) : ∃ T : Finset O, S ⊆ T ∧ AddClosed (T : Set O) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp [AddClosed]⟩
  | @insert a S _ ih =>
    obtain ⟨T,st,C⟩ := ih
    obtain ⟨A,ma,D⟩ := close_point a
    exact ⟨A ∪ T,Finset.insert_subset (Finset.mem_union_left _ ma)
      (st.trans Finset.subset_union_right),addClosed_union D C⟩

/-- Closing a sample under summands and minimizing it never requires
raising its largest coordinate. All copied points occur together. -/
theorem signed_sample_bounded (R : Rows) (n : ℕ) (S : Finset O) {B : O}
    (bound : ∀ x∈S, x≤B) :
    ∃ g, CoreCopy R n S g ∧ ∃ m d, ∃ q : Fin m → O,
      SignedMinimal R n true d q ∧ (∀ j, q j ≤ B) ∧ ∀ x∈S, g x ∈ Set.range q := by
  obtain ⟨U,su,C'⟩ := close_finite S
  let T := U.filter (· ≤ B)
  have st : S ⊆ T := fun _ hx=>Finset.mem_filter.mpr ⟨su hx,bound _ hx⟩
  have C : AddClosed (T : Set O) := by
    intro x hx D
    obtain ⟨xu,xb⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,yu,z,zu,yx,zx,e⟩ := C' x xu D
    exact ⟨y,Finset.mem_filter.mpr ⟨yu,yx.le.trans xb⟩,
      z,Finset.mem_filter.mpr ⟨zu,zx.le.trans xb⟩,yx,zx,e⟩
  let e := T.orderIsoOfFin rfl
  let f : Fin T.card → O := T.orderEmbOfFin rfl
  have hf : StrictMono f := (T.orderEmbOfFin rfl).strictMono
  have hfT : Set.range f = (T : Set O) := T.range_orderEmbOfFin rfl
  have ok : RealizesSigned R n true (signedDiagram R n true f) f :=
    ⟨hf,fun _ => hfT.symm ▸ C,rfl⟩
  obtain ⟨q,hq,le⟩ := exists_signed_minimal_below ok
  let g : O → O := fun x => if hx : x ∈ T then q (e.symm ⟨x,hx⟩) else 0
  have gs (x : O) (hx : x ∈ T) : g x=q (e.symm ⟨x,hx⟩) := dif_pos hx
  have fs (x : O) (hx : x ∈ T) : f (e.symm ⟨x,hx⟩)=x := by
    change (e (e.symm ⟨x,hx⟩)).val=x
    rw [e.apply_symm_apply]
  obtain ⟨row,aux⟩ := (signedDiagram_exact (R:=R) (n:=n) (f:=q) (g:=f)).mp hq.1.2.2
  obtain ⟨zero,add⟩ := aux rfl
  have small (i : Fin T.card) : q i ≤ B := by
    have mem : f i ∈ T := show f i ∈ (T : Set O) from hfT ▸ Set.mem_range_self i
    exact (le i).trans (Finset.mem_filter.mp mem).2
  refine ⟨g,CoreCopy.restrict (T:=T) ?_ st,_,_,q,hq,small,
    fun x hx=>⟨_,(gs _ (st hx)).symm⟩⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy h
    rw [gs _ hx,gs _ hy]
    exact hq.1.1 (e.symm.strictMono h)
  · intro x hx
    rw [gs _ hx]
    simpa only [fs x hx] using (zero (e.symm ⟨x,hx⟩)).symm
  · intro x hx y hy z hz
    rw [gs _ hx,gs _ hy,gs _ hz]
    simpa only [fs x hx,fs y hy,fs z hz] using
      (add (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩) (e.symm ⟨z,hz⟩)).symm
  · intro j hj x hx y hy
    rw [gs _ hx,gs _ hy]
    simpa only [fs x hx,fs y hy] using
      (row ⟨j,Nat.lt_succ_of_le hj⟩ (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩)).symm
  · intro x hx hd
    let i := e.symm ⟨x,hx⟩
    rw [gs x hx] at hd
    obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,hj,hk,h⟩ := hq.1.2.1 rfl (q i) ⟨i,rfl⟩ hd
    have bound (l : Fin T.card) (hl : q l < q i) : f l < x :=
      (hf (hq.1.1.lt_iff_lt.mp hl)).trans_eq (fs x hx)
    exact ⟨f j,f k,bound j hj,bound k hk,((add j k i).mp h).trans (fs x hx)⟩
  · intro x hx
    rw [gs x hx]
    exact (le _).trans_eq (fs x hx)
  · intro x hx
    exact ⟨_,_,q,hq,_,(gs _ hx).symm⟩

theorem CoreCopy.fixes {g : O → O} (cp : CoreCopy R n S g)
    {f : Fin m → O} {d : SignedDiagram n m} (hf : SignedMinimal R n true d f)
    (inc : ∀ i, f i ∈ S) : g ∘ f = f := by
  have mono : StrictMono (g ∘ f) := fun i j h => cp.mono (inc i) (inc j) (hf.1.1 h)
  apply hf.2 _ _ (fun i => cp.down _ (inc i))
  refine ⟨mono,?_,Eq.trans ?_ hf.1.2.2⟩
  · rintro _ _ ⟨i,rfl⟩ hd
    obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,hj,hk,h⟩ := hf.1.2.1 rfl (f i) ⟨i,rfl⟩
      (cp.split _ (inc i) hd)
    exact ⟨g (f j),⟨j,rfl⟩,g (f k),⟨k,rfl⟩,cp.mono (inc j) (inc i) hj,
      cp.mono (inc k) (inc i) hk,(cp.add _ (inc j) _ (inc k) _ (inc i)).mp h⟩
  · exact signedDiagram_exact.mpr ⟨fun j i k =>
      (cp.row j (Nat.le_of_lt_succ j.isLt) _ (inc i) _ (inc k)).symm,fun _ =>
        ⟨fun i => (cp.zero _ (inc i)).symm,fun i j k =>
          (cp.add _ (inc i) _ (inc j) _ (inc k)).symm⟩⟩

private theorem fixing_support (R : Rows) (n : ℕ) (S : Finset O) :
    ∃ T : Finset O, S ⊆ T ∧
      ∀ g, CoreCopy R n T g → ∀ x ∈ S, x ∈ sourceCore n true R → g x=x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨T,st,fix⟩ := ih
    by_cases h : a ∈ sourceCore n true R
    · obtain ⟨m,d,f,H,i,rfl⟩ := h
      let U := Finset.univ.image f ∪ T
      have iu (j : Fin m) : f j ∈ U :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have tu : T ⊆ U := Finset.subset_union_right
      refine ⟨U,Finset.insert_subset (iu i) (st.trans tu),?_⟩
      intro g cp x hx hc
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact congrFun (cp.fixes H iu) i
      · exact fix g (cp.restrict tu) x hx hc
    · refine ⟨insert a T,Finset.insert_subset (Finset.mem_insert_self _ _)
        (fun _ hx=>Finset.mem_insert_of_mem (st hx)),?_⟩
      intro g cp x hx hc
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (h hc).elim
      · exact fix g (cp.restrict (fun _ ht=>Finset.mem_insert_of_mem ht)) x hx hc

/-- Every finite sample has a signed copy inside the actual core,
coordinatewise below the sample and fixing all its core coordinates.
The sample need not be additively closed. -/
theorem signed_core_copy (R : Rows) (n : ℕ) (S : Finset O) :
    ∃ g, CoreCopy R n S g ∧ ∀ x ∈ S, x ∈ sourceCore n true R → g x=x := by
  obtain ⟨T,st,F⟩ := fixing_support R n S
  obtain ⟨g,cp,_⟩ := signed_sample_bounded R n T (B:=T.sup id)
    (fun _ hx=>Finset.le_sup (f:=id) hx)
  exact ⟨g,cp.restrict st,F g cp⟩

theorem signed_core_add (ha : a ∈ sourceCore n true R) (hb : b ∈ sourceCore n true R) :
    a+b ∈ sourceCore n true R := by
  obtain ⟨g,cp,F⟩ := signed_core_copy R n {a,b,a+b}
  have e := (cp.add a (by simp) b (by simp) (a+b) (by simp)).mp rfl
  rw [F a (by simp) ha,F b (by simp) hb] at e
  exact e.symm ▸ cp.mem (a+b) (by simp)

/-- Strict sources occur again above every core parameter. In particular
the row-two test cannot be lost when passing to the signed core. -/
theorem signed_core_strict_above (hR : presents (· ≤ n) true R)
    {j : ℕ} (hj : 0 < j) (hn : j ≤ n) (ha : a ∈ sourceCore n true R) :
    ∃ x ∈ sourceCore n true R, ∃ y ∈ sourceCore n true R, a < x ∧ x < y ∧ R j x y := by
  obtain ⟨x,ax,hx⟩ := exists_reflecting_above R (· ≤ n) true a
  obtain ⟨y,xy,hy⟩ := exists_reflecting_above R (· ≤ n) true x
  have edge := presenting_row_of_closed hR xy.le hx hy hj hn
  obtain ⟨g,cp,F⟩ := signed_core_copy R n {a,x,y}
  have H := cp.mono (show a ∈ ({a,x,y} : Finset O) by simp) (by simp) ax
  rw [F a (by simp) ha] at H
  exact ⟨g x,cp.mem x (by simp),g y,cp.mem y (by simp),H,cp.mono (by simp) (by simp) xy,
    (cp.row j hn x (by simp) y (by simp)).mp edge⟩

private theorem gap_reach (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (old : ∀ x < a, x ∈ sourceCore n true R)
    (gap : ∀ x < b, x ∈ sourceCore n true R → x < a) (ab : a < b) : R 1 a b := by
  apply (rowOne_iff_finiteCopy hR hn a b).mpr
  refine ⟨ab.le,?_⟩
  intro S B
  obtain ⟨g,cp,F⟩ := signed_core_copy R n S
  refine ⟨g,fun x hx=>gap _ ((cp.down x hx).trans_lt (B x hx)) (cp.mem x hx),
    fun x hx xa=>F x hx (old x xa),?_,cp.row,fun _=>cp.add⟩
  intro x hx y hy
  exact ⟨fun h=>cp.mono.monotoneOn hx hy h,
    fun h=>le_of_not_gt (fun l=>h.not_gt (cp.mono hy hx l))⟩

/-- At the first missing point below a later core coordinate, the
next core coordinate has cofinally many incoming edges below the gap. -/
theorem signed_core_gap (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (old : ∀ x < a, x ∈ sourceCore n true R) (miss : a ∉ sourceCore n true R)
    (later : ∃ b ∈ sourceCore n true R, a < b) :
    ∃ b, IsLeast (sourceCore n true R ∩ Set.Ioi a) b ∧ R 1 a b ∧
      ∀ p < a, ∃ x < a, p < x ∧ R 1 x b := by
  obtain ⟨t,mt,at'⟩ := later
  obtain ⟨b,hb,H⟩ := wellFounded_lt.has_min (sourceCore n true R ∩ Set.Ioi a) ⟨t,mt,at'⟩
  have gap (x : O) (xb : x < b) (mx : x ∈ sourceCore n true R) : x < a := by
    exact lt_of_le_of_ne (le_of_not_gt (fun h=>H x ⟨mx,h⟩ xb)) (fun e=>miss (e ▸ mx))
  have hit := gap_reach hR hn old gap hb.2
  refine ⟨b,⟨hb,fun x hx=>le_of_not_gt (H x hx)⟩,hit,?_⟩
  intro p pa
  obtain ⟨g,cp,F⟩ := signed_core_copy R n {p,a,b}
  have lower := cp.mono (show p ∈ ({p,a,b} : Finset O) by simp) (by simp) pa
  rw [F p (by simp) (old p pa)] at lower
  have edge := (cp.row 1 hn a (by simp) b (by simp)).mp hit
  rw [F b (by simp) hb.1] at edge
  exact ⟨g a,gap _ ((cp.down a (by simp)).trans_lt hb.2) (cp.mem a (by simp)),lower,edge⟩

private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _

/-- Ordinary additive epsilon targets with cofinally many proper
predecessors. Every proper predecessor belongs to all finite levels. -/
def incomingLimits : Set O :=
  {a | (ω:O)^a=a ∧ ∀ p<a, ∃ x<a, p<x ∧ canon (· ≤ 1) true 1 x a}

private theorem incoming_below_higher (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (ha : a ∈ higherSources (· ≤ n) R) : ∃ c ∈ incomingLimits, c ≤ a := by
  obtain ⟨c,hc,hm⟩ := wellFounded_lt.has_min (higherSources (· ≤ n) R) ⟨a,ha⟩
  have first : IsLeast (higherSources (· ≤ n) R) c := ⟨hc,fun x hx=>le_of_not_gt (hm x hx)⟩
  obtain ⟨e,cof,_⟩ := first_higher_incoming hR (Nat.zero_le _) hn hQ first
  exact ⟨c,⟨e,cof⟩,first.2 ha⟩

private theorem incoming_nonempty : incomingLimits.Nonempty := by
  let R := canon (· ≤ 2) true
  have hR := presents_canon (· ≤ 2) true
  obtain ⟨c,_,d,_,_,cd,he⟩ := signed_core_strict_above hR (by decide : 0<2) le_rfl
    (anchor_mem_signed_core (anchor_zero R 2))
  obtain ⟨a,H,_⟩ := incoming_below_higher hR (by decide) (a:=c) ⟨2,le_rfl,le_rfl,d,cd,he⟩
  exact ⟨a,H⟩

noncomputable def firstIncomingLimit : O :=
  (wellFounded_lt.has_min incomingLimits incoming_nonempty).choose

theorem firstIncomingLimit_least : IsLeast incomingLimits firstIncomingLimit := by
  have H := (wellFounded_lt.has_min incomingLimits incoming_nonempty).choose_spec
  exact ⟨H.1,fun x hx=>le_of_not_gt (H.2 x hx)⟩

theorem firstIncomingLimit_le_higher (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (ha : a ∈ higherSources (· ≤ n) R) : firstIncomingLimit ≤ a := by
  obtain ⟨b,hb,ba⟩ := incoming_below_higher hR hn ha
  exact (firstIncomingLimit_least.2 hb).trans ba

theorem intersection_cofinal_below_firstIncomingLimit (p : O) (hp : p < firstIncomingLimit) :
    ∃ x < firstIncomingLimit, p < x ∧ x ∈ allEpsLevels (canon (· ≤ 1) true) := by
  obtain ⟨e,C⟩ := firstIncomingLimit_least.1
  obtain ⟨x,xa,px,h⟩ := C p hp
  exact ⟨x,xa,px,incoming_all_levels hQ e C x xa h⟩

theorem intersection_lt_firstIncomingLimit : epsilonIntersectionMin < firstIncomingLimit := by
  have L : IsLeast (allEpsLevels Q) epsilonIntersectionMin :=
    (iv6_intersection_min hQ le_rfl).choose_spec
  obtain ⟨x,xa,_,h⟩ := intersection_cofinal_below_firstIncomingLimit 0
    (epsilon_pos firstIncomingLimit_least.1.1)
  exact (L.2 h).trans_lt xa

/-- Every ordinal strictly below the first ordinary incoming limit
occurs in a minimal signed sample, including the intersection minimum.
Any earlier first gap would itself be such an incoming limit. -/
theorem signed_core_below_firstIncomingLimit (hR : presents (· ≤ n) true R) (hn : 2 ≤ n) :
    Set.Iio firstIncomingLimit ⊆ sourceCore n true R := by
  intro z hz
  by_contra no
  obtain ⟨a,ha,H⟩ := wellFounded_lt.has_min {x : O | x < firstIncomingLimit ∧
    x ∉ sourceCore n true R} ⟨z,hz,no⟩
  have old (x : O) (xa : x<a) : x ∈ sourceCore n true R :=
    by_contra (fun h=>H x ⟨xa.trans ha.1,h⟩ xa)
  have h1 : 1≤n := Nat.le_trans (by decide : 1≤2) hn
  obtain ⟨c,mc,d,_,_,cd,he⟩ := signed_core_strict_above hR (by decide : 0<2) hn
    (anchor_mem_signed_core (anchor_zero R n))
  have mc' := firstIncomingLimit_le_higher hR h1 (a:=c) ⟨2,le_rfl,hn,d,cd,he⟩
  obtain ⟨b,B,hit,cof⟩ := signed_core_gap hR h1 old ha.2 ⟨c,mc,ha.1.trans_le mc'⟩
  have ab : a<b := B.1.2
  have P := rowOne_strict_principal hR h1 ab hit
  have ap := positive_of_strict_rowOne hR h1 ab hit
  have C (p : O) (pa : p<a) : ∃ x<a, p<x ∧ Q 1 x a := by
    obtain ⟨x,xa,px,h⟩ := cof p pa
    have tr := rowOne_conservative_through hR hQ (Nat.zero_le _) h1
      (t:=firstIncomingLimit) (fun j hj jn u v uv e =>
        firstIncomingLimit_le_higher hR h1 ⟨j,hj,jn,v,uv,e⟩) x a
      (ha.1.le.trans (Order.le_succ _))
    exact ⟨x,xa,px,tr.mp (rowOne_between hR h1 xa.le ab.le h)⟩
  have ea : (ω:O)^a=a := by
    apply level_zero_limit_closed Q a ap
    intro p pa
    obtain ⟨x,xa,px,h⟩ := C p pa
    exact ⟨x,xa,px,(rowOne_double_iff hQ (zero_le.trans_lt px)).mp
      (rowOne_between hQ le_rfl le_self_add (P xa xa).le h)⟩
  exact ha.1.not_ge (firstIncomingLimit_least.2 ⟨ea,C⟩)

theorem signed_core_through_intersection (hR : presents (· ≤ n) true R) (hn : 2 ≤ n) :
    Set.Iic epsilonIntersectionMin ⊆ sourceCore n true R :=
  fun _ h=>signed_core_below_firstIncomingLimit hR hn (lt_of_le_of_lt h intersection_lt_firstIncomingLimit)

theorem ii6_core_through_intersection :
    Set.Iic epsilonIntersectionMin ⊆ canonicalCore 2 true :=
  signed_core_through_intersection (presents_canon _ _) le_rfl

/-- The IV-6 closure theorem makes the incoming condition intrinsic to
the intersection. Every intersection point reaches every later target. -/
theorem incomingLimits_iff :
    a ∈ incomingLimits ↔ 0 < a ∧
      ∀ p < a, ∃ x < a, p < x ∧ x ∈ allEpsLevels (canon (· ≤ 1) true) := by
  constructor
  · rintro ⟨ea,cof⟩
    refine ⟨epsilon_pos ea,?_⟩
    intro p pa
    obtain ⟨x,xa,px,hit⟩ := cof p pa
    exact ⟨x,xa,px,incoming_all_levels hQ ea cof x xa hit⟩
  · rintro ⟨pa,cof⟩
    refine ⟨all_levels_limit_closed (iv6_level_limit_closed hQ) a pa cof 0,?_⟩
    intro p hp
    obtain ⟨x,xa,px,hx⟩ := cof p hp
    have reach : x ∈ unboundedRowOne Q := (iv6_all_levels_eq_unbounded hQ) ▸ hx
    exact ⟨x,xa,px,reach a xa.le⟩

private theorem intersection_unbounded : ¬ BddAbove (allEpsLevels Q) := by
  rintro ⟨p,hp⟩
  obtain ⟨x,px,hx⟩ := iv6_intersection_unbounded hQ le_rfl p
  exact px.not_ge (hp hx)

/-- The first positive limit of the IV-6 intersection is the supremum
of the first omega entries of its increasing enumeration. -/
theorem firstIncomingLimit_eq_iSup :
    firstIncomingLimit = ⨆ k : ℕ, enumOrd (allEpsLevels (canon (· ≤ 1) true)) k := by
  let f := enumOrd (allEpsLevels Q)
  have ub := intersection_unbounded
  have rise (k : ℕ) : f k < f (k+1 : ℕ) :=
    enumOrd_strictMono ub (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have lt (k : ℕ) : f k < ⨆ i : ℕ, f i :=
    (rise k).trans_le (Ordinal.le_iSup (fun i : ℕ => f i) (k+1))
  apply le_antisymm
  · apply firstIncomingLimit_least.2
    apply incomingLimits_iff.mpr
    refine ⟨zero_le.trans_lt (lt 0),?_⟩
    intro p hp
    obtain ⟨i,pi⟩ := Ordinal.lt_iSup_iff.mp hp
    exact ⟨_,lt i,pi,enumOrd_mem ub _⟩
  · apply Ordinal.iSup_le
    intro k
    suffices f k < firstIncomingLimit from this.le
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      have H : IsLeast (allEpsLevels Q) epsilonIntersectionMin :=
        (iv6_intersection_min hQ le_rfl).choose_spec
      exact (enumOrd_le_of_forall_lt H.1 (fun i hi => (not_lt_zero hi).elim)).trans_lt
        intersection_lt_firstIncomingLimit
    | succ k ih =>
      obtain ⟨x,xa,px,hx⟩ := intersection_cofinal_below_firstIncomingLimit _ ih
      rw [Nat.cast_succ, ←succ_eq_add_one]
      exact (enumOrd_succ_le ub hx px).trans_lt xa

theorem firstIncomingLimit_mem :
    firstIncomingLimit ∈ allEpsLevels (canon (· ≤ 1) true) :=
  all_levels_limit_closed (iv6_level_limit_closed hQ) _
    (epsilon_pos firstIncomingLimit_least.1.1) intersection_cofinal_below_firstIncomingLimit

/-- Equivalently this is entry omega of the closed intersection. -/
theorem firstIncomingLimit_eq_enumOrd :
    firstIncomingLimit = enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω := by
  have mono := enumOrd_strictMono intersection_unbounded
  apply le_antisymm
  · rw [firstIncomingLimit_eq_iSup]
    exact Ordinal.iSup_le (fun i => (mono (natCast_lt_omega0 i)).le)
  · apply enumOrd_le_of_forall_lt firstIncomingLimit_mem
    intro i hi
    obtain ⟨k,rfl⟩ := lt_omega0.mp hi
    rw [firstIncomingLimit_eq_iSup]
    exact (mono (Nat.cast_lt.mpr (Nat.lt_succ_self k))).trans_le
      (Ordinal.le_iSup (fun n : ℕ => enumOrd (allEpsLevels Q) n) (k+1))

/-- A higher source in the core lies beyond the entire initial segment.
Its index witnesses a strict bound even if the limit itself is missing. -/
theorem firstIncomingLimit_lt_coreType (hn : 2 ≤ n) :
    firstIncomingLimit < canonicalCoreType n true := by
  have hR := presents_canon (· ≤ n) true
  have inc : Set.Iio firstIncomingLimit ⊆ canonicalCore n true :=
    signed_core_below_firstIncomingLimit hR hn
  obtain ⟨c,mc,d,_,_,cd,edge⟩ := signed_core_strict_above hR (by decide : 0<2) hn
    (anchor_mem_signed_core (anchor_zero _ n))
  have bound := firstIncomingLimit_le_higher hR (Nat.le_trans (by decide : 1≤2) hn)
    (a:=c) ⟨2,le_rfl,hn,d,cd,edge⟩
  obtain ⟨e⟩ := canonicalCore_orderIso n true
  have lower (x : O) (hx : x ≤ firstIncomingLimit) (mx : x ∈ canonicalCore n true) :
      x ≤ (e ⟨x,mx⟩).val := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! h
      have hy := h.trans_le hx
      exact (ih _ h hy.le (inc hy)).not_gt (e.strictMono (show
        (⟨(e ⟨x,mx⟩).val,inc hy⟩ : canonicalCore n true) < ⟨x,mx⟩ from h))
  refine lt_of_le_of_lt ?_ (e ⟨c,mc⟩).property
  by_contra! h
  exact (lower _ h.le (inc h)).not_gt (e.strictMono (show
    (⟨(e ⟨c,mc⟩).val,inc h⟩ : canonicalCore n true) < ⟨c,mc⟩ from h.trans_le bound))

theorem ii6_intersection_omega_lt_coreType :
    enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω < canonicalCoreType 2 true :=
  firstIncomingLimit_eq_enumOrd ▸ firstIncomingLimit_lt_coreType le_rfl

end LogicUnity.CrossRepo
