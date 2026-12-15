import LogicUnity.CrossRepo.ReflectionPureGameTypes
import Mathlib.SetTheory.Ordinal.Principal

/-! Concrete ordinal charts for the pure-tail successor-wave case.
The common prefix may carry the entire accumulated diagram. Only
the tail and the paired cap are required to carry no row tuples. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage TaggedSumGame PureGameTypes

abbrev O := Ordinal.{0}
abbrev Tail (d c : O) := {x : O // d<x ∧ x<c}

private def permits {P : Type*} (k : ℕ) (v : Option P) : Prop :=
  k=0 ↔ v.isSome=true

abbrev Node (d c : O) :=
  Cell (Fenced (Tail d c)) (Option (Point d)) (Fenced.tag limitTag) permits

private def prefixIn {d c : O} (dc : d<c) (x : Point d) : Point c :=
  ⟨x.val,x.prop.trans dc.le⟩

private theorem prefixIn_injective {d c : O} (dc : d<c) : Function.Injective (prefixIn dc) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Point c => z.val) h)

noncomputable def place {d c : O} (x : Point c) : Node d c := by
  classical
  exact if h : x.val≤d then ⟨.lower,some ⟨x.val,h⟩,by simp [Fenced.tag,permits]⟩
    else if e : x.val=c then ⟨.upper,none,by simp [Fenced.tag,permits]⟩
    else ⟨.inner ⟨x.val,lt_of_not_ge h,lt_of_le_of_ne x.prop e⟩,none,
      by simp [Fenced.tag,permits]⟩

theorem place_left {d c : O} {x : Point c} (h : x.val≤d) :
    place (d:=d) x = ⟨.lower,some ⟨x.val,h⟩,by simp [Fenced.tag,permits]⟩ := by
  simp [place,h]

theorem place_cap {d c : O} (dc : d<c) :
    place (d:=d) (⟨c,(show c≤c from le_rfl)⟩ : Point c) =
      ⟨.upper,none,by simp [Fenced.tag,permits]⟩ := by
  simp [place,not_le_of_gt dc]

theorem place_inner {d c : O} {x : Point c} (h : d<x.val) (e : x.val<c) :
    place (d:=d) x =
      ⟨.inner ⟨x.val,h,e⟩,none,by simp [Fenced.tag,permits]⟩ := by
  simp [place,not_le_of_gt h,ne_of_lt e]

private theorem place_injective {d c : O} (dc : d<c) : Function.Injective (@place d c) := by
  intro x y eq
  obtain hx|hx := le_or_gt x.val d
  · rw [place_left hx] at eq
    obtain hy|hy := le_or_gt y.val d
    · rw [place_left hy] at eq
      have vals := congrArg Cell.pos eq
      exact Subtype.ext (congrArg (fun z : Point d => z.val) (Option.some.inj vals))
    · rcases lt_or_eq_of_le (show y.val≤c from y.prop) with hy'|hy'
      · rw [place_inner hy hy'] at eq
        cases eq
      · have cap : y=(⟨c,(show c≤c from le_rfl)⟩ : Point c) := Subtype.ext hy'
        rw [cap,place_cap dc] at eq
        cases eq
  · obtain hy|hy := le_or_gt y.val d
    · rw [place_left hy] at eq
      rcases lt_or_eq_of_le (show x.val≤c from x.prop) with hx'|hx'
      · rw [place_inner hx hx'] at eq
        cases eq
      · have cap : x=(⟨c,(show c≤c from le_rfl)⟩ : Point c) := Subtype.ext hx'
        rw [cap,place_cap dc] at eq
        cases eq
    · rcases lt_or_eq_of_le (show x.val≤c from x.prop) with hx'|hx' <;> rcases lt_or_eq_of_le (show y.val≤c from y.prop) with hy'|hy'
      · rw [place_inner hx hx',place_inner hy hy'] at eq
        have vals := congrArg Cell.idx eq
        exact Subtype.ext (congrArg (fun z : Tail d c => z.val) (Fenced.inner.inj vals))
      · have cap : y=(⟨c,(show c≤c from le_rfl)⟩ : Point c) := Subtype.ext hy'
        rw [place_inner hx hx',cap,place_cap dc] at eq
        cases eq
      · have cap : x=(⟨c,(show c≤c from le_rfl)⟩ : Point c) := Subtype.ext hx'
        rw [cap,place_cap dc,place_inner hy hy'] at eq
        cases eq
      · exact Subtype.ext (hx'.trans hy'.symm)

private theorem place_surjective {d c : O} (dc : d<c) : Function.Surjective (@place d c) := by
  rintro ⟨idx,pos,h⟩
  cases idx with
  | lower =>
    cases pos with
    | none => simp [Fenced.tag,permits] at h
    | some a =>
      exact ⟨prefixIn dc a,place_left (x:=prefixIn dc a) (d:=d) a.prop⟩
  | upper =>
    cases pos with
    | none => exact ⟨⟨c,(show c≤c from le_rfl)⟩,place_cap dc⟩
    | some a => simp [Fenced.tag,permits] at h
  | inner i =>
    cases pos with
    | none => exact ⟨⟨i.val,i.prop.2.le⟩,place_inner i.prop.1 i.prop.2⟩
    | some a => simp [Fenced.tag,permits] at h

private theorem place_order {d c : O} (dc : d<c) (x y : Point c) :
    x<y ↔ place (d:=d) x < place (d:=d) y := by
  let X0 := (⟨c,(show c≤c from le_rfl)⟩ : Point c)
  have pX0 : place (d:=d) X0 = ⟨.upper,none,by simp [Fenced.tag,permits]⟩ := place_cap dc
  have casesPoint (z : Point c) :
      z.val≤d ∨ (d<z.val ∧ z.val<c) ∨ z=X0 := by
    rcases le_or_gt z.val d with l|l
    · exact .inl l
    · rcases lt_or_eq_of_le (show z.val≤c from z.prop) with h|h
      · exact .inr (.inl ⟨l,h⟩)
      · exact .inr (.inr (Subtype.ext h))
  rcases casesPoint x with hx|⟨hx,hxc⟩|rfl
  · rw [place_left hx]
    rcases casesPoint y with hy|⟨hy,hyc⟩|rfl
    · rw [place_left hy]
      change x.val<y.val ↔ False ∨ (Fenced.lower=Fenced.lower ∧ some (⟨x.val,hx⟩ : Point d)<some ⟨y.val,hy⟩)
      simp
    · rw [place_inner hy hyc]
      exact iff_of_true (hx.trans_lt hy) (Or.inl trivial)
    · rw [pX0]
      exact iff_of_true (hx.trans_lt dc) (Or.inl trivial)
  · rw [place_inner hx hxc]
    rcases casesPoint y with hy|⟨hy,hyc⟩|rfl
    · rw [place_left hy]
      exact iff_of_false (not_lt_of_ge (hy.trans hx.le)) (by intro h; rcases h with f|⟨e,_⟩; exact f; cases e)
    · rw [place_inner hy hyc]
      change x.val<y.val ↔ x.val<y.val ∨ (Fenced.inner _=Fenced.inner _ ∧
        (none : Option (Point d)) < none)
      simp
    · rw [pX0]
      exact iff_of_true hxc (Or.inl trivial)
  · rw [pX0]
    rcases casesPoint y with hy|⟨hy,hyc⟩|rfl
    · rw [place_left hy]
      exact iff_of_false (not_lt_of_ge (show y.val≤c from y.prop)) (by intro h; rcases h with f|⟨e,_⟩; exact f; cases e)
    · rw [place_inner hy hyc]
      exact iff_of_false (not_lt_of_ge (show y.val≤c from y.prop)) (by intro h; rcases h with f|⟨e,_⟩; exact f; cases e)
    · rw [pX0]
      exact iff_of_false (lt_irrefl _) (by intro h; rcases h with f|⟨_,e⟩; exact f; change (none : Option (Point d))<none at e; simp at e)


private theorem prefix_place {d c : O} (dc : d<c) (x : Point d) :
    place (prefixIn dc x) =
      (⟨Fenced.lower,some x,by simp [Fenced.tag,permits]⟩ : Node d c) :=
  place_left (x:=prefixIn dc x) (d:=d) x.prop

/-- All relation tuples are confined to the common prefix. The
tail points and cap retain their order but carry no row tuples. -/
def Supported {d c : O} (dc : d<c) (P : List (Point d) → ℕ → Prop)
    (R : List (Point c) → ℕ → Prop) : Prop :=
  ∀ xs l, R xs l ↔ ∃ ys : List (Point d), ys≠[] ∧ xs=ys.map (prefixIn dc) ∧ P ys l

def fibreRows {d : O} (P : List (Point d) → ℕ → Prop)
    (tag : ℕ) (zs : List (Option (Point d))) (l : ℕ) : Prop :=
  tag=0 ∧ ∃ ys : List (Point d), ys≠[] ∧ zs=ys.map some ∧ P ys l

private theorem lower_sum_rows {d c : O} {P : List (Point d) → ℕ → Prop}
    (ys : List (Point d)) (ne : ys≠[]) (l : ℕ) (p : P ys l) :
    sumRows (fibreRows P)
      (ys.map (fun y => (⟨Fenced.lower, some y, by simp [Fenced.tag,permits]⟩ : Node d c))) l := by
  cases ys with
  | nil => contradiction
  | cons y ys =>
    let lower (z : Point d) : Node d c := ⟨.lower,some z,by simp [Fenced.tag,permits]⟩
    change (∀ x ∈ ys.map lower, x.idx=Fenced.lower) ∧
      fibreRows P 0 (some y :: (ys.map lower).map Cell.pos) l
    refine ⟨?_,⟨rfl,y::ys,ne,?_,p⟩⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      rfl
    · rw [List.map_map]; rfl

private theorem zero_tag_lower {d c : O} {p : Node d c}
    (h : Fenced.tag limitTag p.idx=0) : p.idx=Fenced.lower := by
  cases e : p.idx <;> simp_all [Fenced.tag]

private theorem lower_place {d c : O} {x : Point c}
    (h : (place (d:=d) x).idx=Fenced.lower) : x.val≤d := by
  by_contra! e
  rcases lt_or_eq_of_le (show x.val≤c from x.prop) with xc|xc
  · rw [place_inner e xc] at h
    cases h
  · have cap : x=(⟨c,(show c≤c from le_rfl)⟩ : Point c) := Subtype.ext xc
    subst x
    rw [place_cap e] at h
    cases h

private theorem prefix_of_all_lower {d c : O} (dc : d<c) (xs : List (Point c))
    (hs : ∀ x∈xs, (place (d:=d) x).idx=Fenced.lower) :
    ∃ ys : List (Point d), xs=ys.map (prefixIn dc) ∧
      (xs.map (place (d:=d))).map Cell.pos=ys.map some := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨ys,eq,ep⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have ha : a.val≤d := lower_place (hs a (by simp))
    refine ⟨⟨a.val,ha⟩::ys,?_,?_⟩
    · simp only [List.map_cons,←eq]
      rfl
    · simp only [List.map_cons,place_left ha,ep]

theorem place_rows {d c : O} {R : List (Point c) → ℕ → Prop}
    {P : List (Point d) → ℕ → Prop} {dc : d<c} (h : Supported dc P R)
    (xs : List (Point c)) (l : ℕ) :
    R xs l ↔ sumRows (fibreRows P) (xs.map (place (d:=d))) l := by
  constructor
  · intro hr
    obtain ⟨ys,ne,eq,py⟩ := (h xs l).mp hr
    rw [eq,List.map_map]
    simpa only [Function.comp_def,prefix_place] using lower_sum_rows ys ne l py
  · intro target
    cases xs with
    | nil => exact target.elim
    | cons a as =>
      change (∀ x ∈ as.map (place (d:=d)), x.idx=(place (d:=d) a).idx) ∧
        fibreRows P (Fenced.tag limitTag (place (d:=d) a).idx)
          ((place (d:=d) a).pos :: (as.map (place (d:=d))).map Cell.pos) l at target
      obtain ⟨same,tag,ys,ne,eq,py⟩ := target
      have low := zero_tag_lower tag
      have all : ∀ x∈a::as, (place (d:=d) x).idx=Fenced.lower := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact low
        · exact (same _ (List.mem_map.mpr ⟨x,h,rfl⟩)).trans low
      obtain ⟨zs,eq',ep⟩ := prefix_of_all_lower dc (a::as) all
      have inject : Function.Injective (some : Point d → Option (Point d)) :=
        fun _ _ e => Option.some.inj e
      have e' : zs=ys := (List.map_injective_iff.mpr inject) (ep.symm.trans eq)
      exact (h _ _).mpr ⟨ys,ne,by simpa only [e'] using eq',py⟩

noncomputable def pureTailIso {d c : O} {R : List (Point c) → ℕ → Prop}
    {P : List (Point d) → ℕ → Prop} {dc : d<c} (h : Supported dc P R) :
    RowIso R (sumRows (fibreRows P) :
      List (Node d c) → ℕ → Prop) where
  equiv := Equiv.ofBijective place ⟨place_injective dc,place_surjective dc⟩
  order := place_order dc
  rows := place_rows h


noncomputable def pushCap {e c : O} (ec : e<c) (x : Point e) : Point c := by
  classical
  exact if x.val=e then ⟨c,(show c≤c from le_rfl)⟩ else ⟨x.val,x.prop.trans ec.le⟩

theorem pushCap_top {e c : O} (ec : e<c) :
    pushCap ec ⟨e,(show e≤e from le_rfl)⟩ = ⟨c,(show c≤c from le_rfl)⟩ := by
  simp [pushCap]

theorem pushCap_old {e c : O} (ec : e<c) (x : Point e) (hx : x.val<e) :
    pushCap ec x = ⟨x.val,x.prop.trans ec.le⟩ := by simp [pushCap,ne_of_lt hx]

def TailEquivalent (d e c : O) : Prop :=
  ∀ φ : language.Sentence,
    @BoundedFormula.Realize language (Tail d e) (structureOf (emptyRows (Tail d e)))
      Empty 0 φ Empty.elim Fin.elim0 ↔
    @BoundedFormula.Realize language (Tail d c) (structureOf (emptyRows (Tail d c)))
      Empty 0 φ Empty.elim Fin.elim0

/-- A concrete chart with pure tails. The common row structure is
arbitrary; only the points strictly between prefix and cap are
pure order. -/
noncomputable def pureLocalChart {d e c : O} (de : d<e) (ec : e<c)
    (P : List (Point d) → ℕ → Prop) {R : List (Point e) → ℕ → Prop}
    {S : List (Point c) → ℕ → Prop}
    (r : Supported de P R) (s : Supported (de.trans ec) P S)
    (tails : TailEquivalent d e c) {n : ℕ} (a : Fin n → Point e)
    (frozen : ∀ i, (a i).val≤d ∨ (a i).val=e) :
    LocalFencedChart R S a (pushCap ec ∘ a) where
  I := Tail d e
  J := Tail d c
  U := Option (Point d)
  orderI := inferInstance
  orderJ := inferInstance
  orderU := inferInstance
  allowed := permits
  data := fibreRows P
  source := pureTailIso r
  target := pureTailIso s
  pins := by
    intro i
    change (((place (d:=d) (a i)).idx=Fenced.lower) ∧
        ((place (d:=d) (pushCap ec (a i))).idx=Fenced.lower)) ∨
      (((place (d:=d) (a i)).idx=Fenced.upper) ∧
        ((place (d:=d) (pushCap ec (a i))).idx=Fenced.upper))
    rcases frozen i with lo|top
    · left
      let z : Point c := ⟨(a i).val,(a i).prop.trans ec.le⟩
      have he : pushCap ec (a i)=z := pushCap_old ec _ (lo.trans_lt de)
      have zl : z.val≤d := lo
      rw [he,place_left (x:=a i) lo,place_left (x:=z) zl]
      exact ⟨rfl,rfl⟩
    · right
      have e : a i=(⟨e,(show e≤e from le_rfl)⟩ : Point e) := Subtype.ext top
      rw [e,pushCap_top,place_cap de,place_cap (de.trans ec)]
      exact ⟨rfl,rfl⟩
  same := by
    intro i
    change (place (d:=d) (a i)).pos=(place (d:=d) (pushCap ec (a i))).pos
    rcases frozen i with lo|top
    · let z : Point c := ⟨(a i).val,(a i).prop.trans ec.le⟩
      have he : pushCap ec (a i)=z := pushCap_old ec _ (lo.trans_lt de)
      have zl : z.val≤d := lo
      rw [he,place_left (x:=a i) lo,place_left (x:=z) zl]
    · have e : a i=(⟨e,(show e≤e from le_rfl)⟩ : Point e) := Subtype.ext top
      rw [e,pushCap_top,place_cap de,place_cap (de.trans ec)]
  pure_equiv := tails

/-- Conditional terminal-wave existence step with the concrete
ordinal pure-tail chart constructed in Lean. The remaining
hypothesis is the availability of a row-support cut and two
sentence-equivalent pure order tails above it for each tuple. -/
noncomputable def pureTailElementary {e c : O} (ec : e<c)
    (R : List (Point e) → ℕ → Prop) (S : List (Point c) → ℕ → Prop)
    (supp : ∀ (n : ℕ) (a : Fin n → Point e),
      ∃ (d : O), ∃ de : d<e, ∃ P : List (Point d) → ℕ → Prop,
        Supported de P R ∧ Supported (de.trans ec) P S ∧ TailEquivalent d e c ∧
          ∀ i, (a i).val≤d ∨ (a i).val=e) :
    @ElementaryEmbedding language (Point e) (Point c) (structureOf R) (structureOf S) :=
  elementary_of_local_charts R S (pushCap ec) (fun n a => by
    obtain ⟨d,de,P,r,s,eq,fr⟩ := supp n a
    exact ⟨pureLocalChart de ec P r s eq a fr⟩)

theorem pureTailElementary_fun {e c : O} (ec : e<c)
    (R : List (Point e) → ℕ → Prop) (S : List (Point c) → ℕ → Prop)
    (supp : ∀ (n : ℕ) (a : Fin n → Point e),
      ∃ (d : O), ∃ de : d<e, ∃ P : List (Point d) → ℕ → Prop,
        Supported de P R ∧ Supported (de.trans ec) P S ∧ TailEquivalent d e c ∧
          ∀ i, (a i).val≤d ∨ (a i).val=e) :
    @ElementaryEmbedding.toFun language (Point e) (Point c) (structureOf R) (structureOf S)
      (pureTailElementary ec R S supp) = pushCap ec := rfl


/-- Once all visible rows lie inside the chosen prefix, their
prefix structure is literally the same older canonical diagram.
The support test is independent of the choice of mask. -/
theorem supported_view {d c : O} (dc : d<c) (high : Bool)
    (bound : ∀ xs l, view Fact c high xs l → ∀ x ∈ xs, x.val≤d) :
    Supported dc (fun ys l => Fact (ys.map Subtype.val) l) (view Fact c high) := by
  intro xs l
  constructor
  · intro h
    have hs := bound xs l h
    let ys : List (Point d) := xs.pmap (fun x hx => ⟨x.val,hx⟩) hs
    have eq : ys.map (prefixIn dc)=xs := by
      simp only [ys,List.map_pmap]
      change xs.pmap (fun (a : Point c) (_ : a.val≤d) => id a) hs=xs
      simp only [List.pmap_eq_map,List.map_id]
    have ne : ys≠[] := by
      intro qe
      have xe : xs=[] := by rw [qe,List.map_nil] at eq; exact eq.symm
      have hf := h.1
      rw [xe,List.map_nil] at hf
      simp [Fact] at hf
    have sub : ys.map Subtype.val=xs.map Subtype.val := by
      rw [←eq,List.map_map]
      rfl
    refine ⟨ys,ne,eq.symm,?_⟩
    change Fact (ys.map Subtype.val) l
    rw [sub]
    exact h.1
  · rintro ⟨ys,_,rfl,h⟩
    refine ⟨?_,Or.inl ?_⟩
    · rw [List.map_map]
      exact h
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.prop.trans_lt dc

/-- Build an actual affirmative terminal fact once the visible
diagram is supported on a common lower prefix, and the relevant
pure tails are sentence-equivalent. The whole row (including its
passive entries) is now a native Fact, not an abstract model. -/
theorem terminal_fact_from_pure_tails {e c : O} {xs : List O} {l : ℕ}
    (ec : e<c) (head : xs.head?=some e) (last : xs.getLast?=some c)
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2≤l)
    (tails : ∀ (n : ℕ) (a : Fin n → Point e), ∃ d<e,
      (∀ ys k, view Fact e true ys k → ∀ y ∈ ys, y.val≤d) ∧
      (∀ ys k, view Fact c true ys k → ∀ y ∈ ys, y.val≤d) ∧
      TailEquivalent d e c ∧ ∀ i, (a i).val≤d ∨ (a i).val=e) :
    Fact xs l := by
  let f := pureTailElementary ec (view Fact e true) (view Fact c true) (fun n a => by
    obtain ⟨d,de,src,dst,eq,pins⟩ := tails n a
    exact ⟨d,de,(fun ys l => Fact (ys.map Subtype.val) l),
      supported_view de true src,supported_view (de.trans ec) true dst,eq,pins⟩)
  change Map Fact e c true at f
  have fn : f.fn = pushCap ec := rfl
  have high : (l != 1)=true := bne_iff_ne.mpr (by omega)
  apply (fact_iff_candidate last).mpr
  rw [high]
  refine ⟨⟨inc,by omega,by omega⟩,by omega,e,e,head,?_,ec,f,⟨?_,?_,?_⟩⟩
  · rwa [show xs.length-1-l=0 by omega,←List.head?_eq_getElem?]
  · intro x hx
    change (f.fn x).val=x.val
    rw [fn,pushCap_old ec x hx]
  · intro i x y hx hy
    have fit := (List.getElem?_eq_some_iff.mp hy).1
    have e : i=0 := by omega
    subst i
    have ex : x=(⟨e,(show e≤e from le_rfl)⟩ : Point e) := by
      apply Subtype.ext
      exact Option.some.inj (hx.symm.trans (by rwa [←List.head?_eq_getElem?]))
    have ey : y=c := by
      rw [List.getLast?_eq_getElem?,show xs.length-1=l by omega] at last
      exact Option.some.inj ((by simpa only [Nat.zero_add] using hy.symm : some y=xs[l]?).trans last)
    change (f.fn x).val=y
    rw [fn,ex,pushCap_top,ey]
  · change (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c
    rw [fn,pushCap_top]


/-- Convert a cutoff on visible roofs into a cutoff on every pin.
Step-two (and higher-step) rows at the current cap are masked;
step one is excluded at the cap by the separate hypothesis. -/
theorem prefix_support_of_roofs {d c : O}
    (older : ∀ xs l z, Fact xs l → xs.getLast?=some z → z<c → z≤d)
    (noOne : ∀ xs, Fact xs 1 → xs.getLast?=some c → False) :
    ∀ xs l, view Fact c true xs l → ∀ x ∈ xs, x.val≤d := by
  intro xs l v x hx
  obtain ⟨z,hz⟩ : ∃ z, xs.getLast?=some z := by
    cases xs with
    | nil => simp at hx
    | cons a as => exact ⟨_,rfl⟩
  have zm := List.mem_of_getLast? hz
  have rawLast : (xs.map Subtype.val).getLast?=some z.val := by
    rw [List.getLast?_map,hz]
    rfl
  have zb : z.val<c := by
    rcases v.2 with all|⟨_,one⟩
    · exact all z zm
    · by_contra! hz'
      have eq : z.val=c := le_antisymm z.prop hz'
      have h1 : Fact (xs.map Subtype.val) 1 := by simpa [one] using v.1
      rw [eq] at rawLast
      exact noOne _ h1 rawLast
  have ix := List.mem_iff_getElem.mp (List.mem_map.mpr ⟨x,hx,rfl⟩ : x.val ∈ xs.map Subtype.val)
  obtain ⟨i,hi,xi⟩ := ix
  let ys := xs.map Subtype.val
  change i < ys.length at hi
  have yn : 0<ys.length := by change i<ys.length at hi; omega
  have zi : ys[ys.length-1]'(by omega)=z.val := (List.getElem?_eq_some_iff.mp
    (by simpa only [List.getLast?_eq_getElem?] using rawLast)).2
  have xz : x.val≤z.val := by
    change ys[i]=x.val at xi
    rcases eq_or_lt_of_le (show i≤ys.length-1 by omega) with eq|lt
    · have same : ys[i]?=ys[ys.length-1]? := congrArg (fun k => ys[k]?) eq
      rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by omega),xi,zi] at same
      exact (Option.some.inj same).le
    · have order : ys.Pairwise (· < ·) := (fact_shape v.1).1.1
      have lim : ys.length-1<ys.length := by omega
      have k := List.pairwise_iff_getElem.mp order i (ys.length-1) hi lim lt
      rw [xi,zi] at k
      exact k.le
  exact xz.trans (older _ _ _ v.1 rawLast zb)

/-- The actual open interval above a named cut is order-isomorphic
to an initial ordinal segment whenever its length is supplied. -/
noncomputable def tailIso {d c u : O} (cut : d+1+u=c) :
    RowIso (emptyRows (Tail d c)) (emptyRows (Set.Iio u)) where
  equiv :=
    ⟨fun x => ⟨x.val-(d+1),(sub_lt_of_le (add_one_le_iff.mpr x.prop.1)).mpr (cut.symm ▸ x.prop.2)⟩,
     fun x => ⟨d+1+x.val,(lt_add_one d).trans_le le_self_add,
       cut ▸ (isNormal_add_right (d+1)).strictMono x.prop⟩,
     fun x => Subtype.ext (Ordinal.add_sub_cancel_of_le (add_one_le_iff.mpr x.prop.1)),
     fun x => Subtype.ext (add_sub_cancel (d+1) x.val)⟩
  order := by
    intro x y
    change x.val<y.val ↔ x.val-(d+1)<y.val-(d+1)
    have xy := (isNormal_add_right (d+1)).strictMono.lt_iff_lt
      (a:=x.val-(d+1)) (b:=y.val-(d+1))
    rw [Ordinal.add_sub_cancel_of_le (add_one_le_iff.mpr x.prop.1),
      Ordinal.add_sub_cancel_of_le (add_one_le_iff.mpr y.prop.1)] at xy
    exact xy
  rows := fun _ _ => Iff.rfl

def PureOrdinalEquivalent (u v : O) : Prop :=
  ∀ φ : language.Sentence,
    @BoundedFormula.Realize language (Set.Iio u) (structureOf (emptyRows (Set.Iio u)))
      Empty 0 φ Empty.elim Fin.elim0 ↔
    @BoundedFormula.Realize language (Set.Iio v) (structureOf (emptyRows (Set.Iio v)))
      Empty 0 φ Empty.elim Fin.elim0

theorem tailEquiv_of_lengths {d e c u v : O} (su : d+1+u=e) (sv : d+1+v=c)
    (h : PureOrdinalEquivalent u v) : TailEquivalent d e c := by
  intro φ
  have g := game_of_equivalent_orders h (qrank φ)
  have a : (tailIso su).equiv ∘ (Fin.elim0 : Fin 0 → Tail d e) = Fin.elim0 :=
    Subsingleton.elim _ _
  have b : (tailIso sv).equiv ∘ (Fin.elim0 : Fin 0 → Tail d c) = Fin.elim0 :=
    Subsingleton.elim _ _
  exact game_realize φ le_rfl (game_pullback (tailIso su) (tailIso sv) (by rwa [a,b]))


private theorem choose_cut {base e : O} (be : base<e) (n : ℕ) (a : Fin n → Point e) :
    ∃ d, base≤d ∧ d<e ∧ ∀ i, (a i).val≤d ∨ (a i).val=e := by
  induction n with
  | zero => exact ⟨base,le_rfl,be,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨d,bd,de,keep⟩ := ih (a ∘ Fin.castSucc)
    let x := a (Fin.last n)
    by_cases top : x.val=e
    · refine ⟨d,bd,de,?_⟩
      exact Fin.lastCases (Or.inr top) keep
    · have xe : x.val<e := lt_of_le_of_ne x.prop top
      refine ⟨max d x.val,bd.trans (le_max_left ..), max_lt de xe,?_⟩
      refine Fin.lastCases (Or.inl (le_max_right ..)) (fun i => ?_)
      rcases keep i with h|h
      · exact Or.inl (h.trans (le_max_left ..))
      · exact Or.inr h

/-- Ordinary successor-wave existence from just the known older
roof classification, no step-one row at the new cap, and the
pure ordinal sentence equivalence ρ ≡ ρ·2. In particular the
quantification over support cuts in terminal_fact_from_pure_tails
is discharged by actual ordinal arithmetic. -/
theorem ordinary_wave {base : O} {xs : List O} {l : ℕ}
    (head : xs.head?=some (base+ω^(ω:O)))
    (last : xs.getLast?=some (base+ω^(ω:O)+ω^(ω:O)))
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2≤l)
    (older : ∀ ys k z, Fact ys k → ys.getLast?=some z →
      z<base+ω^(ω:O)+ω^(ω:O) → z≤base)
    (noOne : ∀ ys, Fact ys 1 → ys.getLast?=some (base+ω^(ω:O)+ω^(ω:O)) → False)
    (equiv : PureOrdinalEquivalent (ω^(ω:O)) (ω^(ω:O)*2)) :
    Fact xs l := by
  let ρ : O := ω^(ω:O)
  let e := base+ρ
  let c := e+ρ
  have pos : 0<ρ := opow_pos _ omega0_pos
  have be : base<e := lt_add_of_pos_right _ pos
  have ec : e<c := lt_add_of_pos_right _ pos
  apply terminal_fact_from_pure_tails ec head last inc len l2
  intro n a
  obtain ⟨d,bd,de,keep⟩ := choose_cut be n a
  have lim : IsSuccLimit e := isSuccLimit_add _ (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0)
  have s : d+1<e := by
    rw [←succ_eq_add_one]
    exact lim.isSuccPrelimit.succ_lt de
  obtain ⟨j,hj⟩ := exists_add_of_le (bd.trans (le_of_lt (lt_add_one d)))
  have jρ : j<ρ := (isNormal_add_right base).strictMono.lt_iff_lt.mp (hj.symm ▸ s)
  have eq1 : d+1+ρ=e := by
    rw [hj,add_assoc,add_omega0_opow jρ]
  have eq2 : d+1+(ρ*2)=c := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,←add_assoc,eq1]
  refine ⟨d,de,?_,?_,tailEquiv_of_lengths eq1 eq2 equiv,keep⟩
  · apply prefix_support_of_roofs
    · intro ys k z f hl zl
      exact (older ys k z f hl (zl.trans ec)).trans bd
    · intro ys f hl
      exact (not_le_of_gt be) (older ys 1 e f hl ec)
  · apply prefix_support_of_roofs
    · intro ys k z f hl zl
      exact (older ys k z f hl zl).trans bd
    · exact noOne

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.place_left
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.place_order

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.pureTailIso


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.pureTailElementary


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.terminal_fact_from_pure_tails


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.prefix_support_of_roofs
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.tailEquiv_of_lengths


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureTailChart.ordinary_wave
