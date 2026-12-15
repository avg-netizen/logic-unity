import LogicUnity.CrossRepo.ReflectionRepeatedRoofLandmark
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Regular

/-! Countable elementary cuts in the actual native set structure.
Attach one common greatest point before taking witness closure, so
there is no extra clean-top preservation theorem to assume. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeCuts

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage
open PureTailChart (pushCap pushCap_old pushCap_top)
abbrev O := Ordinal.{0}
noncomputable def Ω : O := ω₁

def Clean (c : O) (xs : List (Point c)) (l : ℕ) : Prop :=
  Fact (xs.map Subtype.val) l ∧ ∀ x∈xs, x.val<c

theorem push_below {a b : O} (lt : a<b) (x : Point a) :
    (pushCap lt x).val<b ↔ x.val<a := by
  rcases lt_or_eq_of_le (show x.val≤a from x.prop) with h|h
  · rw [pushCap_old lt x h]
    exact iff_of_true (h.trans lt) h
  · have eq : x=(⟨a,show a≤a from le_rfl⟩ : Point a) := Subtype.ext h
    rw [eq,pushCap_top]
    simp

theorem push_order {a b : O} (lt : a<b) (x y : Point a) :
    pushCap lt x<pushCap lt y ↔ x<y := by
  have h {x y : Point a} (xy : x<y) : pushCap lt x<pushCap lt y := by
    have xx : x.val<a := (show x.val<y.val from xy).trans_le y.prop
    rcases lt_or_eq_of_le (show y.val≤a from y.prop) with yy|yy
    · rw [pushCap_old lt x xx,pushCap_old lt y yy]; exact xy
    · have eq : y=(⟨a,show a≤a from le_rfl⟩ : Point a) := Subtype.ext yy
      rw [eq,pushCap_top]
      exact (push_below lt x).mpr xx
  refine ⟨?_,h⟩
  intro p
  by_contra! xy
  rcases lt_or_eq_of_le xy with yx|eq
  · exact (not_lt_of_ge (h yx).le) p
  · subst y; exact (lt_irrefl _) p

theorem push_inj {a b : O} (lt : a<b) : Function.Injective (pushCap lt) := by
  intro x y eq
  rcases lt_trichotomy x y with h|p|h
  · exact ((ne_of_lt ((push_order lt x y).mpr h)) eq).elim
  · exact p
  · exact ((ne_of_gt ((push_order lt y x).mpr h)) eq).elim

theorem push_rows {a b : O} (lt : a<b) (xs : List (Point a)) (l : ℕ) :
    Clean b (xs.map (pushCap lt)) l ↔ Clean a xs l := by
  have eq : (∀ x ∈ xs.map (pushCap lt), x.val<b) ↔ ∀ x ∈ xs, x.val<a := by
    constructor
    · intro h x xm
      exact (push_below lt x).mp (h _ (List.mem_map.mpr ⟨x,xm,rfl⟩))
    · intro h y ym
      obtain ⟨x,xm,rfl⟩ := List.mem_map.mp ym
      exact (push_below lt x).mpr (h x xm)
  unfold Clean
  rw [eq,List.map_map]
  apply and_congr_left
  intro hd
  have vals : xs.map (Subtype.val ∘ pushCap lt) = xs.map Subtype.val := by
    apply List.map_congr_left
    intro x xm
    rw [Function.comp_apply,pushCap_old lt x (hd x xm)]
  rw [vals]

noncomputable def pushEmbedding {a b : O} (lt : a<b) :
    @FirstOrder.Language.Embedding language (Point a) (Point b)
      (structureOf (Clean a)) (structureOf (Clean b)) := by
  letI : language.Structure (Point a) := structureOf (Clean a)
  letI : language.Structure (Point b) := structureOf (Clean b)
  refine ⟨⟨pushCap lt,push_inj lt⟩,(fun f _ => Empty.elim f),?_⟩
  intro n r x
  cases r with
  | lt => exact push_order lt (x 0) (x 1)
  | row n l =>
    change Clean b (List.ofFn (pushCap lt ∘ x)) l ↔ Clean a (List.ofFn x) l
    rw [←List.map_ofFn]
    exact push_rows lt _ _

private def symbolCode : (Σ n, Symbol n) → Option (ℕ×ℕ)
  | ⟨_, .lt⟩ => none
  | ⟨n, .row _ l⟩ => some (n,l)

private instance countableRelSymbols : Countable (Σ n, Symbol n) :=
  Function.Injective.countable (f:=symbolCode) (by
    rintro ⟨n,r⟩ ⟨m,s⟩ h
    cases r <;> cases s <;> simp [symbolCode] at h ⊢
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,HEq.rfl⟩)

private instance countableLangSymbols : Countable language.Symbols := by
  change Countable ((Σ n : ℕ, Empty) ⊕ (Σ n, Symbol n))
  infer_instance

private instance countableForm (n : ℕ) : Countable (language.BoundedFormula Empty n) :=
  Function.Injective.countable (f:=fun p => (⟨n,p⟩ : Σ k, language.BoundedFormula Empty k))
    sigma_mk_injective

private theorem omega_limit : IsSuccLimit Ω := Cardinal.isSuccLimit_omega 1

abbrev Small (a : O) := {x : Point Ω // x.val<a ∨ x.val=Ω}

theorem small_countable {a : O} (aΩ : a<Ω) : Countable (Small a) := by
  classical
  have card := Cardinal.lt_omega_iff_card_lt.mp aΩ
  have cr : Countable (Set.Iio a) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp card
  letI := cr
  let code : Small a → Option (Set.Iio a) := fun x =>
    if h : x.val.val<a then some ⟨x.val.val,h⟩ else none
  apply Function.Injective.countable (f:=code)
  intro x y eq
  apply Subtype.ext
  apply Subtype.ext
  by_cases hx : x.val.val<a <;> by_cases hy : y.val.val<a
  · simpa [code,hx,hy,Subtype.ext_iff] using eq
  · simp [code,hx,hy] at eq
  · simp [code,hx,hy] at eq
  · exact (x.prop.resolve_left hx).trans (y.prop.resolve_left hy).symm

def RealizeAt {n : ℕ} (p : language.BoundedFormula Empty (n+1))
    (v : Fin n → Point Ω) (x : Point Ω) : Prop :=
  letI : language.Structure (Point Ω) := structureOf (Clean Ω)
  p.Realize default (Fin.snoc v x)

noncomputable def witness {n : ℕ} (p : language.BoundedFormula Empty (n+1))
    (v : Fin n → Point Ω) : Point Ω := by
  classical
  exact if h : ∃ x, RealizeAt p v x then Classical.choose h else ⟨Ω,show Ω≤Ω from le_rfl⟩

theorem witness_realize {n : ℕ} (p : language.BoundedFormula Empty (n+1))
    (v : Fin n → Point Ω) (x : Point Ω) (ok : RealizeAt p v x) :
    RealizeAt p v (witness p v) := by
  classical
  unfold witness
  rw [dif_pos (show ∃ y, RealizeAt p v y from ⟨x,ok⟩)]
  exact Classical.choose_spec _

abbrev Requests (a : O) :=
  Σ n : ℕ, language.BoundedFormula Empty (n+1) × (Fin n → Small a)

def ClosedAt (a b : O) : Prop :=
  ∀ n (p : language.BoundedFormula Empty (n+1)) (v : Fin n → Small a),
    (witness p (Subtype.val ∘ v)).val < b ∨ (witness p (Subtype.val ∘ v)).val=Ω

theorem closure_step {a : O} (aΩ : a<Ω) :
    ∃ b<Ω, a<b ∧ ClosedAt a b := by
  classical
  letI := small_countable aΩ
  let w (r : Requests a) : Point Ω := witness r.2.1 (Subtype.val ∘ r.2.2)
  let supPt (r : Requests a) : O := if (w r).val=Ω then 0 else (w r).val+1
  have rΩ (r : Requests a) : supPt r<Ω := by
    by_cases h : (w r).val=Ω
    · simpa [supPt,h] using omega_limit.pos
    · have lt := lt_of_le_of_ne (w r).prop h
      have sq := omega_limit.isSuccPrelimit.succ_lt lt
      rw [succ_eq_add_one] at sq
      simpa only [supPt,if_neg h] using sq
  have lim := iSup_lt_omega_one rΩ
  have ap : a+1<Ω := by rw [←succ_eq_add_one]; exact omega_limit.isSuccPrelimit.succ_lt aΩ
  refine ⟨max (a+1) (⨆ r, supPt r),max_lt ap lim,(lt_add_one _).trans_le (le_max_left _ _),?_⟩
  intro n p v
  let r : Requests a := ⟨n,p,v⟩
  change (w r).val<max (a+1) (⨆ r, supPt r) ∨ (w r).val=Ω
  by_cases eq : (w r).val=Ω
  · exact Or.inr eq
  · have le := Ordinal.le_iSup supPt r
    rw [show supPt r=(w r).val+1 from if_neg eq] at le
    exact Or.inl ((lt_add_one _).trans_le (le.trans (le_max_right _ _)))


theorem unbounded_closed {a : O} (aΩ : a<Ω) :
    ∃ c<Ω, a<c ∧ ClosedAt c c := by
  classical
  have ap : a+1<Ω := by rw [←succ_eq_add_one]; exact omega_limit.isSuccPrelimit.succ_lt aΩ
  let step (x : Set.Iio Ω) : Set.Iio Ω :=
    ⟨Classical.choose (closure_step x.prop),(Classical.choose_spec (closure_step x.prop)).1⟩
  let seq : ℕ → Set.Iio Ω := Nat.rec ⟨a+1,ap⟩ (fun _ x => step x)
  let q := fun n => (seq n).val
  have sq (n : ℕ) : q n<q (n+1) := (Classical.choose_spec (closure_step (seq n).prop)).2.1
  have cls (n : ℕ) : ClosedAt (q n) (q (n+1)) :=
    (Classical.choose_spec (closure_step (seq n).prop)).2.2
  have mono := (strictMono_nat_of_lt_succ sq).monotone
  let c := ⨆ i, q i
  have cΩ : c<Ω := iSup_lt_omega_one (fun i => (seq i).prop)
  have qb (n : ℕ) : q n≤c := Ordinal.le_iSup q n
  refine ⟨c,cΩ,(lt_add_one _).trans_le (qb 0),?_⟩
  intro n p v
  have someBound (i : Fin n) : ∃ k, (v i).val.val<q k ∨ (v i).val.val=Ω := by
    rcases (v i).prop with lt|top
    · obtain ⟨k,kk⟩ := Ordinal.lt_iSup_iff.mp lt
      exact ⟨k,Or.inl kk⟩
    · exact ⟨0,Or.inr top⟩
  choose k hk using someBound
  let j := Finset.univ.sup k
  let w : Fin n → Small (q j) := fun i => ⟨(v i).val,
    (hk i).imp_left (fun lt => lt.trans_le (mono (Finset.le_sup (Finset.mem_univ i))))⟩
  have hh := cls j n p w
  change (witness p (Subtype.val ∘ v)).val<q (j+1) ∨
    (witness p (Subtype.val ∘ v)).val=Ω at hh
  exact hh.imp_left (fun lt => lt.trans_le (qb (j+1)))

noncomputable def elementaryCut {a : O} (aΩ : a<Ω) (cl : ClosedAt a a) :
    @ElementaryEmbedding language (Point a) (Point Ω) (structureOf (Clean a)) (structureOf (Clean Ω)) := by
  letI : language.Structure (Point a) := structureOf (Clean a)
  letI : language.Structure (Point Ω) := structureOf (Clean Ω)
  apply Embedding.toElementaryEmbedding (pushEmbedding aΩ)
  intro n p v x ok
  let t : Fin n → Point Ω := pushCap aΩ ∘ v
  let w : Fin n → Small a := fun i => ⟨t i,by
    rcases lt_or_eq_of_le (show (v i).val≤a from (v i).prop) with low|top
    · apply Or.inl
      change (pushCap aΩ (v i)).val < a
      rw [pushCap_old aΩ _ low]
      exact low
    · have eq : v i=(⟨a,show a≤a from le_rfl⟩ : Point a) := Subtype.ext top
      exact Or.inr (by simp [t,eq,pushCap_top])⟩
  let y := witness p t
  have yOK := witness_realize p t x ok
  rcases cl n p w with hy|hy
  · refine ⟨⟨y.val,hy.le⟩,?_⟩
    have eq : pushCap aΩ (⟨y.val,hy.le⟩ : Point a)=y := pushCap_old aΩ _ hy
    change RealizeAt p t (pushCap aΩ ⟨y.val,hy.le⟩)
    rwa [eq]
  · refine ⟨⟨a,show a≤a from le_rfl⟩,?_⟩
    have eq : y=(⟨Ω,show Ω≤Ω from le_rfl⟩ : Point Ω) := Subtype.ext hy
    change RealizeAt p t (pushCap aΩ ⟨a,show a≤a from le_rfl⟩)
    rw [pushCap_top,←eq]
    exact yOK

theorem push_comp {a b c : O} (ab : a<b) (bc : b<c) (x : Point a) :
    pushCap bc (pushCap ab x)=pushCap (ab.trans bc) x := by
  rcases lt_or_eq_of_le (show x.val≤a from x.prop) with old|top
  · rw [pushCap_old ab x old,pushCap_old (ab.trans bc) x old]
    exact pushCap_old bc _ (old.trans ab)
  · have eq : x=(⟨a,show a≤a from le_rfl⟩ : Point a) := Subtype.ext top
    rw [eq,pushCap_top,pushCap_top,pushCap_top]

noncomputable def betweenCuts {a b : O} (ab : a<b) (bΩ : b<Ω)
    (ca : ClosedAt a a) (cb : ClosedAt b b) :
    @ElementaryEmbedding language (Point a) (Point b) (structureOf (Clean a)) (structureOf (Clean b)) := by
  letI : language.Structure (Point a) := structureOf (Clean a)
  letI : language.Structure (Point b) := structureOf (Clean b)
  letI : language.Structure (Point Ω) := structureOf (Clean Ω)
  refine ⟨pushCap ab,?_⟩
  intro n p xs
  have fa := (elementaryCut (ab.trans bΩ) ca).map_formula p xs
  have fb := (elementaryCut bΩ cb).map_formula p (pushCap ab ∘ xs)
  change p.Realize (pushCap (ab.trans bΩ) ∘ xs) ↔ p.Realize xs at fa
  change p.Realize (pushCap bΩ ∘ (pushCap ab ∘ xs)) ↔ p.Realize (pushCap ab ∘ xs) at fb
  have eq : pushCap bΩ ∘ (pushCap ab ∘ xs)=pushCap (ab.trans bΩ) ∘ xs :=
    funext (fun i => push_comp ab bΩ (xs i))
  rw [eq] at fb
  exact fb.symm.trans fa


def MultipleHeads (c : O) : Prop :=
  ∃ a x b y, a≠b ∧ Fact [a,x,c] 2 ∧ Fact [b,y,c] 2

theorem one_head_of_not {c a x b y : O} (un : ¬MultipleHeads c)
    (f : Fact [a,x,c] 2) (g : Fact [b,y,c] 2) : a=b := by
  by_contra h
  exact un ⟨a,x,b,y,h,f,g⟩

theorem no_one_of_earlier {c : O} (un : ∀ z<c, ¬MultipleHeads z) (xs : List O)
    (last : xs.getLast?=some c) : ¬ Fact xs 1 := by
  intro f
  have len := WaveBoundary.not_nonterminal_of_unique_earlier_heads f last
    (fun lt p q => one_head_of_not (un _ lt) p q)
  have big := (fact_shape f).2
  omega

theorem clean_is_high {c : O} (cΩ : c<Ω) (un : ∀ z<Ω, ¬MultipleHeads z) :
    Clean c=view Fact c true := by
  funext xs l
  apply propext
  refine ⟨fun ⟨f,all⟩ => ⟨f,Or.inl all⟩,?_⟩
  rintro ⟨f,all|⟨_,rfl⟩⟩
  · exact ⟨f,all⟩
  · cases xs with
    | nil => simp [Fact] at f
    | cons x xs =>
      obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
      have last : ((x::xs).map Subtype.val).getLast?=some z.val := by
        rw [List.getLast?_map,zl]; rfl
      have zΩ : z.val<Ω := z.prop.trans_lt cΩ
      exact (no_one_of_earlier (fun _ yz => un _ (yz.trans zΩ)) _ last f).elim

noncomputable def retag {a b : O} {R S : List (Point a) → ℕ → Prop}
    {T U : List (Point b) → ℕ → Prop}
    (src : R=S) (dst : T=U)
    (g : @ElementaryEmbedding language (Point a) (Point b) (structureOf R) (structureOf T)) :
    @ElementaryEmbedding language (Point a) (Point b) (structureOf S) (structureOf U) :=
  src ▸ dst ▸ g

theorem retag_apply {a b : O} {R S : List (Point a) → ℕ → Prop}
    {T U : List (Point b) → ℕ → Prop} (src : R=S) (dst : T=U)
    (g : @ElementaryEmbedding language (Point a) (Point b) (structureOf R) (structureOf T))
    (x : Point a) :
    @ElementaryEmbedding.toFun language (Point a) (Point b) (structureOf S) (structureOf U)
      (retag src dst g) x =
    @ElementaryEmbedding.toFun language (Point a) (Point b) (structureOf R) (structureOf T) g x := by
  subst S U
  rfl

theorem row_between {a x b : O} (ax : a<x) (xb : x<b) (bΩ : b<Ω)
    (un : ∀ z<Ω, ¬MultipleHeads z) (ca : ClosedAt a a) (cb : ClosedAt b b) :
    Fact [a,x,b] 2 := by
  have ab := ax.trans xb
  let g : Map Fact a b true :=
    retag (clean_is_high (ab.trans bΩ) un) (clean_is_high bΩ un) (betweenCuts ab bΩ ca cb)
  have eq : g.fn=pushCap ab := by
    funext v
    exact retag_apply _ _ _ v
  exact FirstLongWave.terminal_fact_from_pushCap ab g eq rfl rfl
    (by simp [ax,xb,ab]) rfl (by decide)

theorem exists_countable_multiple_heads : ∃ c<Ω, MultipleHeads c := by
  classical
  by_contra! un
  have w : (0:O)<Ω := omega_limit.pos
  obtain ⟨a,aΩ,_,ca⟩ := unbounded_closed w
  have as' : a+1<Ω := by rw [←succ_eq_add_one]; exact omega_limit.isSuccPrelimit.succ_lt aΩ
  obtain ⟨b,bΩ,ab,cb⟩ := unbounded_closed as'
  have bs' : b+1<Ω := by rw [←succ_eq_add_one]; exact omega_limit.isSuccPrelimit.succ_lt bΩ
  obtain ⟨c,cΩ,bc,cc⟩ := unbounded_closed bs'
  have p := row_between (lt_add_one a) (ab.trans ((lt_add_one b).trans bc)) cΩ un ca cc
  have q := row_between (lt_add_one b) bc cΩ un cb cc
  exact un c cΩ ⟨a,a+1,b,b+1,ne_of_lt ((lt_add_one a).trans ab),p,q⟩

theorem first_countable_multiple_heads :
    ∃ c<Ω, TripleLimitSource.triple<c ∧ MultipleHeads c ∧
      (∀ z<c, ¬MultipleHeads z) ∧
      ∀ {z : O} {xs : List O} {l : ℕ}, z≤c →
        xs.getLast?=some z → Fact xs l → xs.length=l+1 := by
  obtain ⟨c,cc,min⟩ := (wellFounded_lt (α:=O)).has_min
    {c | c<Ω ∧ MultipleHeads c} (by
      obtain ⟨z,zΩ,h⟩ := exists_countable_multiple_heads
      exact ⟨z,zΩ,h⟩)
  have earlier (z : O) (zc : z<c) : ¬MultipleHeads z :=
    fun h => min z ⟨zc.trans cc.1,h⟩ zc
  have gt : TripleLimitSource.triple<c := by
    by_contra! le
    obtain ⟨a,x,b,y,ne,p,q⟩ := cc.2
    rcases lt_or_eq_of_le le with lt|rfl
    · exact ne (ExceptionalScaleCore.unique_at (PostInfiniteUniform.exact_below_triple lt) p q)
    · have pa := (AdjoinTripleCap.exact_first_triple_limit rfl).mp p
      have qa := (AdjoinTripleCap.exact_first_triple_limit rfl).mp q
      exact ne (Option.some.inj (pa.2.2.2.trans qa.2.2.2.symm))
  refine ⟨c,cc.1,gt,cc.2,earlier,?_⟩
  intro z xs l zc last f
  exact WaveBoundary.not_nonterminal_of_unique_earlier_heads f last
    (fun lt p q => one_head_of_not (earlier _ (lt.trans_le zc)) p q)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeCuts

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeCuts.unbounded_closed
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeCuts.betweenCuts
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeCuts.first_countable_multiple_heads
