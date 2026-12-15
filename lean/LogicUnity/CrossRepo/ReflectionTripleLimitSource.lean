import LogicUnity.CrossRepo.ReflectionPostInfiniteUniform

/-! The only possible cap push at 3C, and the new elementary
source obstruction if the first repeated head is realized. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleLimitSource

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open AllFiniteScales ExceptionalScaleCore PostInfiniteUniform
open TransfiniteWaveInduction (rho)
open FirstDoubleLimit (target source_lt)
open PureTailChart (pushCap)
open FirstLongWave (terminal_fact_from_pushCap)
open FirstLongExact (terminal_cap_of_length)
abbrev O := Ordinal.{0}
noncomputable def triple : O := target+limit

theorem target_lt_triple : target<triple := lt_add_of_pos_right _ PostLimitUniform.limit_isLimit.pos
theorem limit_lt_triple : limit<triple := source_lt.trans target_lt_triple

theorem all_cofinal_at_triple (k : ℕ) : cofinal (AtScale k) triple := by
  have eq : grid k (target+limit)=triple := by
    rw [grid_add_target,PostLimitUniform.grid_limit,triple]
  have h := grid_limit_roofs (m:=k) (i:=target+limit) (c:=triple)
    (fun _ zt => exact_below_triple zt) eq.le (isSuccLimit_add _ PostLimitUniform.limit_isLimit)
  exact eq ▸ h

theorem exact_source {e : O} (et : e<triple) (f : Map Fact e triple true)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=triple)
    (fix : ∀ x : Point e, x.val<e → (f.fn x).val=x.val) : e=limit := by
  have base := LimitSource.source_at_least_limit limit_lt_triple.le f
  rcases lt_or_eq_of_le base with lt|eq
  · have t := AfterInfiniteWave.named_head_source target_lt_triple lt.le f (fix _ lt)
    let d := e-target
    have sum : target+d=e := Ordinal.add_sub_cancel_of_le t.le
    have small : d<limit := (isNormal_add_right target).strictMono.lt_iff_lt.mp (by rwa [sum])
    obtain ⟨n,nd⟩ := AllFiniteScales.cut_cofinal small
    have etop := sum ▸ (isNormal_add_right target).strictMono.monotone nd.le
    have co := (scale_cofinality_at_caps f cap (n+1)).mp (all_cofinal_at_triple (n+1))
    obtain ⟨z,lz,ze,sz⟩ := co target t
    rcases (scales_exact (c:=triple) (fun _ hz => exact_below_triple hz) _ (ze.trans et)).mp sz with
      ⟨h,nh,i,rfl⟩|rfl
    · exact (excluded_high nh lz.le ze.le etop).elim
    · exact ((lt_irrefl _) lz).elim
  · exact eq.symm

def CapShift : Prop :=
  ∃ f : Map Fact limit triple true, f.fn=pushCap limit_lt_triple

theorem exact_at_triple {xs : List O} {l : ℕ} (last : xs.getLast?=some triple) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      xs.head?=some limit ∧ CapShift := by
  constructor
  · intro row
    obtain ⟨e,head,len,steps,et,g,cap,fix⟩ :=
      terminal_cap_of_length (terminal (fun _ zt => exact_below_triple zt) last row) last row
    have eqe := exact_source et g cap fix
    subst e
    refine ⟨(fact_shape row).1.1,len,steps,head,g,?_⟩
    funext x
    apply Subtype.ext
    rcases lt_or_eq_of_le (show x.val≤limit from x.prop) with old|top
    · rw [PureTailChart.pushCap_old limit_lt_triple x old]
      exact fix x old
    · have eq : x=(⟨limit,(show limit≤limit from le_rfl)⟩ : Point limit) := Subtype.ext top
      rw [eq,PureTailChart.pushCap_top]
      exact cap
  · rintro ⟨inc,len,steps,head,f,eq⟩
    exact terminal_fact_from_pushCap limit_lt_triple f eq head last inc len steps

theorem wave_iff : Fact [limit,limit+1,triple] 2 ↔ CapShift := by
  have a := lt_add_one limit
  have bt : limit+1<target :=
    (isNormal_add_right limit).strictMono (one_lt_omega0.trans_le
      (Ordinal.right_le_opow _ rho_gt_one))
  have b := bt.trans target_lt_triple
  exact (exact_at_triple rfl).trans ⟨fun p => p.2.2.2.2,
    fun sh => ⟨by simp [a,b,a.trans b],rfl,by decide,rfl,sh⟩⟩

theorem finite_unique_roof {a b c : O} (p : PairAtSomeScale a b) (q : PairAtSomeScale a c) : b=c := by
  obtain ⟨h,i,ha,hb⟩ := p
  obtain ⟨k,j,ka,kc⟩ := q
  have eq : low h i=low k j := ha.symm.trans ka
  rcases lt_trichotomy h k with lt|rfl|gt
  · rcases cross_scale lt i j with left|right|nest
    · exact ((ne_of_lt (lt_of_le_of_lt (low_lt_high h i).le left)) eq).elim
    · exact ((ne_of_gt (lt_of_le_of_lt (low_lt_high k j).le right)) eq).elim
    · exact ((ne_of_gt nest.1) eq).elim
  · have ee := (isNormal_mul_right (width_pos h)).strictMono.injective eq
    have ix : 2*i=2*j := by
      rw [←succ_eq_add_one,←succ_eq_add_one] at ee
      exact le_antisymm (succ_le_succ_iff.mp ee.le) (succ_le_succ_iff.mp ee.ge)
    have jx := (isNormal_mul_right (show (0:O)<2 from by exact_mod_cast (show (0:ℕ)<2 by decide))).strictMono.injective ix
    exact hb.trans (jx ▸ kc.symm)
  · rcases cross_scale gt j i with left|right|nest
    · exact ((ne_of_gt (lt_of_le_of_lt (low_lt_high k j).le left)) eq).elim
    · exact ((ne_of_lt (lt_of_le_of_lt (low_lt_high h i).le right)) eq).elim
    · exact ((ne_of_lt nest.1) eq).elim

theorem no_shared_head_below {a x y b c : O} (bt : b<triple) (ct : c<triple)
    (p : Fact [a,x,b] 2) (q : Fact [a,y,c] 2) : b=c := by
  obtain ⟨_,_,_,u,hu,pu⟩ := (exact_below_triple bt _ _ rfl).mp p
  obtain ⟨_,_,_,v,hv,pv⟩ := (exact_below_triple ct _ _ rfl).mp q
  have ueq : a=u := Option.some.inj hu
  have veq : a=v := Option.some.inj hv
  subst u v
  rcases pu with pu|⟨rfl,rfl⟩ <;> rcases pv with pv|⟨ae,be⟩
  · exact finite_unique_roof pu pv
  · obtain ⟨h,i,hq,_⟩ := pu
    exact (AfterInfiniteWave.limit_not_finite_head h i (ae.symm.trans hq)).elim
  · obtain ⟨h,i,hq,_⟩ := pv
    exact (AfterInfiniteWave.limit_not_finite_head h i hq).elim
  · exact be.symm

def shared : language.Sentence :=
  ((BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 0),.var (.inr 1),.var (.inr 2)] ⊓
      BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 0),.var (.inr 1),.var (.inr 3)]) ⊓
      BoundedFormula.rel Symbol.lt ![.var (.inr 2),.var (.inr 3)] :
       language.BoundedFormula Empty 4).ex.ex.ex.ex

theorem shared_realize {c : O} {high : Bool} :
    @Sentence.Realize language (Point c) (structureOf (view Fact c high)) shared ↔
    ∃ a x y z : Point c, (view Fact c high [a,x,y] 2 ∧ view Fact c high [a,x,z] 2) ∧ y<z := by
  letI := structureOf (view Fact c high)
  unfold shared Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_ex,BoundedFormula.realize_inf]
  constructor
  · rintro ⟨a,x,y,z,p⟩
    exact ⟨a,x,y,z,p⟩
  · rintro ⟨a,x,y,z,p⟩
    exact ⟨a,x,y,z,p⟩

theorem no_shared_view {c : O} {high : Bool} (ct : c≤triple) :
    ¬ @Sentence.Realize language (Point c) (structureOf (view Fact c high)) shared := by
  intro h
  obtain ⟨a,x,y,z,⟨⟨p,py⟩,⟨q,qz⟩⟩,lt⟩ := shared_realize.mp h
  have yb : y.val<c := by rcases py with u|u; exact u _ (by simp); omega
  have zb : z.val<c := by rcases qz with u|u; exact u _ (by simp); omega
  exact (ne_of_lt (show y.val<z.val from lt)) (no_shared_head_below (yb.trans_le ct) (zb.trans_le ct) p q)

theorem shared_view {c : O} {high : Bool} (tc : triple<c) (wave : CapShift) :
    @Sentence.Realize language (Point c) (structureOf (view Fact c high)) shared := by
  let a : Point c := ⟨limit,limit_lt_triple.le.trans tc.le⟩
  have xt : limit+1<target :=
    (isNormal_add_right limit).strictMono (one_lt_omega0.trans_le (Ordinal.right_le_opow _ rho_gt_one))
  let x : Point c := ⟨limit+1,xt.le.trans (target_lt_triple.le.trans tc.le)⟩
  let y : Point c := ⟨target,target_lt_triple.le.trans tc.le⟩
  let z : Point c := ⟨triple,tc.le⟩
  refine shared_realize.mpr ⟨a,x,y,z,⟨⟨AdjoinNativeCap.first_infinite_wave,Or.inl ?_⟩,
    ⟨wave_iff.mpr wave,Or.inl ?_⟩⟩,target_lt_triple⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    exacts [limit_lt_triple.trans tc,xt.trans (target_lt_triple.trans tc),target_lt_triple.trans tc]
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    exacts [limit_lt_triple.trans tc,xt.trans (target_lt_triple.trans tc),tc]

theorem source_after_triple {e c : O} {high : Bool} (tc : triple<c) (wave : CapShift)
    (g : Map Fact e c high) : triple<e := by
  by_contra! et
  have transfer := @ElementaryEmbedding.map_sentence language (Point e) (Point c)
    (structureOf (view Fact e high)) (structureOf (view Fact c high)) g shared
  exact no_shared_view et (transfer.mpr (shared_view tc wave))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleLimitSource

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleLimitSource.exact_at_triple
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleLimitSource.source_after_triple
