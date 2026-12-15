import LogicUnity.CrossRepo.ReflectionAdjoinNativeCap

/-! Consequences of the first verified infinite-scale row. The new
row is a visible named-head marker after its own cap. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterInfiniteWave

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open AllFiniteScales PostLimitUniform FirstDoubleLimit
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

def visibleHead : Unary :=
  (BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 0),.var (.inr 1),.var (.inr 2)] :
    language.BoundedFormula Empty 3).ex.ex

theorem head_realize {c : O} (R : List (Point c) → ℕ → Prop) (a : Point c) :
    letI := structureOf R
    Holds visibleHead (Empty.elim : Empty → Point c) a ↔ ∃ x y, R [a,x,y] 2 := by
  letI := structureOf R
  unfold visibleHead Holds
  simp only [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,h⟩

theorem head_view {a c : O} (high : Bool) (ac : a≤c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      visibleHead Empty.elim ⟨a,ac⟩ ↔ ∃ x y, y<c ∧ Fact [a,x,y] 2 := by
  letI := structureOf (view Fact c high)
  rw [head_realize (view Fact c high)]
  constructor
  · rintro ⟨x,y,f,mask⟩
    have yc : y.val<c := by
      rcases mask with all|h
      · exact all _ (by simp)
      · omega
    exact ⟨x.val,y.val,yc,f⟩
  · rintro ⟨x,y,yc,f⟩
    have inc := (fact_shape f).1.1
    have ay := (List.pairwise_cons.mp inc).1 y (by simp)
    have xy := (List.pairwise_cons.mp inc.of_cons).1 y (by simp)
    refine ⟨⟨x,(xy.trans yc).le⟩,⟨y,yc.le⟩,f,Or.inl ?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    exacts [ay.trans yc,xy.trans yc,yc]

theorem limit_not_finite_head (h : ℕ) (i : O) : limit≠low h i := by
  intro hq
  have ix : limit=2*i+1 := (isNormal_mul_right (width_pos h)).strictMono.injective
    ((width_mul_limit h).trans hq)
  have lt : 2*i<limit := ix.symm ▸ lt_add_one _
  have bad := limit_isLimit.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,←ix] at bad
  exact (lt_irrefl _) bad

theorem no_head_limit_before_target {x y : O} (yt : y<target) : ¬ Fact [limit,x,y] 2 := by
  intro f
  obtain ⟨_,_,_,a,ha,h,i,ai,_⟩ := (exact_below_double yt _ _ rfl).mp f
  exact limit_not_finite_head h i ((Option.some.inj ha).trans ai)

theorem named_head_source {e c : O} {high : Bool} (tc : target<c) (le : limit≤e)
    (g : Map Fact e c high) (fix : (g.fn ⟨limit,le⟩).val=limit) : target<e := by
  by_contra! et
  have fix' : g.fn ⟨limit,le⟩=(⟨limit,source_lt.le.trans tc.le⟩ : Point c) := Subtype.ext fix
  have h := map_test g visibleHead ⟨limit,le⟩
  rw [fix',head_view,head_view] at h
  obtain ⟨x,y,ye,hr⟩ := h.mp ⟨limit+1,target,tc,AdjoinNativeCap.first_infinite_wave⟩
  exact no_head_limit_before_target (ye.trans_le et) hr

theorem not_move_limit_to_target {e c : O} {high : Bool}
    (le : limit<e) (tc : target<c) (g : Map Fact e c high) :
    (g.fn ⟨limit,le.le⟩).val≠target := by
  intro mv
  have p : g.fn ⟨limit,le.le⟩=(⟨target,tc.le⟩ : Point c) := Subtype.ext mv
  have test := map_test g roof ⟨limit,le.le⟩
  rw [p,roof_view,roof_view] at test
  obtain ⟨_,x,y,f⟩ := test.mp ⟨tc,limit,limit+1,AdjoinNativeCap.first_infinite_wave⟩
  exact no_fact_at_limit (xs:=[x,y,limit]) rfl f

theorem unique_through_target {a x y u v : O} (al : a≤target)
    (f : Fact [x,y,a] 2) (g : Fact [u,v,a] 2) : x=u := by
  rcases lt_or_eq_of_le al with lt|rfl
  · exact UnboundedScaleCore.unique_at (exact_below_double lt) f g
  · have hf := (AdjoinNativeCap.exact_first_double_limit rfl).mp f
    have hg := (AdjoinNativeCap.exact_first_double_limit rfl).mp g
    exact Option.some.inj (hf.2.2.2.trans hg.2.2.2.symm)

theorem roof_target : Roof target := ⟨limit,limit+1,AdjoinNativeCap.first_infinite_wave⟩

/-- The verified C-scale wave restarts the ordinary diagram on the
right. No intermediate extra row and no nonterminal row occurs. -/
theorem exact_first_postwave_band (c : O) (lo : target<c) (hi : c≤target+rho+rho)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=target+rho+rho ∧ xs.head?=some (target+rho) := by
  induction c using (wellFounded_lt (α:=O)).induction generalizing xs l with
  | h c ih =>
    have older : ∀ ys k z, Fact ys k → ys.getLast?=some z → z<c → z≤target := by
      intro ys k z f hl zc
      by_contra! tz
      have p := (ih z zc tz (zc.le.trans hi) hl).mp f
      rw [p.2.2.2.1] at zc
      exact (not_lt_of_ge hi) zc
    apply PostLongBand.band_of_protected_roofs_terminal lo (Or.inl roof_target) hi _ older last
    intro ys k hl f
    apply not_nonterminal_of_unique_earlier_heads f hl
    intro a x y u v ac f g
    exact unique_through_target (older _ _ _ f rfl ac) f g

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterInfiniteWave

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterInfiniteWave.named_head_source
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterInfiniteWave.not_move_limit_to_target
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterInfiniteWave.exact_first_postwave_band
