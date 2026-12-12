import LogicUnity.CrossRepo.IV6LongCapsCofinality

/-! A finite higher-band move does not need to realize an exact
transplanted cap. It suffices to place its cap between the last
reachable and first unreachable tested endpoints. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

structure HigherBandCapBrackets (hR : presents (·≤1) true R)
    (n : ℕ) (a d : O) (F : Finset O) (g : O→O) : Prop where
  old : ∀ x∈F,x<a → g x=x
  new : ∀ x∈F,a≤x → d≤g x ∧ g x<nextEpsLevel hR d n
  anchor : g a=d
  order : ∀ x∈F,∀ y∈F,x≤y ↔ g x≤g y
  add : ∀ x∈F,∀ y∈F,∀ z∈F,x+y=z ↔ g x+g y=g z
  lower : ∀ x∈F, a<x → ∀ y∈F, y ≤ insideCap hR a n x →
    (∀ z∈F,z ≤ insideCap hR a n x → z≤y) → g y ≤ insideCap hR d n (g x)
  upper : ∀ x∈F, a<x → ∀ y∈F, insideCap hR a n x<y →
    (∀ z∈F,insideCap hR a n x<z → y≤z) → insideCap hR d n (g x)<g y

theorem EpsilonBandTransport.to_cap_brackets (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} {g : O→O}
    (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    (ha : a∈F) (M : EpsilonBandTransport R a d (nextEpsLevel hR d n) F g) :
    HigherBandCapBrackets hR n a d F g := by
  have gx (x : O) (hx : x∈F) (ax : a<x) : d<g x := by
    rw [←M.anchor]
    exact lt_of_not_ge (fun h=>ax.not_ge ((M.order x hx a ha).mpr h))
  refine ⟨M.old,M.new,M.anchor,M.order,M.add,?_,?_⟩
  · intro x hx ax y hy yc top
    have Y : x≤y := top x hx (insideCap_spec hR a n ax (hF x hx)).2.1
    have reach := ((insideCap_spec hR a n ax (hF x hx)).2.2 y Y).mpr yc
    have reach' := (M.tail x hx y hy ax (ax.le.trans Y)).mp reach
    exact ((insideCap_spec hR d n (gx x hx ax) (M.new x hx ax.le).2).2.2 (g y)
      ((M.order x hx y hy).mp Y)).mp reach'
  · intro x hx ax y hy cy _
    have C := (insideCap_spec hR a n ax (hF x hx)).2
    have Y := C.1.trans cy.le
    apply lt_of_not_ge
    intro h
    have T := (insideCap_spec hR d n (gx x hx ax) (M.new x hx ax.le).2).2
    have r := (T.2 (g y) ((M.order x hx y hy).mp Y)).mpr h
    exact cy.not_ge ((C.2 y Y).mp ((M.tail x hx y hy ax (ax.le.trans Y)).mpr r))

theorem HigherBandCapBrackets.compares (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} {g : O→O}
    (M : HigherBandCapBrackets hR n a d F g) {x y : O} (hx : x∈F) (hy : y∈F) (ax : a<x) :
    y ≤ insideCap hR a n x ↔ g y ≤ insideCap hR d n (g x) := by
  classical
  let c := insideCap hR a n x
  let e := insideCap hR d n (g x)
  change y≤c ↔ g y≤e
  constructor
  · intro yc
    let S := F.filter (·≤c)
    have SY : y∈S := Finset.mem_filter.mpr ⟨hy,yc⟩
    let z := S.max' ⟨y,SY⟩
    have zS := Finset.mem_filter.mp (S.max'_mem ⟨y,SY⟩)
    have gz : g z≤e := M.lower x hx ax z zS.1 zS.2
      (fun v vf vc=>S.le_max' v (Finset.mem_filter.mpr ⟨vf,vc⟩))
    exact ((M.order y hy z zS.1).mp (S.le_max' y SY)).trans gz
  · intro ye
    by_contra! cy
    let S := F.filter (c<·)
    have SY : y∈S := Finset.mem_filter.mpr ⟨hy,cy⟩
    let z := S.min' ⟨y,SY⟩
    have zS := Finset.mem_filter.mp (S.min'_mem ⟨y,SY⟩)
    have gz : e<g z := M.upper x hx ax z zS.1 zS.2
      (fun v vf cv=>S.min'_le v (Finset.mem_filter.mpr ⟨vf,cv⟩))
    exact (gz.trans_le ((M.order z zS.1 y hy).mp (S.min'_le y SY))).not_ge ye

theorem HigherBandCapBrackets.to_transport (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} {g : O→O}
    (hF : ∀ x∈F,x<nextEpsLevel hR a n) (ha : a∈F)
    (M : HigherBandCapBrackets hR n a d F g) :
    EpsilonBandTransport R a d (nextEpsLevel hR d n) F g := by
  refine ⟨M.old,M.new,M.anchor,M.order,M.add,?_⟩
  intro x hx y hy ax _
  have gx : d<g x := by
    rw [←M.anchor]
    exact lt_of_not_ge (fun h=>ax.not_ge ((M.order x hx a ha).mpr h))
  have C := (insideCap_spec hR a n ax (hF x hx)).2
  have D := (insideCap_spec hR d n gx (M.new x hx ax.le).2).2
  have cut {u v c : O} (H : RowOneExactCap R u c) : R 1 u v ↔ u≤v ∧ v≤c :=
    ⟨fun r=>⟨presented_row_le hR le_rfl r,(H.2 v (presented_row_le hR le_rfl r)).mp r⟩,
      fun ⟨uv,vc⟩=>(H.2 v uv).mpr vc⟩
  rw [cut C,cut D]
  exact and_congr (M.order x hx y hy) (M.compares hR hx hy ax)

theorem level_succ_closed_at_of_cap_brackets (hR : presents (·≤1) true R)
    (n : ℕ) {a : O} (hn : a∈level R n)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R (n+1))
    (supply : ∀ F : Finset O, a∈F → (∀ x∈F,x<nextEpsLevel hR a n) → ∀ p<a,
      ∃ d g,p<d ∧ d<a ∧ d∈level R (n+1) ∧ HigherBandCapBrackets hR n a d F g) :
    a∈level R (n+1) := by
  have hN := nextEpsLevel_isLeast hR a n
  refine ⟨hn,nextEpsLevel hR a n,hN,?_⟩
  apply epsilonBandTransport_closes hR hN.1.2.le (epsilon_is_limit (level_epsilon n hn))
  intro F hF p hp
  let G := insert a F
  have aG : a∈G := Finset.mem_insert_self _ _
  have fG : F⊆G := fun _ h=>Finset.mem_insert_of_mem h
  have hG : ∀ x∈G,x<nextEpsLevel hR a n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hN.1.2
    · exact hF x hx
  obtain ⟨d,g,pd,da,level,M⟩ := supply G aG hG p hp
  obtain ⟨e,ea,de,el⟩ := cof d da
  have dN := nextEpsLevel_isLeast hR d n
  have reach : R 1 d (nextEpsLevel hR d n) := by
    obtain ⟨_,q,Q,r⟩ := level
    exact (Q.unique dN) ▸ r
  have T := M.to_transport hR hG aG
  refine ⟨d,nextEpsLevel hR d n,g,pd,dN.1.2.le,(dN.2 ⟨el.1,de⟩).trans ea.le,reach,
    ⟨fun x hx=>T.old x (fG hx),fun x hx=>T.new x (fG hx),T.anchor,
      fun x hx y hy=>T.order x (fG hx) y (fG hy),
      fun x hx y hy z hz=>T.add x (fG hx) y (fG hy) z (fG hz),
      fun x hx y hy=>T.tail x (fG hx) y (fG hy)⟩⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.level_succ_closed_at_of_cap_brackets
