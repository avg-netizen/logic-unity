import LogicUnity.CrossRepo.ReflectionForestTerminalTops
import Mathlib.Data.Sum.Order
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.FinCases

/-! A controlled construction with only one interface to the lower world.
Port facts are the only mixed triples, so a successful joint sample gives
two isolated terminal leaves without assuming reflection of arbitrary
diagrams involving upper endpoints. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8 ReflectionCertificates.Converse

variable {Ω : Type*} [LinearOrder Ω]

def Triple (S : CleanRows.Sys Ω) (x y z : Ω) : Prop := S.Act [x,y,z] 1

def FiniteReflect (R : Ω → Ω → Ω → Prop) (a b : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
  (∀ x ∈ F, x < a → h x = x) ∧
  (b ∈ F → h b = a) ∧
  (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, R x y z → R (h x) (h y) (h z))

theorem lower_reflect (S : CleanRows.Sys Ω) {a b c : Ω} (ab : a < b)
    (A : Triple S a b c) (F : Finset Ω) (before : ∀ x ∈ F, x < c) :
    ∃ h, FiniteReflect (Triple S) a b F h := by
  obtain ⟨h, hm, fix, pin, keep⟩ := S.reflect [a,b] c 1 A F before
  refine ⟨h, hm, ?_, fun hb => pin 0 a b rfl rfl hb, ?_⟩
  · intro x hx xa
    exact fix x hx (by simp; exact ⟨xa,xa.trans ab⟩)
  · intro x hx y hy z hz act
    apply keep _ _ act
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

/-- The lower-world requirements for the one-port extension. -/
structure Reservoir (S : CleanRows.Sys Ω) where
  ordered : ∀ {x y z}, Triple S x y z → x < y ∧ y < z
  Port : Ω → Ω → Prop
  port_order : ∀ {x y}, Port x y → x < y
  reflect : ∀ {x y}, Port x y → ∀ F, ∃ h, FiniteReflect (Triple S) x y F h
  sample : ∀ F : Finset Ω, ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧ Port u v ∧
    ∀ x ∈ F, ∀ y ∈ F, Port x y → Triple S x y u

/-- For downward-closed top fibers, cofinally many pairs with unbounded
tops are enough. Finite sampling uses a new head beyond all parameters. -/
noncomputable def Reservoir.of_cofinal (S : CleanRows.Sys Ω)
    (ord : ∀ {x y z}, Triple S x y z → x < y ∧ y < z)
    (down : ∀ {x y z t}, Triple S x y z → y < t → t < z → Triple S x y t)
    (unbounded : ∀ F : Finset Ω, ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
      ∀ G : Finset Ω, ∃ t, (∀ z ∈ G, z < t) ∧ Triple S u v t) : Reservoir S where
  ordered := ord
  Port x y := ∀ G : Finset Ω, ∃ t, (∀ z ∈ G, z < t) ∧ Triple S x y t
  port_order := by
    intro x y p
    obtain ⟨t,_,h⟩ := p ∅
    exact (ord h).1
  reflect := by
    intro x y p F
    obtain ⟨t, ht, h⟩ := p F
    exact lower_reflect S (ord h).1 h F ht
  sample := by
    classical
    intro F
    obtain ⟨u,v,hu,uv,p⟩ := unbounded F
    refine ⟨u,v,hu,uv,p,?_⟩
    intro x hx y hy old
    obtain ⟨t, ht, f⟩ := old {u}
    exact down f (hu y hy) (ht u (by simp))

abbrev World (Ω : Type*) := Ω ⊕ₗ Fin 4
abbrev lo (x : Ω) : World Ω := Sum.inlₗ x
abbrev hi (i : Fin 4) : World Ω := Sum.inrₗ i

omit [LinearOrder Ω] in
private theorem lo_injective : Function.Injective (lo : Ω → World Ω) := by
  intro x y e
  exact Sum.inl.inj (congrArg ofLex e)

private theorem lo_lt_lo (x y : Ω) : lo x < lo y ↔ x < y :=
  Sum.Lex.inl_lt_inl_iff
private theorem lo_lt_hi (x : Ω) (i : Fin 4) : lo x < hi i :=
  Sum.Lex.inl_lt_inr _ _
private theorem hi_lt_hi (i j : Fin 4) : hi i < (hi j : World Ω) ↔ i < j :=
  Sum.Lex.inr_lt_inr_iff
private theorem not_hi_lt_lo (i : Fin 4) (x : Ω) : ¬ hi i < lo x := by
  intro h
  exact (not_lt_of_ge (lo_lt_hi x i).le) h

inductive Edge {S : CleanRows.Sys Ω} (P : Reservoir S) :
    World Ω → World Ω → World Ω → Prop
  | old {x y z} : Triple S x y z → Edge P (lo x) (lo y) (lo z)
  | port {x y} : P.Port x y → Edge P (lo x) (lo y) (hi 0)
  | first : Edge P (hi 0) (hi 1) (hi 2)
  | second : Edge P (hi 0) (hi 2) (hi 3)

theorem edge_order {S : CleanRows.Sys Ω} {P : Reservoir S} {a b c : World Ω}
    (A : Edge P a b c) : a < b ∧ b < c := by
  cases A with
  | old H =>
    obtain ⟨l,r⟩ := P.ordered H
    exact ⟨(lo_lt_lo ..).2 l,(lo_lt_lo ..).2 r⟩
  | port H => exact ⟨(lo_lt_lo ..).2 (P.port_order H),lo_lt_hi ..⟩
  | first => exact ⟨(hi_lt_hi ..).2 (by decide),(hi_lt_hi ..).2 (by decide)⟩
  | second => exact ⟨(hi_lt_hi ..).2 (by decide),(hi_lt_hi ..).2 (by decide)⟩

private noncomputable def pull (F : Finset (World Ω)) : Finset Ω :=
  F.preimage lo lo_injective.injOn

omit [LinearOrder Ω] in
private theorem mem_pull {F : Finset (World Ω)} {x : Ω} : x ∈ pull F ↔ lo x ∈ F :=
  Finset.mem_preimage

private def combine (f : Ω → Ω) (g : Fin 4 → World Ω) (x : World Ω) : World Ω :=
  Sum.elim (lo ∘ f) g (ofLex x)

omit [LinearOrder Ω] in
@[simp] private theorem combine_lo (f : Ω → Ω) (g : Fin 4 → World Ω) (x : Ω) :
    combine f g (lo x) = lo (f x) := rfl
omit [LinearOrder Ω] in
@[simp] private theorem combine_hi (f : Ω → Ω) (g : Fin 4 → World Ω) (i : Fin 4) :
    combine f g (hi i) = g i := rfl

private theorem below_hi_zero {w : World Ω} (h : w < hi 0) :
    ∃ x, w = lo x := by
  rcases e : ofLex w with x | i
  · exact ⟨x,congrArg toLex e⟩
  · have eq : w = hi i := congrArg toLex e
    rw [eq] at h
    exact False.elim ((not_lt_of_ge (Fin.zero_le _)) ((hi_lt_hi i 0).mp h))

private theorem lift_lower {S : CleanRows.Sys Ω} {P : Reservoir S} {a b : Ω}
    (F : Finset (World Ω)) (small : ∀ z ∈ F, ∃ x, z = lo x)
    {h : Ω → Ω} (H : FiniteReflect (Triple S) a b (pull F) h) :
    FiniteReflect (Edge P) (lo a) (lo b) F (combine h hi) := by
  obtain ⟨hm,hf,hp,hk⟩ := H
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨x,rfl⟩ := small x hx
    obtain ⟨y,rfl⟩ := small y hy
    simp only [combine_lo]
    exact (lo_lt_lo ..).2 (hm x (mem_pull.2 hx) y (mem_pull.2 hy) ((lo_lt_lo ..).1 xy))
  · intro x hx xa
    obtain ⟨x,rfl⟩ := small x hx
    simp only [combine_lo]
    rw [hf x (mem_pull.2 hx) ((lo_lt_lo ..).1 xa)]
  · intro bF
    simp [hp (mem_pull.2 bF)]
  · intro x hx y hy z hz e
    cases e with
    | old act => simpa only [combine_lo] using
        (Edge.old (P := P) (hk _ (mem_pull.2 hx) _ (mem_pull.2 hy) _ (mem_pull.2 hz) act))
    | port act =>
      obtain ⟨z,hz'⟩ := small (hi 0) hz
      cases congrArg ofLex hz'
    | first =>
      obtain ⟨x,hx'⟩ := small (hi 0) hx
      cases congrArg ofLex hx'
    | second =>
      obtain ⟨x,hx'⟩ := small (hi 0) hx
      cases congrArg ofLex hx'

private abbrev midpoint (last : Bool) : Fin 4 := if last then 2 else 1
private abbrev endpoint (last : Bool) : Fin 4 := if last then 3 else 2

private def upperImage (last : Bool) (u v : Ω) (i : Fin 4) : World Ω :=
  if i = 0 then lo u else if i = 1 ∧ last = true then lo v else hi 0

private theorem upper_mono (last : Bool) {u v : Ω} (uv : u < v)
    {i j : Fin 4} (ij : i < j) (jt : j < endpoint last) :
    upperImage last u v i < upperImage last u v j := by
  cases last <;> fin_cases i <;> fin_cases j <;>
    simp_all [upperImage,endpoint]

private theorem lo_lt_upper (last : Bool) {x u v : Ω} (xu : x < u) (uv : u < v)
    (i : Fin 4) : lo x < upperImage last u v i := by
  have xv := xu.trans uv
  unfold upperImage
  split_ifs <;> first | exact (lo_lt_lo ..).2 xu | exact (lo_lt_lo ..).2 xv | exact lo_lt_hi .. 

private theorem upper_reflect {S : CleanRows.Sys Ω} (P : Reservoir S) (last : Bool)
    (F : Finset (World Ω)) (before : ∀ x ∈ F, x < hi (endpoint last)) :
    ∃ h, FiniteReflect (Edge P) (hi 0) (hi (midpoint last)) F h := by
  obtain ⟨u,v,lower,uv,new,old⟩ := P.sample (pull F)
  refine ⟨combine id (upperImage last u v),?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rcases ex : ofLex x with x₀ | i <;> rcases ey : ofLex y with y₀ | j
    · have ex' : x = lo x₀ := congrArg toLex ex
      have ey' : y = lo y₀ := congrArg toLex ey
      subst x; subst y
      simpa using xy
    · have ex' : x = lo x₀ := congrArg toLex ex
      have ey' : y = hi j := congrArg toLex ey
      subst x; subst y
      simpa using lo_lt_upper last (lower x₀ (mem_pull.2 hx)) uv j
    · have ex' : x = hi i := congrArg toLex ex
      have ey' : y = lo y₀ := congrArg toLex ey
      subst x; subst y
      exact False.elim (not_hi_lt_lo i y₀ xy)
    · have ex' : x = hi i := congrArg toLex ex
      have ey' : y = hi j := congrArg toLex ey
      subst x; subst y
      exact upper_mono last uv ((hi_lt_hi ..).1 xy) ((hi_lt_hi ..).1 (before _ hy))
  · intro x _ xa
    obtain ⟨_,rfl⟩ := below_hi_zero xa
    rfl
  · intro _
    cases last <;> rfl
  · intro x hx y hy z hz e
    cases e with
    | old act => simpa using (Edge.old (P := P) act)
    | port act =>
      simpa [upperImage] using (Edge.old (P := P) (old _ (mem_pull.2 hx) _ (mem_pull.2 hy) act))
    | first =>
      have gt := (hi_lt_hi ..).1 (before _ hz)
      cases last
      · exact (lt_irrefl _ gt).elim
      · simpa [upperImage,midpoint,endpoint] using (Edge.port (P := P) new)
    | second =>
      have gt := (hi_lt_hi ..).1 (before _ hz)
      cases last <;> exact (by decide : ¬ (3 : Fin 4) < endpoint _ ) gt |>.elim

theorem edge_reflect {S : CleanRows.Sys Ω} {P : Reservoir S} {a b c : World Ω}
    (A : Edge P a b c) (F : Finset (World Ω)) (before : ∀ x ∈ F, x < c) :
    ∃ h, FiniteReflect (Edge P) a b F h := by
  cases A with
  | old A =>
    have below : ∀ x ∈ pull F, x < _ := fun x hx =>
      (lo_lt_lo ..).1 (before (lo x) (mem_pull.1 hx))
    obtain ⟨h,H⟩ := lower_reflect S (P.ordered A).1 A (pull F) below
    refine ⟨combine h hi,lift_lower F (fun x hx => below_hi_zero ((before x hx).trans (lo_lt_hi ..))) H⟩
  | port A =>
    obtain ⟨h,H⟩ := P.reflect A (pull F)
    exact ⟨combine h hi,lift_lower F (fun x hx => below_hi_zero (before x hx)) H⟩
  | first => exact upper_reflect P false F before
  | second => exact upper_reflect P true F before

def enlargedAct {S : CleanRows.Sys Ω} (P : Reservoir S) (xs : List (World Ω)) (l : ℕ) : Prop :=
  ∃ x y z, xs = [x,y,z] ∧ l = 1 ∧ Edge P x y z

@[simp] theorem enlarged_triple {S : CleanRows.Sys Ω} (P : Reservoir S) (x y z : World Ω) :
    enlargedAct P [x,y,z] 1 ↔ Edge P x y z := by
  constructor
  · rintro ⟨a,b,c,eq,_,A⟩
    simp at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact A
  · exact fun e => ⟨x,y,z,rfl,rfl,e⟩

/-- Constructive extension from a single lower-world port. -/
noncomputable def enlarged {S : CleanRows.Sys Ω} (P : Reservoir S) : CleanRows.Sys (World Ω) where
  Act := enlargedAct P
  reflect := by
    intro xs c l A F before
    obtain ⟨a,b,t,e,rfl,act⟩ := A
    have ec : c = t := by simpa using congrArg List.getLast? e
    have ex : xs = [a,b] := by simpa using congrArg List.dropLast e
    subst c
    subst xs
    obtain ⟨h,hm,hf,hp,hk⟩ := edge_reflect act F before
    refine ⟨h,hm,?_,?_,?_⟩
    · intro x hx below
      exact hf x hx (below a (by simp))
    · intro i x y ex ey hy
      cases i with
      | zero =>
        have hx : a = x := Option.some.inj ex
        have hb : b = y := Option.some.inj ey
        subst x
        subst y
        exact hp hy
      | succ i => cases i <;> simp at ey
    · intro ys m fact ins
      obtain ⟨x,y,z,rfl,rfl,e⟩ := fact
      exact ⟨h x,h y,h z,rfl,rfl,hk x (ins x (by simp)) y (ins y (by simp)) z (ins z (by simp)) e⟩

/-- The explicit isolated upper diagram certifies the actual two-leaf tape. -/
theorem twoLeaf_of_reservoir {S : CleanRows.Sys Ω} (P : Reservoir S) :
    ∃ θ : ℕ → World Ω, CleanRows.Cert (enlarged P) twoLeaf θ := by
  classical
  obtain ⟨p,q,_,pq,_,_⟩ := P.sample ∅
  obtain ⟨r,t,qr,_,_,_⟩ := P.sample {q}
  have qr' := qr q (by simp)
  let chart : Fin 7 → World Ω := ![lo p,lo q,lo r,hi 0,hi 1,hi 2,hi 3]
  have inc : StrictMono chart := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact (lo_lt_lo ..).2 pq
    · exact (lo_lt_lo ..).2 qr'
    · exact lo_lt_hi ..
    · exact (hi_lt_hi ..).2 (by decide)
    · exact (hi_lt_hi ..).2 (by decide)
    · exact (hi_lt_hi ..).2 (by decide)
  let θ : ℕ → World Ω := fun n => if h : n < 7 then chart ⟨n,h⟩ else hi 3
  refine ⟨θ,⟨?_,?_⟩⟩
  · intro i j lt hj
    have hj' : j < 7 := Nat.lt_succ_of_le (by simpa [twoLeaf,base] using hj)
    have hi' := lt.trans hj'
    simpa [θ, hi', hj'] using inc (show (⟨i,hi'⟩ : Fin 7) < ⟨j,hj'⟩ from lt)
  · intro row hr
    simp only [twoLeaf, base, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [CleanRows.Holds,hd]
    · simp [CleanRows.Holds,hd]
    · simp [CleanRows.Holds,hd]
    · constructor
      · simp [hd]
      · intro a b c eq
        simp at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact (enlarged_triple P _ _ _).2 Edge.first
    · constructor
      · simp [hd]
      · intro a b c eq
        simp at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact (enlarged_triple P _ _ _).2 Edge.second

/-- The order on the explicit enlarged model is again well founded. -/
theorem world_wellFounded [WellFoundedLT Ω] :
    WellFounded ((· < ·) : World Ω → World Ω → Prop) :=
  Sum.lex_wf (wellFounded_lt (α := Ω)) (wellFounded_lt (α := Fin 4))

/-- This is exactly the ordinal-supply premise of the elementary-hull
proof on paper; no constructible membership embeddings are assumed. -/
theorem twoLeaf_of_canonical_supply_stepOne {κ : Ordinal.{0}}
    (supply : ∀ F : Finset (ForestHeight.Points κ),
      ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
        ∀ G : Finset (ForestHeight.Points κ),
          ∃ t, (∀ z ∈ G, z < t) ∧ RecursiveTriples.T u v t) :
    ∃ S : CleanRows.Sys (World (ForestHeight.Points κ)),
      (∀ xs l, S.Act xs l → l = 1) ∧ ∃ θ, CleanRows.Cert S twoLeaf θ := by
  let R : CleanRows.Sys (ForestHeight.Points κ) := RecursiveTriples.system
  let P : Reservoir R := Reservoir.of_cofinal R
    (by
      intro x y z f
      have fact := (RecursiveTriples.act_triple x y z).1 f
      have spec := (RecursiveTriples.unfold_T x y z).mp fact
      exact ⟨spec.1,spec.2.1⟩)
    (by
      intro x y z t f yt tz
      exact (RecursiveTriples.act_triple x y t).2
        (RecursiveTriples.top_down ((RecursiveTriples.act_triple x y z).1 f) yt tz))
    (by
      intro F
      obtain ⟨u,v,above,uv,more⟩ := supply F
      refine ⟨u,v,above,uv,?_⟩
      intro G
      obtain ⟨t,ht,f⟩ := more G
      exact ⟨t,ht,(RecursiveTriples.act_triple u v t).2 f⟩)
  exact ⟨enlarged P,fun _ _ ⟨_,_,_,_,h,_⟩ => h,twoLeaf_of_reservoir P⟩

theorem twoLeaf_of_canonical_supply {κ : Ordinal.{0}}
    (supply : ∀ F : Finset (ForestHeight.Points κ),
      ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
        ∀ G : Finset (ForestHeight.Points κ),
          ∃ t, (∀ z ∈ G, z < t) ∧ RecursiveTriples.T u v t) :
    ∃ S : CleanRows.Sys (World (ForestHeight.Points κ)),
      ∃ θ, CleanRows.Cert S twoLeaf θ := by
  obtain ⟨S,_,h⟩ := twoLeaf_of_canonical_supply_stepOne supply
  exact ⟨S,h⟩

end LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction.edge_reflect
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction.twoLeaf_of_reservoir

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction.world_wellFounded
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.PortConstruction.twoLeaf_of_canonical_supply
