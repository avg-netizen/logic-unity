import LogicUnity.CrossRepo.TriplesNextMiddle
import LogicUnity.CrossRepo.TriplesGlobalBarriers
import LogicUnity.CrossRepo.TriplesTwoRoofsZfc
import LogicUnity.CrossRepo.TriplesTttfAndOmission

/-! One threshold decides which earlier starts reach a roof. This gives a disjunctive law of the canonical triple, and two
occurring seven-point tables whose intersection does not occur. Lean by Astra (6.3 high), 2026-12-17. -/
namespace LogicUnity.CrossRepo.TriplesRoofCut
open ReflectionCertificates.RecursiveTriples TriplesGlobalBarriers
open TriplesNextMiddle TriplesTwoRoofsZfc TriplesTttfAndOmission

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {x y a b t d u : Ω}

/-- The entire cut below b at a separates the two protected starts.
The separating point can depend on the finite test. -/
theorem separate (row : T a b d) (td : t < d) (ya : y < a) (xa : x < a)
    (pos : T y b t) (neg : ¬ T x b t) :
    ∃ v, a < v ∧ v < b ∧ T y a v ∧ ¬ T x a v := by
  classical
  obtain ⟨ab, bd, r⟩ := (unfold_T ..).mp row
  obtain ⟨_, bt, _⟩ := (unfold_T ..).mp pos
  by_contra none
  apply neg
  refine (unfold_T ..).mpr ⟨xa.trans ab, bt, fun F low => ?_⟩
  let G := insert y (insert b (insert t F))
  have iy : y ∈ G := by simp [G]
  have ib : b ∈ G := by simp [G]
  have it : t ∈ G := by simp [G]
  have sub (z) (hz : z ∈ F) : z ∈ G := by simp [G,hz]
  obtain ⟨h,m,f,p,bdh,k⟩ := r G (by
    intro z hz
    simp only [G,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|hz
    exacts [ya.trans (ab.trans bd),bd,td,(low z hz).trans td])
  have hy := (k y iy b ib t it ⟨td,pos⟩).2
  rw [f y iy ya,p ib] at hy
  have hx : T x a (h t) := by
    by_contra no
    exact none ⟨_, ((unfold_T ..).mp hy).2.1, bdh t it, hy, no⟩
  have lt (z) (hz : z ∈ F) := m z (sub z hz) t it (low z hz)
  have im (z) (hz : z ∈ F) := Finset.mem_image_of_mem h hz
  obtain ⟨g,gm,gf,gp,gb,gk⟩ := ((unfold_T ..).mp hx).2.2 (F.image h) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact lt w hw)
  refine ⟨g ∘ h,?_,?_,?_,?_,?_⟩
  · exact fun i hi j hj ij => gm _ (im _ hi) _ (im _ hj) (m _ (sub _ hi) _ (sub _ hj) ij)
  · intro z hz zx
    have eq := f z (sub z hz) (zx.trans xa)
    simpa only [Function.comp_apply,eq] using gf _ (im z hz) (by rwa [eq] : h z < x)
  · intro hb
    have mem := im b hb
    rw [p ib] at mem
    simpa only [Function.comp_apply,p ib] using gp mem
  · exact fun z hz => (gb _ (im z hz)).trans ab
  · intro i hi j hj z hz old
    have one := (k _ (sub _ hi) _ (sub _ hj) _ (sub _ hz) ⟨old.1.trans td,old.2⟩).2
    exact ⟨((gb _ (im z hz)).trans ab).trans bt,
      (gk _ (im _ hi) _ (im _ hj) _ (im _ hz) ⟨lt z hz,one⟩).2⟩

theorem upper (row : T a b d) (td : t < d) (ya : y < a) (xa : x < a)
    (pos : T y b t) (dom : ∀ v, a < v → v < b → T y a v → T x a v) : T x b t := by
  by_contra neg
  obtain ⟨v,av,vb,h,n⟩ := separate row td ya xa pos neg
  exact n (dom v av vb h)

/-- A finite disjunctive law, with no quantification over auxiliary points. -/
theorem either_roof (row : T a b d) (td : t < d) (ya : y < a)
    (pos : T y b t) (left : T x a u) : T y a u ∨ T x b t := by
  obtain ⟨xa,au,_⟩ := (unfold_T ..).mp left
  by_cases h : T y a u
  · exact .inl h
  refine .inr (upper row td ya xa pos fun v av _ hv => ?_)
  rcases lt_trichotomy v u with vu | rfl | uv
  · exact top_down left av vu
  · exact left
  · exact (h (top_down hv au uv)).elim

private theorem next_of_lt (h : a < b) : ∃ z, a ⋖ z ∧ z ≤ b := by
  obtain ⟨z,az,m⟩ := wellFounded_lt.has_min {w | a < w} ⟨b,h⟩
  exact ⟨z,⟨az, fun w aw wz => m w aw wz⟩,not_lt.mp (m b h)⟩

private theorem shorten (h : T x a b) (au : a < u) (ub : u ≤ b) : T x a u := by
  rcases ub.eq_or_lt with rfl|l
  · exact h
  · exact top_down h au l

private theorem down_next (h : T x a b) (au : a ⋖ u) : T x a u :=
  shorten h au.lt (au.ge_of_gt ((unfold_T ..).mp h).2.1)

private def table (v : Fin 7 → Ω) (i j k : Fin 7) := T (v i) (v j) (v k)

omit [WellFoundedLT Ω] in
private theorem inc7 {z : Ω} (yx : y < x) (xa : x < a) (au : a < u)
    (ub : u < b) (bt : b < t) (tz : t < z) :
    StrictMono ![y,x,a,u,b,t,z] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exacts [yx,xa,au,ub,bt,tz]

private theorem between_starts {p v : Ω} (h : T x a u) (au : a ⋖ u)
    (wide : T x b t) (bv : b < v) (vt : v < t) (px : p < x) :
    ∃ z, p < z ∧ z < x ∧ T z a u := by
  obtain ⟨z,w,pz,zx,xw,_,zw⟩ :=
    cofinal_mid_of_two_roofs (top_down wide bv vt) wide vt p px
  obtain ⟨q,xq,_⟩ := next_of_lt xw
  exact ⟨z,pz,zx,next_trans xq au (down_next zw xq) h⟩

/-- A single finite clique suffices to refute closure of actual tables under intersection. -/
theorem not_intersection_aux {p q r s : Ω} (pq : p < q) (qa : q < a)
    (ar : a < r) (ru : r < u) (ub : u < b) (bs : b < s) (st : s < t)
    (td : t < d) (pa : T p a u) (hq : T q a u) (pb : T p b t) (row : T a b d) :
    ¬ IntersectionClosed Ω 7 := by
  classical
  obtain ⟨i,ai,ir⟩ := next_of_lt ar
  obtain ⟨j,bj,js⟩ := next_of_lt bs
  have iu := ir.trans_lt ru
  have jt := js.trans_lt st
  have pi' := down_next pa ai
  have qi := down_next hq ai
  obtain ⟨y,hy,my⟩ := wellFounded_lt.has_min {z | T z a i} ⟨p,pi'⟩
  change T y a i at hy
  have yq : y < q := (not_lt.mp (my p pi')).trans_lt pq
  have yj := next_trans ai bj hy (down_next row bj)
  have ny : ¬ T y a u := by
    intro wide
    obtain ⟨z,zy⟩ := TriplesLimitRoof.below_start hy
    obtain ⟨w,_,wy,hw⟩ := between_starts hy ai wide ai.lt iu zy
    exact my w hw wy
  obtain ⟨x,⟨px,hx⟩,mx⟩ := wellFounded_lt.has_min {z | p < z ∧ T z a i} ⟨q,pq,qi⟩
  have xa : x < a := (not_lt.mp (mx q ⟨pq,qi⟩)).trans_lt qa
  have nx : ¬ T x b t := by
    intro wide
    obtain ⟨w,pw,wx,hw⟩ := between_starts hx ai wide bs st px
    exact mx w ⟨pw,hw⟩ wx
  let A : Fin 7 → Ω := ![y,q,a,u,b,j,d]
  let B : Fin 7 → Ω := ![p,x,a,i,b,t,d]
  have ha : Occurs Ω 7 (table A) :=
    ⟨A,inc7 yq qa (ar.trans ru) ub bj.lt (jt.trans td),fun _ _ _ => Iff.rfl⟩
  have hb : Occurs Ω 7 (table B) :=
    ⟨B,inc7 px xa ai.lt (iu.trans ub) (bs.trans st) td,fun _ _ _ => Iff.rfl⟩
  intro closed
  obtain ⟨v,inc,eq⟩ := closed _ _ ha hb
  have l := (eq 1 2 3).mp ⟨hq,hx⟩
  have m := (eq 0 4 5).mp ⟨yj,pb⟩
  have n := (eq 2 4 6).mp ⟨row,row⟩
  rcases either_roof n (inc (by decide : (5 : Fin 7) < 6))
      (inc (by decide : (0 : Fin 7) < 2)) m l with h|h
  · exact ny ((eq 0 2 3).mpr h).1
  · exact nx ((eq 1 4 5).mpr h).2

theorem not_intersection (X : Fin 9 → Ω) (inc : StrictMono X)
    (windows : ∀ i : ℕ, (h : i + 2 < 9) →
      T (X ⟨i, by omega⟩) (X ⟨i + 1, by omega⟩) (X ⟨i + 2, h⟩)) :
    ¬ IntersectionClosed Ω 7 := by
  have c := consec_finite_is_clique X inc windows
  apply not_intersection_aux (p := X 0) (q := X 1) (a := X 2) (r := X 3) (u := X 4)
    (b := X 5) (s := X 6) (t := X 7) (d := X 8)
  all_goals first | exact inc (by decide) | exact c _ _ _ (by decide) (by decide)

end LogicUnity.CrossRepo.TriplesRoofCut
#print axioms LogicUnity.CrossRepo.TriplesRoofCut.upper
#print axioms LogicUnity.CrossRepo.TriplesRoofCut.either_roof
#print axioms LogicUnity.CrossRepo.TriplesRoofCut.not_intersection

namespace LogicUnity.CrossRepo.TriplesRoofCut
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {a b t d : Ω}

/-- A uniform strict image bound on the individual responses below t. -/
def Bound (a b t u : Ω) : Prop :=
  a < u ∧ u ≤ b ∧ ∀ F : Finset Ω, (∀ z ∈ F, z < t) →
    ∃ h : Ω → Ω,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧ (b ∈ F → h b = a) ∧
      (∀ x ∈ F, h x < u) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z)

/-- The least uniform image bound reads off the entire column at an interior roof. -/
theorem threshold (row : T a b d) (bt : b < t) (td : t < d) :
    ∃ u, Bound a b t u ∧ (∀ w, Bound a b t w → u ≤ w) ∧
      ∀ x < a, T x b t ↔ T x a u := by
  classical
  obtain ⟨ab,bd,r⟩ := (unfold_T ..).mp row
  have base : Bound a b t b := by
    refine ⟨ab,le_rfl,fun F low => ?_⟩
    obtain ⟨h,m,f,p,l,k⟩ := r F (fun z hz => (low z hz).trans td)
    exact ⟨h,m,f,p,l,fun x hx y hy z hz old =>
      (k _ hx _ hy _ hz ⟨(low z hz).trans td,old⟩).2⟩
  obtain ⟨u,hu,minu⟩ := wellFounded_lt.has_min {w | Bound a b t w} ⟨b,base⟩
  change Bound a b t u at hu
  refine ⟨u,hu,fun w hw => not_lt.mp (minu w hw),fun x xa => ⟨?_,?_⟩⟩
  · intro xt
    by_contra no
    apply no
    refine top_cofinal xa hu.1 (fun q qu => ?_)
    by_contra noPoint
    have challenge (F : Finset Ω) (low : ∀ z ∈ F, z < t) :
        ∃ h : Ω → Ω,
          (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
          (∀ x ∈ F, x < a → h x = x) ∧ (b ∈ F → h b = a) ∧
          (∀ x ∈ F, h x < q) ∧
          ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z) := by
      let G := insert x (insert b (insert t F))
      have ix : x ∈ G := by simp [G]
      have ib : b ∈ G := by simp [G]
      have it : t ∈ G := by simp [G]
      have sub (z) (hz : z ∈ F) : z ∈ G := by simp [G,hz]
      obtain ⟨h,m,f,p,_,k⟩ := r G (by
        intro z hz
        simp only [G,Finset.mem_insert] at hz
        rcases hz with rfl|rfl|rfl|hz
        exacts [xa.trans (ab.trans bd),bd,td,(low z hz).trans td])
      have ht := (k _ ix _ ib _ it ⟨td,xt⟩).2
      rw [f x ix xa,p ib] at ht
      have tu : h t < u := by
        rcases lt_trichotomy (h t) u with l|eq|l
        · exact l
        · exact (no (eq ▸ ht)).elim
        · exact (no (top_down ht hu.1 l)).elim
      have tq : h t ≤ q := not_lt.mp fun l => noPoint ⟨_,l,tu,ht⟩
      exact ⟨h,fun i hi j hj => m _ (sub _ hi) _ (sub _ hj),fun i hi => f _ (sub _ hi),
        fun _ => p ib,fun i hi => (m _ (sub _ hi) _ it (low i hi)).trans_le tq,
        fun i hi j hj z hz old =>
          (k _ (sub _ hi) _ (sub _ hj) _ (sub _ hz) ⟨(low z hz).trans td,old⟩).2⟩
    obtain ⟨h,_,_,p,l,_⟩ := challenge {b} (by simpa using bt)
    have aq : a < q := (p (by simp)).symm.trans_lt (l b (by simp))
    exact minu q ⟨aq,qu.le.trans hu.2.1,challenge⟩ qu
  · intro xu
    refine (unfold_T ..).mpr ⟨xa.trans ab,bt,fun F low => ?_⟩
    obtain ⟨h,m,f,p,l,k⟩ := hu.2.2 F low
    have im (z) (hz : z ∈ F) := Finset.mem_image_of_mem h hz
    obtain ⟨g,gm,gf,gp,gb,gk⟩ := ((unfold_T ..).mp xu).2.2 (F.image h) (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact l w hw)
    refine ⟨g ∘ h,?_,?_,?_,?_,?_⟩
    · exact fun i hi j hj ij => gm _ (im _ hi) _ (im _ hj) (m _ hi _ hj ij)
    · intro z hz zx
      have eq := f z hz (zx.trans xa)
      simpa only [Function.comp_apply,eq] using gf _ (im z hz) (by rwa [eq] : h z < x)
    · intro hb
      have mem := im b hb
      rw [p hb] at mem
      simpa only [Function.comp_apply,p hb] using gp mem
    · exact fun z hz => (gb _ (im z hz)).trans ab
    · intro i hi j hj z hz old
      exact ⟨((gb _ (im z hz)).trans ab).trans bt,
        (gk _ (im _ hi) _ (im _ hj) _ (im _ hz) ⟨l z hz,k _ hi _ hj _ hz old.2⟩).2⟩

end LogicUnity.CrossRepo.TriplesRoofCut
#print axioms LogicUnity.CrossRepo.TriplesRoofCut.threshold

namespace LogicUnity.CrossRepo.TriplesRoofCut
open LogicUnity.CrossRepo.TriplesGlobalBarriers
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **No intersection-closed condition recognizes the tables on seven points.**  This covers every
set of laws of the form "these triples imply that triple", finite or not. -/
theorem not_recognized (X : Fin 9 → Ω) (inc : StrictMono X)
    (windows : ∀ i : ℕ, (h : i + 2 < 9) →
      T (X ⟨i, by omega⟩) (X ⟨i + 1, by omega⟩) (X ⟨i + 2, h⟩))
    (C : (Fin 7 → Fin 7 → Fin 7 → Prop) → Prop)
    (inter : ∀ R S, C R → C S → C (fun i j k => R i j k ∧ S i j k)) :
    ¬ ∀ R, Occurs Ω 7 R ↔ C R := fun h =>
  not_intersection X inc windows fun R S hR hS => (h _).mpr (inter R S ((h R).mp hR) ((h S).mp hS))
end LogicUnity.CrossRepo.TriplesRoofCut
#print axioms LogicUnity.CrossRepo.TriplesRoofCut.not_recognized
