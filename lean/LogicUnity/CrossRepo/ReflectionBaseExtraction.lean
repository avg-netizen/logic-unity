import LogicUnity.CrossRepo.ReflectionBaseConstruction

/-! Extract the marked lower world from a full base. Boundedness is
needed only for the ternary reflector (including old boundary ports),
not for the four-entry reflector that produces the next mark. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction

open BaseConstruction PortConstruction
open LogicUnity.TrackA.Raw

variable {Ω : Type*} [LinearOrder Ω]

def OrderedTriples (S : Sys Ω) : Prop :=
  ∀ {x y z}, BaseLadder.Triple S x y z → x < y ∧ y < z

def BoundedTriples (S : Sys Ω) : Prop :=
  ∀ {x y z}, BaseLadder.Triple S x y z →
    ∀ F : Finset Ω, (∀ t ∈ F, t < z) →
    ∃ h, (∀ t ∈ F, h t < z) ∧ FiniteReflect (BaseLadder.Triple S) x y F h

private abbrev Low (a : Ω) := Set.Iio a

private def lifted {a : Ω} (F : Finset (Low a)) : Finset Ω :=
  F.map ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_lifted {a : Ω} {F : Finset (Low a)} {x : Low a}
    (hx : x ∈ F) : x.val ∈ lifted F :=
  Finset.mem_map.mpr ⟨x,hx,rfl⟩

private theorem low_before {a z : Ω} {F : Finset (Low a)} (az : a ≤ z) :
    ∀ x ∈ lifted F, x < z := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact y.prop.trans_le az

private noncomputable def lowerMap {a : Ω} (d : Low a) (F : Finset (Low a)) (h : Ω → Ω)
    (inside : ∀ x ∈ F, h x.val < a) (x : Low a) : Low a := by
  classical
  exact if hx : x ∈ F then ⟨h x.val, inside x hx⟩ else d

private theorem lowerMap_val {a : Ω} (d : Low a) (F : Finset (Low a)) (h : Ω → Ω)
    (inside : ∀ x ∈ F, h x.val < a) {x : Low a} (hx : x ∈ F) :
    (lowerMap d F h inside x).val = h x.val := by
  simp [lowerMap, hx]

private inductive LowFact (S : Sys Ω) (a : Ω) : List (Low a) → ℕ → Prop
  | triple {x y z} : BaseLadder.Triple S x.val y.val z.val → LowFact S a [x,y,z] 1

private theorem low_fact_iff {a : Ω} {S : Sys Ω} {x y z : Low a} :
    LowFact S a [x,y,z] 1 ↔ BaseLadder.Triple S x.val y.val z.val := by
  constructor
  · intro f
    cases f with | triple f => exact f
  · exact LowFact.triple

private noncomputable def lowerSystem (S : Sys Ω) (bound : BoundedTriples S) (a : Ω) :
    CleanRows.Sys (Low a) where
  Act := LowFact S a
  reflect := by
    classical
    intro xs top l fact F below
    cases xs with
    | nil => cases fact
    | cons x xs =>
      cases xs with
      | nil => cases fact
      | cons y xs =>
        cases xs with
        | cons z zs =>
          cases zs <;> cases fact
        | nil =>
          cases fact with
          | triple act =>
            have before : ∀ t ∈ lifted F, t < top.val := by
              intro t ht
              obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ht
              exact below q hq
            obtain ⟨h,hb,hm,hf,hp,hk⟩ := bound act (lifted F) before
            have inside (u : Low a) (hu : u ∈ F) : h u.val < a :=
              (hb _ (mem_lifted hu)).trans top.prop
            let g := lowerMap top F h inside
            have eq (u : Low a) (hu : u ∈ F) : (g u).val = h u.val :=
              lowerMap_val top F h inside hu
            refine ⟨g,?_,?_,?_,?_⟩
            · intro u hu v hv uv
              change (g u).val < (g v).val
              rw [eq u hu,eq v hv]
              exact hm _ (mem_lifted hu) _ (mem_lifted hv) uv
            · intro u hu small
              apply Subtype.ext
              rw [eq u hu]
              exact hf _ (mem_lifted hu) (small _ (by simp))
            · intro i p q pi qi hq
              cases i with
              | zero =>
                simp at pi qi
                subst p q
                exact Subtype.ext ((eq y hq).trans (hp (mem_lifted hq)))
              | succ i =>
                have bad : ([x,y] : List (Low a))[i+1+1]? = none :=
                  List.getElem?_eq_none (by simp)
                rw [bad] at qi
                contradiction
            · intro ys m f ins
              cases f with
              | triple old =>
                simp only [List.map_cons,List.map_nil]
                apply LowFact.triple
                rename_i p q r
                rw [eq p (ins _ (by simp)),eq q (ins _ (by simp)),eq r (ins _ (by simp))]
                exact hk _ (mem_lifted (ins _ (by simp))) _ (mem_lifted (ins _ (by simp)))
                  _ (mem_lifted (ins _ (by simp))) old

private theorem trip_eq {S : Sys Ω} {bound : BoundedTriples S} {a : Ω} {x y z : Low a} :
    Triple (lowerSystem S bound a) x y z ↔ BaseLadder.Triple S x.val y.val z.val :=
  low_fact_iff

private theorem joint (S : Sys Ω) {a b c d : Ω}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (first : BaseLadder.Triple S a b c) (second : S.Fact [a,b,c,d] 1)
    (F : Finset (Low a)) :
    ∃ u : Low a, (∀ x ∈ F, x < u) ∧ BaseLadder.Triple S u.val a b ∧
      (∀ x ∈ F, ∀ y ∈ F, BaseLadder.Triple S x.val y.val a →
        BaseLadder.Triple S x.val y.val u.val) ∧
      (∀ x ∈ F, BaseLadder.Triple S x.val a b → BaseLadder.Triple S x.val u.val a) := by
  classical
  let G := insert a (insert b (insert c (lifted F)))
  have old (x : Low a) (hx : x ∈ F) : x.val ∈ G := by simp [G, mem_lifted hx]
  have ga : a ∈ G := by simp [G]
  have gb : b ∈ G := by simp [G]
  have gc : c ∈ G := by simp [G]
  obtain ⟨h,hm,hf,hp,hk⟩ := S.reflect [a,b,c] d 1 second G (by
    intro x hx
    simp only [G,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ab.trans (bc.trans cd)
    · exact bc.trans cd
    · exact cd
    · exact low_before (ab.trans (bc.trans cd)).le x hx)
  have pb : h b = a := hp 0 a b rfl rfl gb
  have pc : h c = b := hp 1 b c rfl rfl gc
  have fixed (x : Low a) (hx : x ∈ F) : h x.val = x.val :=
    hf _ (old x hx) (by simp; exact ⟨x.prop,x.prop.trans ab,x.prop.trans (ab.trans bc)⟩)
  have moved {x y z : Ω} (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G)
      (f : BaseLadder.Triple S x y z) : BaseLadder.Triple S (h x) (h y) (h z) :=
    hk [x,y,z] 1 f (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (fun t (ht : t = x ∨ t = y ∨ t = z) => by rcases ht with rfl | rfl | rfl <;> assumption))
  have low : h a < a := by simpa only [pb] using hm a ga b gb ab
  refine ⟨⟨h a,low⟩,?_,?_,?_,?_⟩
  · intro x hx
    change x.val < h a
    simpa only [fixed x hx] using hm _ (old x hx) a ga x.prop
  · simpa only [pb,pc] using moved ga gb gc first
  · intro x hx y hy e
    simpa only [fixed x hx,fixed y hy] using moved (old x hx) (old y hy) ga e
  · intro x hx e
    simpa only [fixed x hx,pb] using moved (old x hx) ga gb e

private theorem bounded_port {S : Sys Ω} (B : BoundedTriples S) {a : Ω} {x y : Low a}
    (P : BaseLadder.Triple S x.val y.val a) (F : Finset (Low a)) :
    ∃ g, FiniteReflect (Triple (lowerSystem S B a)) x y F g := by
  classical
  obtain ⟨h,hb,hm,hf,hp,hk⟩ := B P (lifted F) (low_before le_rfl)
  have inside (u : Low a) (hu : u ∈ F) : h u.val < a := hb _ (mem_lifted hu)
  let g := lowerMap x F h inside
  have eq (u : Low a) (hu : u ∈ F) : (g u).val = h u.val :=
    lowerMap_val x F h inside hu
  refine ⟨g,?_,?_,?_,?_⟩
  · intro p hp q hq pq
    change (g p).val < (g q).val
    rw [eq p hp,eq q hq]
    exact hm _ (mem_lifted hp) _ (mem_lifted hq) pq
  · intro p hp px
    exact Subtype.ext ((eq p hp).trans (hf _ (mem_lifted hp) px))
  · intro hy
    exact Subtype.ext ((eq y hy).trans (hp (mem_lifted hy)))
  · intro p hp q hq r hr f
    apply trip_eq.2
    rw [eq p hp,eq q hq,eq r hr]
    exact hk _ (mem_lifted hp) _ (mem_lifted hq) _ (mem_lifted hr) (trip_eq.1 f)

private noncomputable def extractedReservoir (S : Sys Ω) (O : OrderedTriples S)
    (B : BoundedTriples S) {a b c d : Ω} (ab : a < b) (bc : b < c) (cd : c < d)
    (first : BaseLadder.Triple S a b c) (second : S.Fact [a,b,c,d] 1) :
    Reservoir (lowerSystem S B a) where
  Port x y := BaseLadder.Triple S x.val y.val a
  ordered f := O (trip_eq.1 f)
  port_order p := (O p).1
  reflect p F := bounded_port B p F
  sample := by
    classical
    intro F
    obtain ⟨u,hu,mu,trip,_⟩ := joint S ab bc cd first second F
    obtain ⟨v,hv,_,_,port⟩ := joint S ab bc cd first second {u}
    exact ⟨u,v,hu,hv u (by simp),port u (by simp) mu,
      fun x hx y hy p => trip_eq.2 (trip x hx y hy p)⟩

/-- Necessity for bounded systems, complementing `base_cert`.
The ports and marks are the facts in the original two boundary cuts,
not auxiliary witnesses chosen separately for each finite demand. -/
noncomputable def extractedMiddle (S : Sys Ω) (O : OrderedTriples S)
    (B : BoundedTriples S) {a b c d : Ω} (ab : a < b) (bc : b < c) (cd : c < d)
    (first : BaseLadder.Triple S a b c) (second : S.Fact [a,b,c,d] 1) :
    MiddleSupply (extractedReservoir S O B ab bc cd first second) where
  Mid u := BaseLadder.Triple S u.val a b
  sample F := by
    obtain ⟨u,hu,mu,t,p⟩ := joint S ab bc cd first second F
    exact ⟨u,hu,mu,fun x hx y hy f => trip_eq.2 (t x hx y hy f),p⟩
  cut := by
    classical
    intro u mu F
    let G := insert a (lifted F)
    have ga : a ∈ G := by simp [G]
    have incl (x : Low a) (hx : x ∈ F) : x.val ∈ G := by simp [G,mem_lifted hx]
    obtain ⟨h,_,hm,hf,hp,hk⟩ := B mu G (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ab
      · exact low_before ab.le q hq)
    have pin : h a = u.val := hp ga
    have under (x : Low a) (hx : x ∈ F) : h x.val < u.val := by
      simpa only [pin] using hm x.val (incl x hx) a ga x.prop
    have inside (x : Low a) (hx : x ∈ F) : h x.val < a := (under x hx).trans u.prop
    let g := lowerMap u F h inside
    have eq (x : Low a) (hx : x ∈ F) : (g x).val = h x.val :=
      lowerMap_val u F h inside hx
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro x hx
      change (g x).val < u.val
      rw [eq x hx]
      exact under x hx
    · intro x hx y hy xy
      change (g x).val < (g y).val
      rw [eq x hx,eq y hy]
      exact hm _ (incl x hx) _ (incl y hy) xy
    · intro x hx xu
      exact Subtype.ext ((eq x hx).trans (hf _ (incl x hx) xu))
    · intro x hx y hy z hz f
      apply trip_eq.2
      rw [eq x hx,eq y hy,eq z hz]
      exact hk _ (incl x hx) _ (incl y hy) _ (incl z hz) (trip_eq.1 f)
    · intro x hx y hy f
      apply trip_eq.2
      rw [eq x hx,eq y hy,← pin]
      exact hk _ (incl x hx) _ (incl y hy) _ ga f

end LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction.extractedMiddle
