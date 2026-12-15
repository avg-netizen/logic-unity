import LogicUnity.CrossRepo.ReflectionForestWQO
import LogicUnity.CrossRepo.ReflectionSignedForestComplete

/-! WQO for actual finite native induced diagrams in the two-scale
cutoff: from actual charts to signed forests and back to row covers. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeTwoScaleWQO

open TwoScaleCore TwoScaleExact TwoScaleAllocator TwoScaleInitial LeastSignedSupport
open ForestFootprint ForestEmbedding ForestWQO
open SignedForestCheck SignedForestSolver SignedForestComplete
abbrev O := Ordinal.{0}

def Cover {n m : ℕ} (A : Chart n) (B : Chart m) : Prop :=
  ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ (xs : List (Fin n)) (l : ℕ),
    Fact (xs.map A.points) l ↔ Fact ((xs.map f).map B.points) l

theorem cover_trans {n m k : ℕ} {A : Chart n} {B : Chart m} {C : Chart k}
    (ab : Cover A B) (bc : Cover B C) : Cover A C := by
  obtain ⟨f,fmono,frows⟩ := ab
  obtain ⟨g,gmono,grows⟩ := bc
  refine ⟨g ∘ f,gmono.comp fmono,fun xs l => ?_⟩
  simpa only [List.map_map] using (frows xs l).trans (grows (xs.map f) l)

theorem forced_transport {n m : ℕ} {A : Set (Fin n × Fin n)} {B : Set (Fin m × Fin m)}
    (f : Fin n → Fin m) (mono : StrictMono f)
    (edge : ∀ a c, (a,c)∈A ↔ (f a,f c)∈B) (xs : List (Fin n)) (l : ℕ) :
    Forced A xs l ↔ Forced B (xs.map f) l := by
  have inc : (xs.map f).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) :=
    List.pairwise_map.trans ⟨fun h => h.imp mono.lt_iff_lt.mp,fun h => h.imp (fun e => mono e)⟩
  simp only [Forced,inc,List.length_map,List.head?_map,List.getLast?_map]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨a,c,ha,hc,p⟩
    exact ⟨f a,f c,by rw [ha]; rfl,by rw [hc]; rfl,(edge a c).mp p⟩
  · rintro ⟨a,c,ha,hc,p⟩
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨x,y,hx,hy,(edge x y).mpr p⟩

theorem plan_cover {p q : List Block} (embed : Embed (shape p) (shape q)) :
    Cover (actual (start_valid p)) (actual (start_valid q)) := by
  let A := start p
  let B := start q
  have hA := (start_matches p).length
  have hB := (start_matches q).length
  let f (i : Fin A.pts.length) : Fin B.pts.length :=
    ⟨embed.fn i.val,hB.symm ▸ embed.bound i.val (hA ▸ i.prop)⟩
  have mono : StrictMono f := fun i j ij => embed.mono i.val j.val ij (hA ▸ j.prop)
  have ia : Function.Injective A.pts.get := fun i j e =>
    (actual (start_valid p)).inc.injective (congrArg LeastFiniteCoords.ordinal e)
  have ib : Function.Injective B.pts.get := fun i j e =>
    (actual (start_valid q)).inc.injective (congrArg LeastFiniteCoords.ordinal e)
  have edge (i j : Fin A.pts.length) : (i,j)∈req A ↔ (f i,f j)∈req B :=
    (matches_indices (start_matches p) ia i j).trans
      ((embed.edge i.val (hA ▸ i.prop) j.val (hA ▸ j.prop)).trans
        (matches_indices (start_matches q) ib (f i) (f j)).symm)
  refine ⟨f,mono,fun xs l => ?_⟩
  exact (start_signed p xs l).trans ((forced_transport f mono edge xs l).trans (start_signed q _ l).symm)

theorem solution_cover {n m : ℕ} (A : Solution n) (B : Solution m)
    (embed : Embed (shape A.plan) (shape B.plan)) :
    Cover (Solution.chart A) (Solution.chart B) := by
  rcases A with ⟨p,wa⟩
  rcases B with ⟨q,wb⟩
  subst n m
  exact plan_cover embed

private theorem middle {n : ℕ} {xs : List (Fin n)} {a c : Fin n}
    (inc : xs.Pairwise (· < ·)) (len : 3 ≤ xs.length)
    (ha : xs.head?=some a) (hc : xs.getLast?=some c) :
    ∃ b, a < b ∧ b < c := by
  have h1 : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have h2 : xs[xs.length-1]?=some c := by rwa [←List.getLast?_eq_getElem?]
  have eq1 : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp h1).2
  have eq2 : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp h2).2
  refine ⟨xs[1]'(by omega),?_,?_⟩
  · rw [←eq1]
    exact List.pairwise_iff_getElem.mp inc 0 1 (by omega) (by omega) (by omega)
  · rw [←eq2]
    exact List.pairwise_iff_getElem.mp inc 1 (xs.length-1) (by omega) (by omega) (by omega)

theorem end_iff_triple {n : ℕ} (C : Chart n) {a b c : Fin n} (ab : a < b) (bc : b < c) :
    Ends (C.points a) (C.points c) ↔ Fact ([a,b,c].map C.points) 2 := by
  rw [exact_two_scale _ (C.cap c) _ _ rfl]
  simp only [Layout,List.map_cons,List.map_nil,List.head?_cons,Option.some.injEq]
  constructor
  · intro h
    exact ⟨by simp [C.inc ab,C.inc bc,C.inc (ab.trans bc)],rfl,by decide,_,rfl,h⟩
  · rintro ⟨_,_,_,_,rfl,h⟩
    exact h

theorem rows_from_triples {n : ℕ} (A B : Chart n)
    (triples : ∀ a b c : Fin n, a < b → b < c →
      (Fact ([a,b,c].map A.points) 2 ↔ Fact ([a,b,c].map B.points) 2)) :
    ∀ (xs : List (Fin n)) (l : ℕ), Fact (xs.map A.points) l ↔ Fact (xs.map B.points) l := by
  have one {X Y : Chart n}
      (trip : ∀ a b c : Fin n, a < b → b < c →
        Fact ([a,b,c].map X.points) 2 → Fact ([a,b,c].map Y.points) 2)
      (xs : List (Fin n)) (l : ℕ)
      (f : Fact (xs.map X.points) l) : Fact (xs.map Y.points) l := by
    cases xs with
    | nil => simp [Fact] at f
    | cons a as =>
      let xs := a::as
      have ha : xs.head?=some a := rfl
      obtain ⟨c,hc⟩ : ∃ c, xs.getLast?=some c :=
        Option.isSome_iff_exists.mp (by simp [xs])
      have xl : (xs.map X.points).getLast?=some (X.points c) := by rw [List.getLast?_map,hc]; rfl
      have yl : (xs.map Y.points).getLast?=some (Y.points c) := by rw [List.getLast?_map,hc]; rfl
      obtain ⟨inc,len,step,u,hu,endp⟩ := (exact_two_scale _ (X.cap c) _ _ xl).mp f
      have au : X.points a=u := by simpa [xs] using hu
      rw [←au] at endp
      have inc' := (List.pairwise_map.mp inc).imp X.inc.lt_iff_lt.mp
      have len' : xs.length=l+1 := by simpa only [List.length_map] using len
      obtain ⟨b,ab,bc⟩ := middle inc' (by omega) ha hc
      have got := trip a b c ab bc ((end_iff_triple X ab bc).mp endp)
      exact (exact_two_scale _ (Y.cap c) _ _ yl).mpr
        ⟨List.pairwise_map.mpr (inc'.imp (fun h => Y.inc h)),by simpa using len',step,
          Y.points a,rfl,(end_iff_triple Y ab bc).mpr got⟩
  intro xs l
  exact ⟨one (fun a b c ab bc => (triples a b c ab bc).mp) xs l,
    one (fun a b c ab bc => (triples a b c ab bc).mpr) xs l⟩

noncomputable def allTriples {n : ℕ} (C : Chart n) : List (Literal n) := by
  classical
  exact (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).map fun c => ⟨[a,b,c],2,decide (Fact ([a,b,c].map C.points) 2)⟩

theorem triples_satisfies {n : ℕ} (C : Chart n) : Satisfies C.points (allTriples C) := by
  classical
  intro lit lm
  unfold allTriples at lm
  obtain ⟨a,_,bm⟩ := List.mem_flatMap.mp lm
  obtain ⟨b,_,cm⟩ := List.mem_flatMap.mp bm
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp cm
  change Fact ([a,b,c].map C.points) 2 ↔ decide (Fact ([a,b,c].map C.points) 2)=true
  simp

theorem triples_complete {n : ℕ} (A B : Chart n) (sat : Satisfies B.points (allTriples A)) :
    Cover A B ∧ Cover B A := by
  classical
  have h (a b c : Fin n) :
      Fact ([a,b,c].map A.points) 2 ↔ Fact ([a,b,c].map B.points) 2 := by
    let row : Literal n := ⟨[a,b,c],2,decide (Fact ([a,b,c].map A.points) 2)⟩
    have mem : row∈allTriples A := List.mem_flatMap.mpr
      ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
        ⟨b,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩⟩
    have ok := sat row mem
    change Fact ([a,b,c].map B.points) 2 ↔ decide (Fact ([a,b,c].map A.points) 2)=true at ok
    rw [decide_eq_true_eq] at ok
    exact ok.symm
  have all := rows_from_triples A B (fun a b c _ _ => h a b c)
  exact ⟨⟨id,strictMono_id,by simpa using all⟩,⟨id,strictMono_id,by simpa using fun xs l => (all xs l).symm⟩⟩

noncomputable def normalize {n : ℕ} (C : Chart n) : Solution n :=
  Classical.choose (solve_some_of_real C (triples_satisfies C))

theorem normalize_equiv {n : ℕ} (C : Chart n) :
    Cover C (Solution.chart (normalize C)) ∧ Cover (Solution.chart (normalize C)) C :=
  triples_complete _ _ ((solve_sound_and_least
    (Classical.choose_spec (solve_some_of_real C (triples_satisfies C)))).1)

structure FiniteChart where
  size : ℕ
  chart : Chart size

def NativeCover (X Y : FiniteChart) : Prop := Cover X.chart Y.chart

/-- Exact signed induced covering is a WQO on the actual finite
native diagrams of the full two-scale region. -/
theorem native_wqo : WellQuasiOrdered NativeCover := by
  intro f
  let s (k : ℕ) := normalize (f k).chart
  obtain ⟨i,j,ij,word⟩ := forests_wqo (fun k => (s k).plan)
  obtain ⟨embed⟩ := forests_embed word
  exact ⟨i,j,ij,cover_trans (normalize_equiv _).1
    (cover_trans (solution_cover (s i) (s j) embed) (normalize_equiv _).2)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeTwoScaleWQO

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeTwoScaleWQO.native_wqo
