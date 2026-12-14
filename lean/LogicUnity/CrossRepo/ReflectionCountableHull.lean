import LogicUnity.CrossRepo.ReflectionInterpolation
import Mathlib.Data.Set.Countable

/-! A countable seed of a full reflection system lies in a countable
subsystem. Closure adds finitely many actual reflector values per
request and one singleton interpolation witness, not the full images
of the ambient choice functions. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion.CountableHull

open ReflectionCertificates
open LogicUnity.TrackA.Raw RawBLPWellFormed

variable {Ω : Type*}

abbrev Request (α : Type*) := List α × List α × α × α × ℕ

def Request.map {α β : Type*} (f : α → β) (w : Request α) : Request β :=
  (w.1.map f, w.2.1.map f, f w.2.2.1, f w.2.2.2.1, w.2.2.2.2)

def Request.points (w : Request Ω) : List Ω :=
  w.1 ++ w.2.1 ++ [w.2.2.1, w.2.2.2.1]

noncomputable def addStage (reply : Request Ω → List Ω) (A : Set Ω) : Set Ω :=
  A ∪ ⋃ w : Request A, {y | y ∈ reply (Request.map Subtype.val w)}

theorem addStage_countable (reply : Request Ω → List Ω) {A : Set Ω} (hc : A.Countable) :
    (addStage reply A).Countable := by
  letI : Countable A := hc.to_subtype
  exact hc.union (Set.countable_iUnion fun w => (reply (Request.map Subtype.val w)).finite_toSet.countable)

theorem addStage_mono (reply : Request Ω → List Ω) :
    Monotone (addStage reply) := by
  intro A B h z hz
  rcases hz with hA | he
  · exact Or.inl (h hA)
  · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp he
    refine Or.inr (Set.mem_iUnion.mpr ⟨Request.map (Set.inclusion h) w, ?_⟩)
    simpa [Request.map, List.map_map, Function.comp_def] using hw

noncomputable def stages (reply : Request Ω → List Ω) (A : Set Ω) : ℕ → Set Ω
  | 0 => A
  | n+1 => addStage reply (stages reply A n)

theorem stages_mono (reply : Request Ω → List Ω) (A : Set Ω) :
    Monotone (stages reply A) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

noncomputable def hull (reply : Request Ω → List Ω) (A : Set Ω) : Set Ω :=
  ⋃ n, stages reply A n

theorem subset_hull (reply : Request Ω → List Ω) (A : Set Ω) : A ⊆ hull reply A :=
  fun _ h => Set.mem_iUnion.mpr ⟨0, h⟩

theorem hull_countable (reply : Request Ω → List Ω) {A : Set Ω} (hc : A.Countable) :
    (hull reply A).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hc
  | succ n ih => exact addStage_countable reply ih

theorem finite_capture {X : ℕ → Set Ω} (mono : Monotone X) (F : Finset Ω)
    (h : ∀ y ∈ F, y ∈ ⋃ k, X k) : ∃ k, ∀ y ∈ F, y ∈ X k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F _ ih =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h a (Finset.mem_insert_self _ _))
    obtain ⟨j, hj⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨max i j, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mono (le_max_left ..) hi
    · exact mono (le_max_right ..) (hj y hy)

theorem hull_closed (reply : Request Ω → List Ω) (A : Set Ω)
    (w : Request Ω) (h : ∀ y ∈ w.points, y ∈ hull reply A) :
    ∀ z ∈ reply w, z ∈ hull reply A := by
  classical
  obtain ⟨k,hk⟩ := finite_capture (stages_mono reply A) w.points.toFinset
    (fun x hx => h x (List.mem_toFinset.mp hx))
  let B := stages reply A k
  obtain ⟨xs,ys,a,b,l⟩ := w
  have xsB : ∀ x ∈ xs, x ∈ B := fun x hx => hk x (by simp [Request.points,hx])
  have ysB : ∀ y ∈ ys, y ∈ B := fun y hy => hk y (by simp [Request.points,hy])
  have aB : a ∈ B := hk a (by simp [Request.points])
  have bB : b ∈ B := hk b (by simp [Request.points])
  let r : Request B := (xs.attachWith _ xsB, ys.attachWith _ ysB, ⟨a,aB⟩, ⟨b,bB⟩, l)
  have er : Request.map Subtype.val r = (xs,ys,a,b,l) := by
    simp [Request.map,r]
  intro z hz
  apply Set.mem_iUnion.mpr
  refine ⟨k+1, Or.inr (Set.mem_iUnion.mpr ⟨r, ?_⟩)⟩
  change z ∈ reply (Request.map Subtype.val r)
  rwa [er]


variable [LinearOrder Ω]

private def Reflects (S : Sys Ω) (xs : List Ω) (l : ℕ) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
  (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
  (∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ F → h b = a) ∧
  (∀ ys m, S.Fact ys m → (∀ y ∈ ys, y ∈ F) → S.Fact (ys.map h) m)

private def ReflectInput (S : Sys Ω) (xs : List Ω) (top : Ω) (l : ℕ) (F : Finset Ω) : Prop :=
  S.Fact (xs ++ [top]) l ∧ ∀ y ∈ F, y < top

private noncomputable def reflector (S : Sys Ω) (xs : List Ω) (top : Ω) (l : ℕ) (F : Finset Ω) : Ω → Ω := by
  classical
  exact if h : ReflectInput S xs top l F then (S.reflect xs top l h.1 F h.2).choose else id

private theorem reflector_spec (S : Sys Ω) {xs : List Ω} {top : Ω} {l : ℕ} {F : Finset Ω}
    (h : ReflectInput S xs top l F) : Reflects S xs l F (reflector S xs top l F) := by
  unfold reflector
  rw [dif_pos h]
  exact (S.reflect xs top l h.1 F h.2).choose_spec

private def InterpInput (S : Sys Ω) (A B : List Ω) (c t : Ω) : Prop :=
  A.length = B.length ∧ 2 ≤ A.length ∧ S.Fact (A ++ B ++ [c]) A.length ∧ InGap A (B ++ [c]) t

private def Interpolates (S : Sys Ω) (A B : List Ω) (c t y : Ω) : Prop :=
  InGap (A ++ B) [c] y ∧ S.Fact (A ++ [t] ++ B ++ [y]) (A.length + 1) ∧
    S.Fact (A ++ [t] ++ B ++ [y] ++ [c]) (A.length + 1)

private noncomputable def interpolate {S : Sys Ω} (J : SingleInterp S) (A B : List Ω) (c t : Ω) : Ω := by
  classical
  exact if h : InterpInput S A B c t then (J A B c t h.1 h.2.1 h.2.2.1 h.2.2.2).choose else t

private theorem interpolate_spec {S : Sys Ω} (J : SingleInterp S) {A B : List Ω} {c t : Ω}
    (h : InterpInput S A B c t) : Interpolates S A B c t (interpolate J A B c t) := by
  unfold interpolate
  rw [dif_pos h]
  exact (J A B c t h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec

/-- Mode zero is a singleton interpolation request. Mode l+1 is a
reflection request of step l, with the second list enumerating F. -/
noncomputable def reply (S : Sys Ω) (J : SingleInterp S) : Request Ω → List Ω
  | (xs, ys, c, t, 0) => [interpolate J xs ys c t]
  | (xs, ys, c, _, l+1) => by
    classical
    exact ys.map (reflector S xs c l ys.toFinset)

noncomputable def carrier (S : Sys Ω) (J : SingleInterp S) (A : Set Ω) : Set Ω :=
  hull (reply S J) A

theorem carrier_countable (S : Sys Ω) (J : SingleInterp S) {A : Set Ω}
    (a : A.Countable) : (carrier S J A).Countable :=
  hull_countable _ a

theorem carrier_includes (S : Sys Ω) (J : SingleInterp S) (A : Set Ω) :
    A ⊆ carrier S J A :=
  subset_hull _ A

omit [LinearOrder Ω] in
private theorem mem_coe_list {W : Set Ω} (xs : List W) :
    ∀ y ∈ xs.map Subtype.val, y ∈ W := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact x.property

/-- Reflection with inherited facts, on the carrier made closed under
chosen finite responses. The extension away from F is arbitrary. -/
noncomputable def restricted (S : Sys Ω) (J : SingleInterp S) (A : Set Ω)
    (base : A.Nonempty) : Sys ↥(carrier S J A) where
  Fact xs l := S.Fact (xs.map Subtype.val) l
  reflect := by
    classical
    let W := carrier S J A
    intro xs top l hf F belo
    let ys : List Ω := F.toList.map Subtype.val
    let G : Finset Ω := ys.toFinset
    let old := reflector S (xs.map Subtype.val) (top : Ω) l G
    have inG (x : W) (hx : x ∈ F) : (x : Ω) ∈ G :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
    have pre : ReflectInput S (xs.map Subtype.val) top l G := by
      refine ⟨by simpa using hf, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact belo x (Finset.mem_toList.mp hx)
    have sp : Reflects S _ _ _ old := reflector_spec S pre
    let w : Request Ω := (xs.map Subtype.val, ys, top, top, l+1)
    have hw : ∀ y ∈ w.points, y ∈ W := by
      intro y hy
      simp only [w, Request.points, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (hy | hy) | rfl | rfl
      · exact mem_coe_list xs _ hy
      · exact mem_coe_list F.toList _ hy
      · exact top.property
      · exact top.property
    have mapW (x : W) (hx : x ∈ F) : old x ∈ W := by
      apply hull_closed (reply S J) A w hw
      exact List.mem_map.mpr ⟨x, List.mem_toFinset.mp (inG x hx), rfl⟩
    obtain ⟨b, hb⟩ := base
    let q : W := ⟨b, carrier_includes S J A hb⟩
    let H (x : W) : W := if hx : x ∈ F then ⟨old x, mapW x hx⟩ else q
    have agree (x : W) (hx : x ∈ F) : (H x : Ω) = old x := by simp [H,hx]
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      change (H x : Ω) < (H y : Ω)
      rw [agree x hx, agree y hy]
      exact sp.1 _ (inG x hx) _ (inG y hy) xy
    · intro y hy hyx
      apply Subtype.ext
      rw [agree y hy]
      exact sp.2.1 _ (inG y hy) (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact hyx x hx)
    · intro i a b ha hb hF
      apply Subtype.ext
      rw [agree b hF]
      exact sp.2.2.1 i a b (by simp [ha]) (by simp [hb]) (inG b hF)
    · intro input m fact within
      change S.Fact ((input.map H).map Subtype.val) m
      have eq : (input.map H).map Subtype.val = (input.map Subtype.val).map old := by
        simp only [List.map_map]
        exact List.map_congr_left (fun x hx => agree x (within x hx))
      rw [eq]
      apply sp.2.2.2 _ _ fact
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact inG x (within x hx)
  pointer := by
    intro x0 x1 x2 a b c p q
    exact S.pointer x0 x1 x2 a b c p q

theorem restricted_interp (S : Sys Ω) (J : SingleInterp S) (A : Set Ω) (base : A.Nonempty) :
    SingleInterp (restricted S J A base) := by
  intro As Bs c t len large fact gap
  let W := carrier S J A
  let L : List Ω := As.map Subtype.val
  let R : List Ω := Bs.map Subtype.val
  let w : Request Ω := (L, R, c, t, 0)
  let y : Ω := interpolate J L R c t
  have hw : ∀ z ∈ w.points, z ∈ W := by
    intro z hz
    simp only [w, Request.points, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (hz | hz) | rfl | rfl
    · exact mem_coe_list As _ hz
    · exact mem_coe_list Bs _ hz
    · exact c.property
    · exact t.property
  have yW : y ∈ W := hull_closed (reply S J) A w hw y (by simp [reply,w,y])
  have hin : InGap L (R ++ [(c : Ω)]) t := by
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact gap.1 x hx
    · intro z hz
      rcases List.mem_append.mp hz with hr | hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact gap.2 x (List.mem_append_left _ hx)
      · obtain rfl := List.mem_singleton.mp hc
        exact gap.2 c (by simp)
  obtain ⟨out, evenFact, oddFact⟩ := interpolate_spec J
    (A := L) (B := R) (t := (t : Ω)) (c := (c : Ω))
    ⟨by simpa [L,R] using len, by simpa [L] using large,
      by simpa [restricted,L,R] using fact, hin⟩
  refine ⟨⟨y,yW⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · intro x hx
    exact out.1 x (by simpa [L,R] using List.mem_map_of_mem (f := Subtype.val) hx)
  · intro x hx
    exact out.2 x (by simpa using List.mem_map_of_mem (f := Subtype.val) hx)
  · simpa [restricted,L,R,y] using evenFact
  · simpa [restricted,L,R,y] using oddFact

/-- The certificate chart only uses names through length+1. Outside its
finite usable part the restricted function may use any chosen point. -/
theorem restrict_cert (S : Sys Ω) (J : SingleInterp S) (A : Set Ω) (base : A.Nonempty)
    {P : Pat} (v : Valid P) {θ : ℕ → Ω} (cert : Cert S P θ)
    (inA : ∀ n, n ≤ P.length + 1 → θ n ∈ A) :
    ∃ θ' : ℕ → carrier S J A, Cert (restricted S J A base) P θ' := by
  classical
  obtain ⟨p, hp⟩ := base
  let f (n : ℕ) : carrier S J A :=
    if h : n ≤ P.length + 1 then ⟨θ n, carrier_includes S J A (inA n h)⟩
    else ⟨p, carrier_includes S J A hp⟩
  have feq (n : ℕ) (hn : n ≤ P.length + 1) : (f n : Ω) = θ n := by simp [f,hn]
  refine ⟨f, ⟨?_,?_⟩⟩
  · intro i j ilt jle
    change (f i : Ω) < (f j : Ω)
    rw [feq i (ilt.le.trans jle), feq j jle]
    exact cert.mono i j ilt jle
  · intro r hr
    change S.Fact ((r.1.map f).map Subtype.val) r.2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have eq : ((P[i].1.map f).map Subtype.val) = P[i].1.map θ := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact feq x ((v.rows i hi).entry_le hx |>.trans (by omega))
    rw [eq]
    exact cert.rows _ (List.getElem_mem hi)

/-- A whole countable family of seed certificates survives in one
countable full system. No uniform orbit or forcing witness is needed. -/
theorem countable_family [Nonempty Ω] {ι : Type*} [Countable ι]
    (S : Sys Ω) (J : SingleInterp S) (P : ι → Pat) (θ : ι → ℕ → Ω)
    (v : ∀ i, Valid (P i)) (cert : ∀ i, Cert S (P i) (θ i)) :
    ∃ W : Set Ω, W.Countable ∧ ∃ S' : Sys W, SingleInterp S' ∧
      ∀ i, ∃ θ' : ℕ → W, Cert S' (P i) θ' := by
  classical
  let p : Ω := Classical.choice (inferInstance : Nonempty Ω)
  let A : Set Ω := insert p (Set.range (fun q : ι × ℕ => θ q.1 q.2))
  have ac : A.Countable := (Set.countable_range _).insert p
  have ane : A.Nonempty := ⟨p, by simp [A]⟩
  refine ⟨carrier S J A, carrier_countable S J ac, restricted S J A ane,
    restricted_interp S J A ane, ?_⟩
  intro i
  exact restrict_cert S J A ane (v i) (cert i)
    (fun n _ => Set.mem_insert_of_mem _ (Set.mem_range_self (i, n)))

end LogicUnity.CrossRepo.ReflectionCompletion.CountableHull

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.CountableHull.hull_closed
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.CountableHull.restricted_interp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.CountableHull.countable_family
