import LogicUnity.CrossRepo.ReflectionShapedFacts
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Preimage

/-! Certify each input in an independent component. Putting those
components in lexicographic order introduces no new cross-component
facts or interpolation obligations. -/
namespace LogicUnity.CrossRepo.ReflectionCompletion.BlockSum

open ReflectionCertificates
open LogicUnity.TrackA.Raw RawBLPWellFormed

variable {ι Ω : Type*}

abbrev World (ι Ω : Type*) := Lex (ι × Ω)
def block (x : World ι Ω) : ι := (ofLex x).1
def point (x : World ι Ω) : Ω := (ofLex x).2
def tag (i : ι) (x : Ω) : World ι Ω := toLex (i,x)

@[simp] theorem block_tag (i : ι) (x : Ω) : block (tag i x) = i := rfl
@[simp] theorem point_tag (i : ι) (x : Ω) : point (tag i x) = x := rfl
theorem tag_eta (x : World ι Ω) : tag (block x) (point x) = x := rfl
theorem tag_injective (i : ι) : Function.Injective (tag i : Ω → World ι Ω) :=
  fun _ _ h => congrArg point h

variable [LinearOrder ι] [LinearOrder Ω]

theorem lt_iff (x y : World ι Ω) : x < y ↔
    block x < block y ∨ block x = block y ∧ point x < point y :=
  Prod.Lex.lt_iff

theorem point_lt {x y : World ι Ω} (e : block x = block y) (h : x < y) : point x < point y := by
  have q := (lt_iff x y).mp h
  exact q.elim (fun l => (lt_irrefl _ (e ▸ l)).elim) And.right

def Same (i : ι) (xs : List (World ι Ω)) : Prop := ∀ x ∈ xs, block x = i

def Fact (S : ι → Sys Ω) (xs : List (World ι Ω)) (l : ℕ) : Prop :=
  ∃ i, Same i xs ∧ (S i).Fact (xs.map point) l

private def update (i : ι) (f : Ω → Ω) (x : World ι Ω) : World ι Ω :=
  if block x = i then tag i (f (point x)) else x

omit [LinearOrder Ω] in
@[simp] private theorem block_update (i : ι) (f : Ω → Ω) (x : World ι Ω) :
    block (update i f x) = block x := by
  by_cases h : block x = i <;> simp [update,h]

omit [LinearOrder Ω] in
private theorem point_update {i : ι} {f : Ω → Ω} {x : World ι Ω} (e : block x = i) :
    point (update i f x) = f (point x) := by simp [update,e]

omit [LinearOrder Ω] in
private theorem update_fix {i : ι} {f : Ω → Ω} {x : World ι Ω} (e : f (point x) = point x) :
    update i f x = x := by
  by_cases h : block x = i
  · rw [update,if_pos h,e,← h,tag_eta]
  · simp [update,h]

private theorem update_mono {i : ι} {f : Ω → Ω} {x y : World ι Ω} (xy : x < y)
    (h : block x = i → block y = i → f (point x) < f (point y)) :
    update i f x < update i f y := by
  rcases (lt_iff x y).mp xy with l | ⟨e,lt⟩
  · exact (lt_iff ..).mpr (Or.inl (by simpa using l))
  · apply (lt_iff ..).mpr
    refine Or.inr ⟨by simpa using e, ?_⟩
    by_cases hx : block x = i
    · have hy := e.symm.trans hx
      rw [point_update hx,point_update hy]
      exact h hx hy
    · have hy : block y ≠ i := fun eq => hx (e.trans eq)
      simpa [update,hx,hy] using lt

/-- The full reflection axioms for a disjoint, ordered stack of systems. -/
noncomputable def system (S : ι → Sys Ω) : Sys (World ι Ω) where
  Fact := Fact S
  pointer := by
    intro x0 x1 x2 a b c l r
    obtain ⟨i, li, lf⟩ := l
    obtain ⟨j, ri, rf⟩ := r
    have e : i = j := (li x0 (by simp)).symm.trans (ri x0 (by simp))
    subst j
    refine ⟨i, ?_, (S i).pointer _ _ _ _ _ _ lf rf⟩
    intro x hx
    apply ri x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  reflect := by
    classical
    intro xs top l ok F below
    obtain ⟨i, side, fact⟩ := ok
    have et : block top = i := side _ (by simp)
    have ex : Same i xs := fun x hx => side _ (List.mem_append_left _ hx)
    let G := F.preimage (tag i) (tag_injective i).injOn
    have eligible (x : World ι Ω) (hx : x ∈ F) (e : block x = i) : point x ∈ G := by
      have hm : tag i (point x) ∈ F := by rwa [← e, tag_eta]
      exact Finset.mem_preimage.mpr hm
    have ltG : ∀ z ∈ G, z < point top := by
      intro z hz
      have lt := below (tag i z) (Finset.mem_preimage.mp hz)
      exact point_lt (by simp [et]) lt
    have hyp : (S i).Fact (xs.map point ++ [point top]) l := by simpa using fact
    obtain ⟨h,hm,fix,pin,preserve⟩ := (S i).reflect _ _ l hyp G ltG
    refine ⟨update i h, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      exact update_mono xy (fun xi yi => hm _ (eligible x hx xi) _ (eligible y hy yi)
        (point_lt (xi.trans yi.symm) xy))
    · intro x hx hcut
      by_cases xi : block x = i
      · apply update_fix
        apply fix _ (eligible x hx xi)
        intro z hz
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        exact point_lt (xi.trans (ex t ht).symm) (hcut t ht)
      · simp [update,xi]
    · intro k a b ha hb hbF
      have ai := ex a (List.mem_of_getElem? ha)
      have bi := ex b (List.mem_of_getElem? hb)
      have result := pin k (point a) (point b) (by simp [ha]) (by simp [hb]) (eligible b hbF bi)
      rw [update,if_pos bi,result,← ai,tag_eta]
    · intro ys m fy inF
      obtain ⟨j, js, jf⟩ := fy
      have Keep : Same j (ys.map (update i h)) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        simpa using js x hx
      refine ⟨j, Keep, ?_⟩
      by_cases e : j = i
      · subst j
        rw [show (ys.map (update i h)).map point = (ys.map point).map h by
          simp only [List.map_map]
          exact List.map_congr_left fun x hx => point_update (js x hx)]
        refine preserve _ _ jf ?_
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact eligible x (inF x hx) (js x hx)
      · have eq : ys.map (update i h) = ys := calc
          _ = ys.map id := List.map_congr_left fun x hx => by simp [update,js x hx,e]
          _ = _ := List.map_id _
        simpa [eq] using jf

theorem system_singleInterp (S : ι → Sys Ω) (J : ∀ i, SingleInterp (S i)) :
    SingleInterp (system S) := by
  intro A B c t len enough f between
  obtain ⟨i, all, fact⟩ := f
  have ac (x) (hx : x ∈ A) : block x = i := all x (by simp [hx])
  have bc (y) (hy : y ∈ B) : block y = i := all y (by simp [hy])
  have ci : block c = i := all c (by simp)
  have neA : A ≠ [] := by intro h; simp [h] at enough
  have neB : B ≠ [] := by
    intro h
    have e : A.length = 0 := by simpa [h] using len
    omega
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A neA
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B neB
  have at' := between.1 a ha
  have tb := between.2 b (by simp [hb])
  have ti : block t = i := by
    have l : i ≤ block t := by
      rw [← ac a ha]
      exact Prod.Lex.monotone_fst_ofLex at'.le
    have u : block t ≤ i := by
      rw [← bc b hb]
      exact Prod.Lex.monotone_fst_ofLex tb.le
    exact l.antisymm u |> Eq.symm
  have gap : InGap (A.map point) (B.map point ++ [point c]) (point t) := by
    constructor
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact point_lt ((ac z hz).trans ti.symm) (between.1 _ hz)
    · intro x hx
      obtain hx | hx := List.mem_append.mp hx
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        exact point_lt (ti.trans (bc z hz).symm) (between.2 _ (by simp [hz]))
      · obtain rfl := List.mem_singleton.mp hx
        exact point_lt (ti.trans ci.symm) (between.2 c (by simp))
  obtain ⟨y,out,even,odd⟩ := J i (A.map point) (B.map point) (point c) (point t)
    (by simpa using len) (by simpa using enough) (by simpa using fact) gap
  refine ⟨tag i y, ?_, ?_, ?_⟩
  · refine ⟨?_,?_⟩
    · intro x hx
      have xi : block x = i := by
        rcases List.mem_append.mp hx with h | h <;> first | exact ac _ h | exact bc _ h
      apply (lt_iff ..).mpr
      refine Or.inr ⟨xi,?_⟩
      exact out.1 _ (by simpa using List.mem_map_of_mem (f := point) hx)
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact (lt_iff ..).mpr (Or.inr ⟨ci.symm, out.2 _ (by simp)⟩)
  · refine ⟨i, ?_, by simpa using even⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((h | rfl) | h) | rfl
    · exact ac _ h
    · exact ti
    · exact bc _ h
    · rfl
  · refine ⟨i, ?_, by simpa using odd⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (((h | rfl) | h) | rfl) | rfl
    · exact ac _ h
    · exact ti
    · exact bc _ h
    · rfl
    · exact ci

/-- No certificate is lost when the system is placed in an ordered block. -/
theorem cert_tag (S : ι → Sys Ω) (i : ι) {P : Pat} {θ : ℕ → Ω} (cert : Cert (S i) P θ) :
    Cert (system S) P (fun n => tag i (θ n)) := by
  refine ⟨fun a b h hbl => (lt_iff ..).mpr (Or.inr ⟨rfl, cert.mono a b h hbl⟩), ?_⟩
  intro r hr
  refine ⟨i, ?_, ?_⟩
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  · simpa [List.map_map,Function.comp_def] using cert.rows r hr

/-- There need be neither a common chart nor a common fact predicate for
the different inputs. Shape and countability can be imposed after gluing. -/
theorem countable_shaped_join [Countable ι] [Nonempty ι] [Nonempty Ω]
    (S : ι → Sys Ω) (J : ∀ i, SingleInterp (S i)) (P : ι → Pat) (θ : ι → ℕ → Ω)
    (valid : ∀ i, Valid (P i)) (C : ∀ i, Cert (S i) (P i) (θ i)) :
    ∃ W : Set (World ι Ω), W.Countable ∧ ∃ S' : Sys W,
      SingleInterp S' ∧ ShapedFacts.IsShaped S' ∧
        ∀ i, ∃ θ' : ℕ → W, Cert S' (P i) θ' := by
  letI : Nonempty (World ι Ω) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x⟩ := ‹Nonempty Ω›
    exact ⟨tag i x⟩
  exact ShapedFacts.countable_shaped_family (system S) (system_singleInterp S J)
    P (fun i n => tag i (θ i n)) valid (fun i => cert_tag S i (C i))

end LogicUnity.CrossRepo.ReflectionCompletion.BlockSum

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.BlockSum.system_singleInterp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.BlockSum.cert_tag

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.BlockSum.countable_shaped_join
