import LogicUnity.CrossRepo.RawOrderedCopy

/-! The literal syntactic interface of a basic Laver
pattern: ordered rows, owned final addresses, and
the allowed step lengths. No rank premise is included. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

/-- Qi, Notes on Laver Tables, Definition 2.6 (arXiv v5).
The arithmetic form avoids division in well-formedness proofs. -/
def StepAllowed (len l : ℕ) : Prop :=
  (len%2=1 ∧ 2*l+1=len) ∨ (len=4 ∧ l=1) ∨
    (4<len ∧ len%2=0 ∧ (2*l=len ∨ 2*l+2=len))

structure RowAt (i : ℕ) (r : Row×ℕ) : Prop where
  increasing : Increasing r.1
  nontrivial : 3≤r.1.length
  own : fromEnd r.1 2=i
  next : fromEnd r.1 1=i+1
  step : StepAllowed r.1.length r.2

structure Valid (P : Pat) : Prop where
  starts : base<+:P
  rows : ∀ i (h : i<P.length),RowAt (i+1) P[i]

theorem RowAt.step_pos {i : ℕ} {r : Row×ℕ} (h : RowAt i r) : 0<r.2 := by
  have sz := h.nontrivial
  rcases h.step with o|e|b
  · omega
  · omega
  · rcases b.2.2 with h|h <;> omega

theorem RowAt.step_fits {i : ℕ} {r : Row×ℕ} (h : RowAt i r) : r.2+2≤r.1.length := by
  have sz := h.nontrivial
  rcases h.step with o|e|b
  · omega
  · omega
  · rcases b.2.2 with h|h <;> omega

theorem fromEnd_antitone {s : Row} (inc : Increasing s) {i j : ℕ}
    (hi : 0 < i) (ij : i ≤ j) (hj : j≤s.length) : fromEnd s j≤fromEnd s i := by
  have si : s.length-i<s.length := by omega
  have js : s.length-j<s.length := by omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ si,List.getD_eq_getElem _ _ js]
  rcases eq_or_lt_of_le ij with eq|lt
  · subst j
    exact le_rfl
  · exact (List.pairwise_iff_getElem.mp inc _ _ js si (by omega)).le

theorem head_le_cut {t : Row} (ord : Increasing t) {l : ℕ} (fit : l+2≤t.length) :
    t.headD 0≤fromEnd t (l+2) := by
  have hz : 0<t.length := by omega
  have ht : t.length-(l+2)<t.length := by omega
  rw [head_getD,fromEnd,List.getD_eq_getElem _ _ hz,List.getD_eq_getElem _ _ ht]
  by_cases e : t.length-(l+2)=0
  · exact le_of_eq (by congr 1; omega)
  · exact (List.pairwise_iff_getElem.mp ord _ _ hz ht (by omega)).le

theorem optMap_rel {α β : Type} (f : α→Option β) {s : List α} {t : List β}
    (h : optMap f s=some t) : List.Forall₂ (fun a b=>f a=some b) s t := by
  induction s generalizing t with
  | nil =>
    injection h with eq
    subst t
    exact List.Forall₂.nil
  | cons a s ih =>
    cases ha : f a with
    | none => simp [optMap,ha] at h
    | some b =>
      cases hs : optMap f s with
      | none => simp [optMap,ha,hs] at h
      | some r =>
        have e : b::r=t := Option.some.inj (by simpa [optMap,ha,hs] using h)
        subst t
        exact .cons ha (ih hs)

theorem ap_rel {s t r : Row} {l : ℕ} (h : ap s t l=some r) :
    List.Forall₂ (fun a b=>apEntry t l a=some b) s r := by
  unfold ap at h
  split at h
  · contradiction
  · exact optMap_rel _ h

theorem ap_length {s t r : Row} {l : ℕ} (h : ap s t l=some r) : s.length=r.length :=
  (ap_rel h).length_eq

theorem ap_fromEnd {s t r : Row} {l j : ℕ} (h : ap s t l=some r)
    (j0 : 0<j) (js : j≤s.length) :
    apEntry t l (fromEnd s j)=some (fromEnd r j) := by
  have rel := ap_rel h
  have lEq := rel.length_eq
  have a : s.length-j<s.length := by omega
  have b : s.length-j<r.length := by omega
  have b' : r.length-j<r.length := by omega
  have z := rel.get a b
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b']
  change apEntry t l s[s.length-j]=some r[s.length-j] at z
  exact z.trans (congrArg some (by congr 1; omega))

theorem entry_affine {t : Row} {l x : ℕ} (ord : Increasing t) (fit : l+2≤t.length)
    (lo : fromEnd t (l+2)≤x) (hi : x≤fromEnd t (l+1)) :
    apEntry t l x=some (fromEnd t 2+x-fromEnd t (l+2)) := by
  unfold apEntry
  rw [if_neg (not_lt.mpr hi),if_neg (not_lt.mpr ((head_le_cut ord fit).trans lo)),if_neg (not_lt.mpr lo)]

theorem map_row {i n : ℕ} {s t : Row×ℕ} {r : Row} (source : RowAt i s) (tag : RowAt n t)
    (lo : fromEnd t.1 (t.2+2) ≤ i) (hi : i < fromEnd t.1 (t.2+1))
    (h : ap s.1 t.1 t.2=some r) :
    RowAt (n+i-fromEnd t.1 (t.2+2)) (r,s.2) := by
  have same := ap_length h
  have sz := source.nontrivial
  have a := ap_fromEnd h (j:=2) (by omega) (by omega)
  have b := ap_fromEnd h (j:=1) (by omega) (by omega)
  rw [source.own,entry_affine tag.increasing tag.step_fits lo hi.le,tag.own] at a
  rw [source.next,entry_affine tag.increasing tag.step_fits (by omega) (by omega),tag.own] at b
  refine ⟨ap_ordered tag.increasing source.increasing tag.step_pos tag.step_fits h,by change 3≤r.length; omega,?_,?_,?_⟩
  · exact (Option.some.inj a).symm
  · have e := (Option.some.inj b).symm
    change fromEnd r 1=_ at e
    change fromEnd r 1=n+i-fromEnd t.1 (t.2+2)+1
    omega
  · exact same ▸ source.step

end LogicUnity.CrossRepo.RawBLPWellFormed

#print axioms LogicUnity.CrossRepo.RawBLPWellFormed.map_row
