import LogicUnity.CrossRepo.DotDoubleTreeLiveParentPos

namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open LogicUnity.TrackA LogicUnity.TrackA.Raw RankLowerBounds
set_option linter.unnecessarySimpa false

/-- Certified expansion of the raw parent column into paths, nearest parent
first. Addresses are absolute raw row positions. -/
def paths : F → ℕ → List (List ℕ)
  | .nil, _ => []
  | .snoc p c, j =>
    paths p j ++ [] :: (paths c (j+size p+1)).map (fun a => a++[j+size p])

theorem paths_length (x : F) (j : ℕ) : (paths x j).length=size x := by
  induction x generalizing j <;> simp_all [paths,size] <;> omega

private theorem path_root (p c : F) (j : ℕ) :
    (paths (.snoc p c) j).getD (size p) []=[] := by
  rw [paths,List.getD_append_right _ _ _ _ (by rw [paths_length]),paths_length,Nat.sub_self]
  rfl

private theorem path_kid (p c : F) (j k : ℕ) (hk : k<size c) :
    (paths (.snoc p c) j).getD (size p+1+k) [] =
      (paths c (j+size p+1)).getD k [] ++ [j+size p] := by
  rw [paths,List.getD_append_right _ _ _ _ (by rw [paths_length];omega),paths_length,
    show size p+1+k-size p=k+1 by omega,List.getD_cons_succ]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa [paths_length] using hk)]; rfl

theorem tag_of_paths (x : F) (p j : ℕ) :
    tags x p j = (paths x j).map (fun l => l.headD p) := by
  induction x generalizing p j with
  | nil => rfl
  | snoc i c hi hc =>
    rw [tags,paths,List.map_append,List.map_cons,List.map_map,←hi, hc]
    simp only [List.headD_nil,List.cons.injEq,true_and,List.append_right_inj]
    apply List.map_congr_left
    intro a _
    cases a <;> rfl

theorem tag_length (x : F) (p j : ℕ) : (tags x p j).length=size x := by
  simp [tag_of_paths,paths_length]

/-- Each nonempty path's tail is the path of the raw parent it names.
Thus the paths carry no extra choices once the live-parent column is known. -/
theorem paths_link (x : F) (j i : ℕ) (hi : i<size x) {r : ℕ} {l : List ℕ}
    (h : (paths x j).getD i []=r::l) :
    j≤r ∧ r<j+i ∧ (paths x j).getD (r-j) []=l := by
  induction x generalizing j i r l with
  | nil => simp [size] at hi
  | snoc p c ihp ihc =>
    change i<size p+size c+1 at hi
    rcases lt_trichotomy i (size p) with hp|eq|hk
    · rw [paths,List.getD_append _ _ _ _ (by simpa [paths_length] using hp)] at h
      obtain ⟨lo,up,eq⟩ := ihp j i hp h
      refine ⟨lo,up,?_⟩
      rw [paths,List.getD_append _ _ _ _ (by rw [paths_length]; omega),eq]
    · subst i
      rw [path_root] at h
      cases h
    · let k := i-(size p+1)
      have ki : size p+1+k=i := by dsimp [k];omega
      have kp : k<size c := by dsimp [k];omega
      rw [←ki,path_kid p c j k kp] at h
      cases E : (paths c (j+size p+1)).getD k [] with
      | nil =>
        rw [E,List.nil_append] at h
        cases h
        refine ⟨by omega,by omega,?_⟩
        rw [show j+size p-j=size p by omega,path_root]
      | cons b a =>
        rw [E,List.cons_append] at h
        cases h
        obtain ⟨lo,up,hp⟩ := ihc (j+size p+1) k kp E
        refine ⟨by omega,by omega,?_⟩
        have ee : r-j=size p+1+(r-(j+size p+1)) := by omega
        rw [ee,path_kid _ _ _ _ (by omega),hp]

theorem paths_bound (x : F) (j i : ℕ) (hi : i<size x) :
    ∀ r∈(paths x j).getD i [], j≤r ∧ r<j+i := by
  revert hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases E : (paths x j).getD i [] with
    | nil => simp
    | cons b l =>
      obtain ⟨bl,bu,bl'⟩ := paths_link x j i hi E
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨bl,bu⟩
      · have rr := ih (b-j) (by omega) (by omega) r (bl'.symm ▸ hr)
        exact ⟨rr.1,by omega⟩

#print axioms tag_of_paths
#print axioms paths_link


private theorem in_kid_span (p c : F) (i : ℕ) :
    (spans (.snoc p c)).getD (size p+1+i) 0=(spans c).getD i 0 := by
  simp only [spans,List.getD_eq_getElem?_getD,List.getElem?_append_right
    (by rw [spans_length];omega : (spans p).length≤size p+1+i),spans_length,
    show size p+1+i-size p=i+1 by omega,List.getElem?_cons_succ]

private theorem in_root_span (p c : F) :
    (spans (.snoc p c)).getD (size p) 0=size c+1 := by
  simp [spans,List.getD_eq_getElem?_getD,List.getElem?_append_right,spans_length]

theorem paths_span (x : F) (j a b : ℕ) (ha : a<size x) (hb : b<size x) :
    j+a∈(paths x j).getD b [] ↔ a<b ∧ b<a+(spans x).getD a 0 := by
  induction x generalizing j a b with
  | nil => simp [size] at ha
  | snoc p c ihp ihc =>
    change a<size p+size c+1 at ha
    change b<size p+size c+1 at hb
    rcases lt_trichotomy b (size p) with bp|be|bc
    · rw [paths,List.getD_append _ _ _ _ (by simpa [paths_length] using bp)]
      by_cases ap : a<size p
      · rw [spans,List.getD_append _ _ _ _ (by simpa [spans_length] using ap)]
        exact ihp j a b ap bp
      · constructor
        · intro aP
          have H := paths_bound p j b bp _ aP
          omega
        · omega
    · subst b
      rw [path_root]
      simp only [List.not_mem_nil,false_iff,not_and]
      intro ap
      have s := span_le p a ap
      rw [spans,List.getD_append _ _ _ _ (by simpa [spans_length] using ap)]
      omega
    · let k := b-(size p+1)
      have kp : k<size c := by dsimp [k];omega
      have e : size p+1+k=b := by dsimp [k];omega
      rw [←e,path_kid p c j k kp]
      rw [List.mem_append,List.mem_singleton]
      rcases lt_trichotomy a (size p) with ap|ae|ac
      · rw [spans,List.getD_append _ _ _ _ (by simpa [spans_length] using ap)]
        have le := span_le p a ap
        constructor
        · intro h
          rcases h with h|h
          · have r := paths_bound c (j+size p+1) k kp _ h
            omega
          · omega
        · omega
      · subst a
        rw [in_root_span]
        exact iff_of_true (Or.inr rfl) (by omega)
      · let d := a-(size p+1)
        have dP : d<size c := by dsimp [d];omega
        have ed : size p+1+d=a := by dsimp [d];omega
        have eb : j+a=j+size p+1+d := by omega
        rw [eb,ihc _ d k dP kp]
        have none : j+size p+1+d≠j+size p := by omega
        simp only [none,or_false]
        rw [←ed,in_kid_span]
        omega

/-- Immediate links in the actual extracted parent column. Indices are
zero-based relative to the start row; the out-of-forest caller is excluded. -/
def parentEdge (P : List ℕ) (start i j : ℕ) : Prop :=
  i<j ∧ j<P.length ∧ P.getD j 0=start+i

def LiveAnc (P : List ℕ) (start i j : ℕ) : Prop :=
  Relation.TransGen (parentEdge P start) i j

private theorem tags_head (x : F) (p j i : ℕ) (h : i<size x) :
    (tags x p j).getD i 0=((paths x j).getD i []).headD p := by
  rw [tag_of_paths]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa [paths_length] using h)]; rfl

theorem liveAnc_paths {x : F} {p j : ℕ} (pj : p<j) {a b : ℕ} (hb : b<size x) :
    LiveAnc (tags x p j) j a b ↔ j+a∈(paths x j).getD b [] := by
  constructor
  · intro H
    clear hb
    induction H with
    | single e =>
      obtain ⟨ab,bb,eq⟩ := e
      rw [tag_length] at bb
      have A := tags_head x p j _ bb
      cases E : (paths x j).getD _ [] with
      | nil => rw [E,List.headD_nil] at A; omega
      | cons r l =>
        rw [E] at A
        have re : r=j+a := by simpa using A.symm.trans eq
        rw [←re]; exact List.mem_cons_self
    | @tail b c h e ih =>
      obtain ⟨bc,cc,eq⟩ := e
      rw [tag_length] at cc
      have A := tags_head x p j c cc
      cases E : (paths x j).getD c [] with
      | nil => rw [E,List.headD_nil] at A; omega
      | cons r l =>
        have re : r=j+b := by rw [E] at A; simpa using A.symm.trans eq
        obtain ⟨_,_,hl⟩ := paths_link x j c cc E
        rw [re,Nat.add_sub_cancel_left] at hl
        exact List.mem_cons_of_mem _ (hl ▸ ih)
  · revert hb
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb H
      cases E : (paths x j).getD b [] with
      | nil => rw [E] at H; simp at H
      | cons r l =>
        have A := tags_head x p j b hb
        rw [E] at A
        obtain ⟨lo,up,eq⟩ := paths_link x j b hb E
        have q : parentEdge (tags x p j) j (r-j) b := by
          exact ⟨by omega,by simpa [tag_length] using hb,A.trans (by simp;omega)⟩
        rw [E] at H
        rcases List.mem_cons.mp H with ha|ha
        · have e : a=r-j := by omega
          exact e ▸ Relation.TransGen.single q
        · have k := ih (r-j) (by omega) (by omega) (eq.symm ▸ ha)
          exact .tail k q

theorem liveAnc_span {x : F} {p j a b : ℕ} (pj : p<j) (ha : a<size x) (hb : b<size x) :
    LiveAnc (tags x p j) j a b ↔ a<b ∧ b<a+(spans x).getD a 0 :=
  (liveAnc_paths pj hb).trans (paths_span x j a b ha hb)

#print axioms paths_span
#print axioms liveAnc_span

end LogicUnity.CrossRepo.DotDoubleTreeLiveParent
