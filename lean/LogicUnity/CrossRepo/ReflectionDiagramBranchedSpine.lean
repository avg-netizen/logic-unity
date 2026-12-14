import LogicUnity.CrossRepo.ReflectionDiagramParametricCall

/-! Two compatible charts suffice for a **parametric literal call**
of every finite width. The auxiliary chart can contain arbitrarily
many points between the two main anchors. Spare caps are used to
pull whole higher-step facts back, not just the order of their pins. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open LogicUnity.TrackA LogicUnity.TrackA.Raw Clipping RawBLPWellFormed

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A map shifting three named points, with room above the last one
in its source. The image of its cap supplies the corresponding room
in its target. -/
structure SpareWindow (Y : ℕ → Ω) (j : ℕ) where
  e : Ω
  c : Ω
  map : Map Fact e c true
  spare : Y (j+2) < e
  cap : (map.fn ⟨e,le_rfl⟩).val = c
  fixed : ∀ x : Point e, x.val < Y j → (map.fn x).val = x.val
  moves : ∀ i ≤ 2, ∀ h : Y (j+i) ≤ e, (map.fn ⟨Y (j+i),h⟩).val = Y (j+1+i)

private abbrev Label := Fin 4 ⊕ Fin 3

private def place (X Y : ℕ → Ω) (j : ℕ) : Label → Ω :=
  Sum.elim (fun i => X i.val) (fun i => Y (j+i.val))

private theorem spare_pull {X Y : ℕ → Ω} (Xinc : StrictMono X) (Yinc : StrictMono Y)
    (sep : X 3 < Y 0) {j : ℕ} (W : SpareWindow Y j) (row : List Label) (l : ℕ)
    (F : Fact (row.map (place X Y (j+1))) l) :
    Fact (row.map (place X Y j)) l := by
  have left (i : Fin 4) : X i.val < Y j :=
    ((Xinc.monotone (by omega : i.val ≤ 3)).trans_lt sep).trans_le
      (Yinc.monotone (Nat.zero_le j))
  have bound (z : Label) : place X Y j z < W.e := by
    cases z with
    | inl i => exact (left i).trans_le ((Yinc.monotone (by omega : j ≤ j+2)).trans W.spare.le)
    | inr i => exact (Yinc.monotone (by omega : j+i.val ≤ j+2)).trans_lt W.spare
  let g (z : Label) : Point W.e := ⟨place X Y j z,(bound z).le⟩
  have mapEq (z : Label) : (W.map.fn (g z)).val = place X Y (j+1) z := by
    cases z with
    | inl i => exact W.fixed _ (left i)
    | inr i => exact W.moves i.val (by omega) _
  let points := row.map g
  let images := points.map W.map.fn
  have source : points.map Subtype.val = row.map (place X Y j) := by
    simp only [points,List.map_map]
    rfl
  have target : images.map Subtype.val = row.map (place X Y (j+1)) := by
    simp only [images,points,List.map_map]
    exact List.map_congr_left (fun x _ => mapEq x)
  have vis : view Fact W.c true images l := by
    refine ⟨by rwa [target],Or.inl ?_⟩
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    have below := (Clipping.map_lt W.map (g x) ⟨W.e,le_rfl⟩).2 (bound x)
    rwa [W.cap] at below
  have lifted := (DiagramLanguage.map_row_iff (view Fact W.e true) (view Fact W.c true)
    W.map points l).1 vis
  exact source ▸ lifted.1

private theorem pull_to {X Y : ℕ → Ω} (Xinc : StrictMono X) (Yinc : StrictMono Y)
    (sep : X 3 < Y 0) {b : ℕ} (W : ∀ j < b, SpareWindow Y j)
    (row : List Label) (l : ℕ) {j : ℕ} (jb : j ≤ b)
    (F : Fact (row.map (place X Y b)) l) : Fact (row.map (place X Y j)) l := by
  have descend : ∀ n j, b = j+n → Fact (row.map (place X Y j)) l := by
    intro n
    induction n with
    | zero =>
      intro j eq
      have h : b = j := by omega
      simpa only [h] using F
    | succ n ih =>
      intro j eq
      have next : Fact (row.map (place X Y (j+1))) l := ih _ (by omega)
      exact spare_pull Xinc Yinc sep (W j (by omega)) row l next
  exact descend (b-j) j (by omega)

/-- Main chart through name three; the branch then fills the interval
up to the fourth main-stage anchor. -/
def joinedChart (X Y : ℕ → Ω) (i : ℕ) : Ω :=
  if i ≤ 3 then X i else Y (i-4)

omit [WellFoundedLT Ω] in
theorem joinedChart_strict {X Y : ℕ → Ω} (Xinc : StrictMono X) (Yinc : StrictMono Y)
    (sep : X 3 < Y 0) : StrictMono (joinedChart X Y) := by
  intro i j ij
  by_cases jl : j ≤ 3
  · simp only [joinedChart,if_pos jl,if_pos (ij.le.trans jl)]
    exact Xinc ij
  · by_cases il : i ≤ 3
    · simp only [joinedChart,if_pos il,if_neg jl]
      exact ((Xinc.monotone il).trans_lt sep).trans_le (Yinc.monotone (Nat.zero_le _))
    · simp only [joinedChart,if_neg il,if_neg jl]
      exact Yinc (by omega)

private def rootLabels : List Label := [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0]
private def edgeLabels : List Label := [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1]
private def innerLabels : List Label := [.inl 0,.inl 1,.inl 2,.inr 0,.inr 1,.inr 2]

/-- The caller's source names are sparse in the enlarged tape, but
consecutive on the main chart. The branch itself is certified by
pulling rows from its three shared final anchors. -/
theorem movingSpine_seed_of_branches {X Y : ℕ → Ω} {b : ℕ}
    (Xinc : StrictMono X) (Yinc : StrictMono Y) (sep : X 3 < Y 0)
    (main : ∀ i ≤ 6, Strip X i 1 (i+2) true)
    (branch : ∀ j < b, SpareWindow Y j)
    (shared : ∀ i ≤ 2, Y (b+i) = X (4+i)) :
    Cert system (movingSpine (b+4)) (joinedChart X Y) := by
  have y0 : Y b = X 4 := shared 0 (by decide)
  have y1 : Y (b+1) = X 5 := shared 1 (by decide)
  have y2 : Y (b+2) = X 6 := shared 2 (by decide)
  have r0 : Fact ([0,1,2,3,4].map X) 2 :=
    fact_of_three_windows Xinc main (a:=0) (p:=2) (q:=3) (r:=4)
      (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have r1 : Fact ([0,1,2,3,4,5].map X) 3 :=
    fact_of_three_windows Xinc main (a:=0) (p:=3) (q:=4) (r:=5)
      (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have r2 : Fact ([0,1,2,4,5,6].map X) 3 :=
    fact_of_three_windows Xinc main (a:=0) (p:=4) (q:=5) (r:=6)
      (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have terminalRoot : Fact (rootLabels.map (place X Y b)) 2 := by
    change Fact [X 0,X 1,X 2,X 3,Y (b+0)] 2
    simpa only [Nat.add_zero,y0,List.map_cons,List.map_nil] using r0
  have terminalEdge : Fact (edgeLabels.map (place X Y b)) 3 := by
    change Fact [X 0,X 1,X 2,X 3,Y (b+0),Y (b+1)] 3
    simpa only [Nat.add_zero,y0,y1,List.map_cons,List.map_nil] using r1
  have terminalInner : Fact (innerLabels.map (place X Y b)) 3 := by
    change Fact [X 0,X 1,X 2,Y (b+0),Y (b+1),Y (b+2)] 3
    simpa only [Nat.add_zero,y0,y1,y2,List.map_cons,List.map_nil] using r2
  let Z := joinedChart X Y
  have Z0 : Z 0 = X 0 := rfl
  have Z1 : Z 1 = X 1 := rfl
  have Z2 : Z 2 = X 2 := rfl
  have Z3 : Z 3 = X 3 := rfl
  have far (i : ℕ) (hi : 4 ≤ i) : Z i = Y (i-4) := if_neg (by omega)
  refine ⟨fun _ _ ij _ => joinedChart_strict Xinc Yinc sep ij,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with old | last
  · rcases List.mem_append.mp old with oldBase | path
    · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at oldBase
      rcases oldBase with rfl | rfl
      · change Fact [Z 0,Z 1,Z 2] 1
        simpa only [Z0,Z1,Z2] using firstBase_of_windows Xinc main
      · change Fact [Z 0,Z 1,Z 2,Z 3] 1
        simpa only [Z0,Z1,Z2,Z3] using secondBase_of_windows Xinc main (by decide)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp path
      obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hj
      have low : 3 ≤ j := by omega
      have up : j ≤ b+4 := by omega
      by_cases root : j = 3
      · rw [root]
        change Fact [Z 0,Z 1,Z 2,Z 3,Z 4] 2
        have h := pull_to Xinc Yinc sep branch rootLabels 2 (j:=0)
          (Nat.zero_le _) terminalRoot
        change Fact [X 0,X 1,X 2,X 3,Y (0+0)] 2 at h
        simpa only [Z0,Z1,Z2,Z3,far 4 (by decide)] using h
      · have nzero : j-1 ≠ 0 := by omega
        simp only [spineRow,if_neg root,nodeRow,if_neg nzero]
        change Fact [Z 0,Z 1,Z 2,Z (j-1),Z j,Z (j+1)] 3
        by_cases first : j = 4
        · rw [first]
          have h := pull_to Xinc Yinc sep branch edgeLabels 3 (j:=0)
            (Nat.zero_le _) terminalEdge
          change Fact [X 0,X 1,X 2,X 3,Y (0+0),Y (0+1)] 3 at h
          simpa only [Z0,Z1,Z2,Z3,far 4 (by decide),far 5 (by decide)] using h
        · have h := pull_to Xinc Yinc sep branch innerLabels 3 (j:=j-5)
            (by omega) terminalInner
          change Fact [X 0,X 1,X 2,Y (j-5+0),Y (j-5+1),Y (j-5+2)] 3 at h
          rw [Z0,Z1,Z2,far (j-1) (by omega),far j (by omega),far (j+1) (by omega),
            show j-1-4=j-5+0 by omega,show j-4=j-5+1 by omega,
            show j+1-4=j-5+2 by omega]
          exact h
  · obtain rfl := List.mem_singleton.mp last
    change Fact [Z 2,Z 3,Z (b+4),Z (b+4+1),Z (b+4+2)] 2
    rw [Z2,Z3,far _ (by omega),far _ (by omega),far _ (by omega),
      show b+4-4=b by omega,show b+4+1-4=b+1 by omega,show b+4+2-4=b+2 by omega,
      y0,y1,y2]
    exact fact_of_three_windows Xinc main (xs := [2,3,4,5,6]) (l:=2)
      (a:=2) (p:=4) (q:=5) (r:=6) (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)

theorem movingSpine_wide_images_of_branches {X Y : ℕ → Ω} {b : ℕ}
    (Xinc : StrictMono X) (Yinc : StrictMono Y) (sep : X 3 < Y 0)
    (main : ∀ i ≤ 6, Strip X i 1 (i+2) true)
    (branch : ∀ j < b, SpareWindow Y j)
    (shared : ∀ i ≤ 2, Y (b+i) = X (4+i)) :
    ∃ Q θ, M (movingSpine (b+4)) = some Q ∧
      Q[2*(b+4)-2]? = some (List.range (2*(b+4)+1),b+4) ∧
      Cert system Q θ ∧ θ (Q.length+1) < X 6 := by
  obtain ⟨Q,θ,call,wide,C,lower⟩ := movingSpine_certified (k:=b+4) (by omega)
    (movingSpine_seed_of_branches Xinc Yinc sep main branch shared)
  refine ⟨Q,θ,call,wide,C,?_⟩
  have top : joinedChart X Y (b+4+2) = X 6 := by
    rw [joinedChart,if_neg (by omega),show b+4+2-4=b+2 by omega]
    exact shared 2 (by decide)
  rwa [top] at lower

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.movingSpine_seed_of_branches
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.movingSpine_wide_images_of_branches
