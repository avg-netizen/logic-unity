import LogicUnity.CrossRepo.ImageCoreCofinalLiftMinimal

/-!
# Signed copying of successive finite charts over arbitrary low parameters

A finite diagram is full if every shaped row is true. For blocks in
increasing order, the absence of a triple across a cut excludes every
nontrivial mixed row across that cut. Choosing the first block at a
least positive realization prevents any new row at later roofs. This
gives signed copies of any finite concatenation of separated full
blocks, together with all prescribed positive facts over the low part.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreEscapeBandAndSignedLimit

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z : Ω} {zs : List Ω} {l : ℕ}
variable {F G H L R : Finset Ω} {f g h : Ω → Ω}

def Full (G : Finset Ω) : Prop :=
  ∀ zs l, (∀ x ∈ zs, x ∈ G) → ShapedFacts.Shape zs l → Fact zs l

def Before (L R : Finset Ω) : Prop := ∀ x ∈ L, ∀ y ∈ R, x < y

def Separate (L R : Finset Ω) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L ∪ R, ∀ z ∈ R, ¬ Fact [x,y,z] 1

def Good (d : Ω) (F G : Finset Ω) : Prop :=
  ∀ b < d, ∃ f, PosCopy d (F ∪ G) f ∧ Copy d G f ∧
    (∀ x ∈ G, b < f x ∧ f x < d) ∧ Ended G f

theorem full_good (k : PosCoreI d) (low : ∀ x ∈ F, x < d) (high : ∀ x ∈ G, d ≤ x)
    (full : Full G) : Good d F G := by
  intro b v
  obtain ⟨f,u,t,e,_⟩ := ended_over k b v low high
  have q := posCopy_mono_subset u (Finset.subset_union_right (s₁:=F) (s₂:=G))
  exact ⟨f,u,⟨q.1,q.2.1,fun xs m sub => ⟨q.2.2 xs m sub,
    fun h => full xs m sub ((shape_map_iff_of_strictMonoOn q.1 sub).mpr (fact_shape h))⟩⟩,
    t,e⟩

omit [WellFoundedLT Ω] in
theorem endpoints (pw : zs.Pairwise (· < ·)) (ne : zs ≠ [])
    (ord : Before L R) (sub : ∀ x ∈ zs, x ∈ L ∪ R)
    (jl : ∃ x ∈ zs, x ∈ L) (jr : ∃ x ∈ zs, x ∈ R) :
    zs[0]'(List.length_pos_iff.mpr ne) ∈ L ∧ zs.getLast ne ∈ R := by
  obtain ⟨x,hx,v⟩ := jl
  obtain ⟨y,hy,w⟩ := jr
  obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,n,rfl⟩ := List.mem_iff_getElem.mp hy
  refine ⟨(Finset.mem_union.mp (sub _ (List.getElem_mem _))).resolve_right
    (fun t => (low_of_at pw m (Nat.zero_le _) le_rfl).not_gt (ord _ v _ t)),?_⟩
  have l : zs[j] ≤ zs.getLast ne := by
    rw [List.getLast_eq_getElem ne]
    rcases (Nat.le_sub_one_of_lt n).lt_or_eq with e|e
    · exact (List.pairwise_iff_getElem.mp pw _ _ _ _ e).le
    subst j; exact le_rfl
  exact (Finset.mem_union.mp (sub _ (List.getLast_mem ne))).resolve_left
    (fun t => l.not_gt (ord _ t _ w))

theorem Separate.no_mixed (sep : Separate L R) (ord : Before L R)
    (sub : ∀ x ∈ zs, x ∈ L ∪ R)
    (jl : ∃ x ∈ zs, x ∈ L) (jr : ∃ x ∈ zs, x ∈ R)
    (len : l+2 ≤ zs.length) : ¬ Fact zs l := by
  intro v
  have ne : zs ≠ [] := by intro e; simp [e] at len
  obtain ⟨s,t⟩ := endpoints (fact_shape v).1 ne ord sub jl jr
  exact sep _ s _ (sub _ (List.getElem_mem (by omega))) _ t
    (pivot_triple v len (List.getLast?_eq_some_getLast ne))

theorem Ended.no_mixed (e : Ended L f) (ord : Before L R)
    (sub : ∀ x ∈ zs, x ∈ L ∪ R)
    (jl : ∃ x ∈ zs, x ∈ L) (jr : ∃ x ∈ zs, x ∈ R)
    (len : l+2 ≤ zs.length) (pw : zs.Pairwise (· < ·))
    (left : ∀ x ∈ L, h x = f x) (up : ∀ x ∈ L, ∀ y ∈ R, f x < h y) :
    ¬ Fact (zs.map h) l := by
  intro u
  have ne : zs ≠ [] := by intro q; simp [q] at len
  obtain ⟨s,t⟩ := endpoints pw ne ord sub jl jr
  have l' : l+2 ≤ (zs.map h).length := by simpa using len
  have top : (zs.map h).getLast? = some (h (zs.getLast ne)) := by
    rw [List.getLast?_map,List.getLast?_eq_some_getLast ne]; rfl
  have q := pivot_triple u l' top
  rw [List.getElem_map,left _ s] at q
  exact e _ s _ (fun _ m => up _ m _ t) _ q

theorem copy_union (ord : Before L R) (sep : Separate L R)
    (cl : Copy d L f) (cr : Copy d R g) (e : Ended L f)
    (left : ∀ x ∈ L, h x = f x) (right : ∀ x ∈ R, h x = g x)
    (up : ∀ x ∈ L, ∀ y ∈ R, f x < g y) : Copy d (L ∪ R) h := by
  have mono : ∀ x ∈ L ∪ R, ∀ y ∈ L ∪ R, x < y → h x < h y := by
    intro x hx y hy t
    rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
    · rw [left _ i,left _ j]; exact cl.1 _ i _ j t
    · rw [left _ i,right _ j]; exact up _ i _ j
    · exact (t.not_ge (ord _ j _ i).le).elim
    rw [right _ i,right _ j]; exact cr.1 _ i _ j t
  refine ⟨mono,?_,?_⟩
  · intro x hx t
    rcases Finset.mem_union.mp hx with i|i
    · exact (left _ i).trans (cl.2.1 _ i t)
    exact (right _ i).trans (cr.2.1 _ i t)
  intro xs m sub
  by_cases u : ∀ x ∈ xs, x ∈ L
  · rw [List.map_congr_left (g:=f) (fun x i => left _ (u x i))]
    exact cl.2.2 _ _ u
  by_cases v : ∀ x ∈ xs, x ∈ R
  · rw [List.map_congr_left (g:=g) (fun x i => right _ (v x i))]
    exact cr.2.2 _ _ v
  push Not at u v
  obtain ⟨x,i,k⟩ := u
  obtain ⟨y,j,l⟩ := v
  have jl : ∃ x ∈ xs, x ∈ L := ⟨y,j,(Finset.mem_union.mp (sub y j)).resolve_right l⟩
  have jr : ∃ x ∈ xs, x ∈ R := ⟨x,i,(Finset.mem_union.mp (sub x i)).resolve_left k⟩
  rcases lt_or_ge xs.length (m+2) with w|w
  · rw [fact_iff_shape_of_len_lt w,fact_iff_shape_of_len_lt (by simpa using w)]
    exact shape_map_iff_of_strictMonoOn mono sub
  apply iff_of_false (sep.no_mixed ord sub jl jr w)
  intro t
  have pw := ((shape_map_iff_of_strictMonoOn mono sub).mpr (fact_shape t)).1
  exact e.no_mixed ord sub jl jr w pw left
    (fun a ha b hb => (up a ha b hb).trans_eq (right _ hb).symm) t

theorem pos_congr (k : PosCopy d F f) (e : ∀ x ∈ F, h x = f x) :
    PosCopy d F h := by
  refine ⟨?_,fun _ hx v => (e _ hx).trans (k.2.1 _ hx v),?_⟩
  · intro x hx y hy t
    rw [e x hx,e y hy]
    exact k.1 x hx y hy t
  intro xs m sub v
  rw [List.map_congr_left (g:=f) (fun x i => e _ (sub x i))]
  exact k.2.2 xs m sub v

/-- Interaction with an old finite set can be verified independently
for the two new pieces, once their joint diagram is preserved. -/
theorem pos_join (s : Stopped d) (low : ∀ x ∈ F, x < d)
    (high : ∀ x ∈ L ∪ R, d ≤ x)
    (k : PosCopy d (L ∪ R) h) (u : PosCopy d (F ∪ L) h)
    (v : PosCopy d (F ∪ R) h) : PosCopy d (F ∪ (L ∪ R)) h := by
  have mono : ∀ x ∈ F ∪ (L ∪ R), ∀ y ∈ F ∪ (L ∪ R), x < y → h x < h y := by
    intro x hx y hy t
    rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
    · exact u.1 x (Finset.mem_union_left _ i) y (Finset.mem_union_left _ j) t
    · rcases Finset.mem_union.mp j with w|w
      · exact u.1 x (Finset.mem_union_left _ i) y (Finset.mem_union_right _ w) t
      exact v.1 x (Finset.mem_union_left _ i) y (Finset.mem_union_right _ w) t
    · exact ((low _ j).trans_le (high _ i)).not_gt t |>.elim
    exact k.1 _ i _ j t
  refine ⟨mono,?_,?_⟩
  · intro x hx t
    exact u.2.1 _ (Finset.mem_union_left _
      ((Finset.mem_union.mp hx).resolve_right (fun m => t.not_ge (high _ m)))) t
  intro zs l sub a
  by_cases q : ∀ x ∈ zs, x ∈ L ∪ R
  · exact k.2.2 _ _ q a
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape a))
  push Not at q
  obtain ⟨x,i,j⟩ := q
  have p := Stopped.below s a n ⟨x,i,low _ ((Finset.mem_union.mp (sub _ i)).resolve_right j)⟩
  have all (z) (w : z ∈ zs.dropLast) : z ∈ F :=
    (Finset.mem_union.mp (sub _ (List.mem_of_mem_dropLast w))).resolve_right
      (fun e => (p _ w).not_ge (high _ e))
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have cover (T : Finset Ω) (e : zs.getLast ne ∈ F ∪ T) : ∀ z ∈ zs, z ∈ F ∪ T := by
    intro z hz
    rw [← List.dropLast_append_getLast ne] at hz
    rcases List.mem_append.mp hz with m|m
    · exact Finset.mem_union_left _ (all _ m)
    rwa [List.mem_singleton.mp m]
  rcases Finset.mem_union.mp (sub _ (List.getLast_mem ne)) with w|w
  · exact u.2.2 _ _ (cover L (Finset.mem_union_left _ w)) a
  rcases Finset.mem_union.mp w with m|m
  · exact u.2.2 _ _ (cover L (Finset.mem_union_right _ m)) a
  exact v.2.2 _ _ (cover R (Finset.mem_union_right _ m)) a

theorem Good.join (s : Stopped d) (low : ∀ x ∈ F, x < d)
    (high : ∀ x ∈ L ∪ R, d ≤ x)
    (ord : Before L R) (sep : Separate L R)
    (gl : Good d F L) (gr : Good d F R) : Good d F (L ∪ R) := by
  classical
  intro b v
  obtain ⟨f,al,cl,bl,el⟩ := gl b v
  let A := insert b (L.image f)
  have ne : A.Nonempty := ⟨b,Finset.mem_insert_self _ _⟩
  let t := A.max' ne
  have td : t < d := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with e|w
    · exact e.trans_lt v
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp w
    exact e.symm.trans_lt (bl _ hx).2
  obtain ⟨g,ar,cr,br,er⟩ := gr t td
  let h (x) := if x ∈ R then g x else f x
  have left (x) (i : x ∈ L) : h x = f x := if_neg fun j => (ord x i x j).false
  have right (x) (i : x ∈ R) : h x = g x := if_pos i
  have up (x) (i : x ∈ L) (y) (j : y ∈ R) : f x < g y :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f i))).trans_lt (br y j).1
  have cp := copy_union ord sep cl cr el left right up
  refine ⟨h,pos_join s low high (posCopy_of_copy cp)
    (pos_congr al ?_) (pos_congr ar ?_),cp,?_,?_⟩
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · exact if_neg fun q => (low _ j).not_ge (high x (Finset.mem_union_right _ q))
    exact left _ j
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · have u : x ∉ R := fun q => (low _ j).not_ge (high x (Finset.mem_union_right _ q))
      exact (if_neg u).trans ((al.2.1 _ (Finset.mem_union_left _ j) (low _ j)).trans
        (ar.2.1 _ (Finset.mem_union_left _ j) (low _ j)).symm)
    exact right _ j
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · rw [left x j]; exact bl x j
    rw [right x j]
    exact ⟨(A.le_max' _ (Finset.mem_insert_self b _)).trans_lt (br _ j).1,(br _ j).2⟩
  intro x i z t'
  rcases Finset.mem_union.mp i with j|j
  · rw [left x j]
    exact el _ j _ (fun y m => (left y m).symm.trans_lt (t' _ (Finset.mem_union_left _ m)))
  rw [right x j]
  exact er _ j _ (fun y m => (right y m).symm.trans_lt (t' _ (Finset.mem_union_right _ m)))

inductive Charts : Finset Ω → Prop
  | full {G : Finset Ω} : Full G → Charts G
  | join {L R : Finset Ω} : Before L R → Separate L R → Charts L → Charts R → Charts (L ∪ R)

theorem Charts.good (k : PosCoreI d) (s : Stopped d) (low : ∀ x ∈ F, x < d)
    (high : ∀ x ∈ G, d ≤ x) (h : Charts G) : Good d F G := by
  induction h with
  | full v => exact full_good k low high v
  | join u v _ _ il ir =>
    exact Good.join s low high u v (il fun _ hx => high _ (Finset.mem_union_left _ hx))
      (ir fun _ hx => high _ (Finset.mem_union_right _ hx))

theorem Good.not_highLoss (t : b < d) (low : ∀ x ∈ F, x < d)
    (h : Good d F G) : ¬ HighLoss d F G := by
  intro v
  obtain ⟨f,p,q,e,_⟩ := h b t
  apply (no_add_iff (posCopy_of_copy q)).mpr q
  apply v.2.2 _ p
  intro x hx
  rcases Finset.mem_union.mp hx with i|i
  · exact (p.2.1 _ (Finset.mem_union_left _ i) (low _ i)).trans_lt (low _ i)
  exact (e _ i).2

theorem small_charts (k : G.card ≤ 3) : Charts G := by
  classical
  by_cases h : Full G
  · exact .full h
  unfold Full at h
  push Not at h
  obtain ⟨xs,m,v,s,n⟩ := h
  have e : m+2 ≤ xs.length := le_of_not_gt fun w =>
    n ((fact_iff_shape_of_len_lt w).mpr s)
  have sub : xs.toFinset ⊆ G := fun _ hx => v _ (List.mem_toFinset.mp hx)
  have len := List.toFinset_card_of_nodup (s.1.imp ne_of_lt)
  have l' := Finset.card_le_card sub
  have u := s.2.1
  have a : m = 1 := by omega
  have q : xs.length = 3 := by omega
  have g : xs.toFinset = G := Finset.eq_of_subset_of_card_le sub (by omega)
  subst m
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, xs = [x,y,z] := by
    match xs with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at q
  have pw := s.1
  simp at pw
  obtain ⟨⟨xy,xz⟩,yz⟩ := pw
  have cut : G = ({x} : Finset Ω) ∪ {y,z} := by
    ext p
    rw [← g]
    simp [or_left_comm]
  rw [cut]
  have tiny (T : Finset Ω) (w : T.card < 3) : Charts T := by
    apply Charts.full
    intro ys l t hs
    have j : ys.toFinset ⊆ T := fun _ hx => t _ (List.mem_toFinset.mp hx)
    have le := Finset.card_le_card j
    rw [List.toFinset_card_of_nodup (hs.1.imp ne_of_lt)] at le
    exact (fact_iff_shape_of_len_lt (by have := hs.2.1; omega)).mpr hs
  refine .join (by simp [Before,xy,xz]) ?_ (tiny _ (by simp))
    (tiny _ (by simp [yz.ne]))
  intro p hp b hb c hc f
  rw [Finset.mem_singleton.mp hp] at f
  obtain ⟨xb,bc⟩ := triple_shape f
  simp at hb hc
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | exact n f | exact (lt_irrefl _ xb) | exact (lt_irrefl _ bc) |
      exact (lt_asymm yz bc)

def Linked (G : Finset Ω) : Prop :=
  ∀ L R : Finset Ω, G = L ∪ R → L.Nonempty → R.Nonempty → Before L R →
    ∃ x ∈ L, ∃ y ∈ G, ∃ z ∈ R, Fact [x,y,z] 1

theorem bad_component (k : PosCoreI d) (s : Stopped d) (low : ∀ x ∈ F, x < d)
    (high : ∀ x ∈ G, d ≤ x) (bad : ¬ Good d F G) :
    ∃ H ⊆ G, 4 ≤ H.card ∧ Linked H ∧ ¬ Full H ∧ ¬ Good d F H := by
  classical
  let P (n : ℕ) := ∃ H ⊆ G, H.card = n ∧ ¬ Good d F H
  have e : ∃ n, P n := ⟨_,G,Finset.Subset.refl _,rfl,bad⟩
  obtain ⟨H,u,w,t⟩ := Nat.find_spec e
  have h (x) (hx : x ∈ H) := high x (u hx)
  have min (T : Finset Ω) (j : T ⊆ H) (b : T.card < H.card) : Good d F T := by
    by_contra v
    exact b.not_ge (w.trans_le (Nat.find_min' e ⟨T,j.trans u,rfl,v⟩))
  have nc : ¬ Charts H := fun a => t (Charts.good k s low h a)
  refine ⟨H,u,by by_contra! q; exact nc (small_charts (by omega)),?_,
    fun v => nc (.full v),t⟩
  intro L R eq i j m
  subst H
  by_contra! no
  have dis : Disjoint L R := Finset.disjoint_left.mpr fun x a b => (m x a x b).false
  have c := Finset.card_union_of_disjoint dis
  have a := Finset.card_pos.mpr i
  have b := Finset.card_pos.mpr j
  exact t (Good.join s low h m no (min L Finset.subset_union_left (by omega))
    (min R Finset.subset_union_right (by omega)))

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem charts_no_loss (h : Charts G) : ¬ HighLoss D F G := by
  intro bad
  have k := h.good (leastPosCoreI_posCoreI reg) ((least_blocks reg).stopped reg) bad.1 bad.2.1
  exact k.not_highLoss ((botI_lt_posStageOneI reg).trans_le
    (posStageOneI_le_leastPosCoreI reg)) bad.1 bad

theorem charts_signed (h : Charts G) (v : ∀ x ∈ G, D ≤ x) (t : b < D) :
    ∃ f, Copy (botI reg) G f ∧ (∀ x ∈ G, b < f x ∧ f x < D) ∧ Ended G f := by
  obtain ⟨f,_,k,r,e⟩ := h.good (F:=∅) (leastPosCoreI_posCoreI reg)
    ((least_blocks reg).stopped reg) (by simp) v b t
  exact ⟨f,⟨k.1,fun _ _ q => ((botI_le reg _).not_gt q).elim,k.2.2⟩,r,e⟩

theorem highLoss_component (k : HighLoss D F G) :
    ∃ H ⊆ G, 4 ≤ H.card ∧ Linked H ∧ ¬Full H ∧ ¬Good D F H := by
  exact bad_component (leastPosCoreI_posCoreI reg) ((least_blocks reg).stopped reg)
    k.1 k.2.1 (fun h => h.not_highLoss ((botI_lt_posStageOneI reg).trans_le
      (posStageOneI_le_leastPosCoreI reg)) k.1 k)

theorem highLoss_four (k : HighLoss D F G) : 4 ≤ G.card := by
  obtain ⟨_,u,v,_⟩ := highLoss_component reg k
  exact v.trans (Finset.card_le_card u)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.charts_no_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.charts_signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.highLoss_component
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.highLoss_four
