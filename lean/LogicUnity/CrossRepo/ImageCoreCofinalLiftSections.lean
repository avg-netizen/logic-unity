import LogicUnity.CrossRepo.ImageCoreCofinalLiftCompletionCuts


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Positive sections with a finite retraction on every test

A section already preserves facts below its last point. To move a
fact at the last point, first retract a finite test, use the old
reflection and apply the section again. The head lies in the fixed
part. For completion rows the pivot must also lie in the fixed part.
-/

open CompletionLos (Keeps answer_iff kList_map fList_map)
variable {ys us : List Ω}

structure Section (b p q : Ω) (f : Ω → Ω) : Prop where
  le : b ≤ p
  strict : ∀ {x y : Ω}, x < y → y ≤ p → f x < f y
  fix : ∀ x < b, f x = x
  last : f p = q
  preserves : ∀ {zs l}, (∀ x ∈ zs, x < p) → Fact zs l → Fact (zs.map f) l
  pull : ∀ F : Finset Ω, (∀ x ∈ F, x < q) → ∃ g, PosCopy b F g ∧
    (∀ x ∈ F, g x < p) ∧ ∀ x < p, f x ∈ F → g (f x) = x
  blank : ∀ x, b ≤ x → ∀ y, ¬ Fact [x,y,p] 1
  low : ∀ {zs l}, Fact zs l → zs.getLast? = some p → (s : Suitable zs l) →
    zs[l]'(by have := s.1;omega) < b

namespace Section
variable (k : Section b p q f)
include k

theorem lower (e : x < p) : f x < q := (k.strict e le_rfl).trans_eq k.last
theorem keeps (u : ∀ x ∈ xs, x ≤ p) : Keeps xs f := by
  intro x i y j
  refine ⟨fun l => k.strict l (u _ j),?_⟩
  intro h
  rcases lt_trichotomy x y with l|l|l
  · exact l
  · exact (h.ne (congrArg f l)).elim
  exact (h.not_ge (k.strict l (u _ i)).le).elim

theorem reflect (h : Fact zs l) (last : zs.getLast? = some p) :
    Refl (BelowR Fact q) (zs.map f).dropLast q l := by
  rw [← List.map_dropLast]
  intro F lim
  rcases lt_or_ge zs.length (l+2) with short|n
  · refine ⟨id,fun _ _ _ _ v => v,fun _ _ _ => rfl,?_,fun _ _ u _ => by simpa using u⟩
    intro i x y _ e
    rw [List.getElem?_eq_none (by simp; omega : (zs.dropLast.map f).length ≤ i+l)] at e
    contradiction
  have head : zs[0]'(by omega) < b :=
    lt_of_not_ge fun t => k.blank _ t _ (pivot_triple h n last)
  have hi : zs[0]'(by omega) ∈ zs.dropLast := by
    have e := List.getElem_mem (l:=zs.dropLast) (n:=0) (by simp; omega)
    simpa using e
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have eq : zs.dropLast ++ [p] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have low := before_last (xs:=zs.dropLast) (l:=l) (d:=p) (by rwa [eq])
  obtain ⟨g,w,t,inv⟩ := k.pull _ lim
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem g i
  have bound (x) (i : x ∈ F.image g) : x < p := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact t _ j
  obtain ⟨r,hb,v,j,pin,u⟩ := bounded_refl low (fact_unfold last h).1.2.1 bound
  refine ⟨f ∘ r ∘ g,fun _ i _ a z => k.strict (v _ (sub _ i) _ (sub _ a)
    (w.1 _ i _ a z)) (hb _ (sub _ a)).le,?_,?_,?_⟩
  · intro x i l
    have e := ((l _ (List.mem_map_of_mem hi)).trans_eq (k.fix _ head)).trans head
    have gx := w.2.1 _ i e
    have rx : r (g x) = x := by
      refine (j _ (sub _ i) ?_).trans gx
      intro y a
      rw [gx]
      rcases lt_or_ge y b with m|m
      · exact (l _ (List.mem_map_of_mem a)).trans_eq (k.fix _ m)
      exact e.trans_le m
    simp only [Function.comp_apply,rx,k.fix _ e]
  · intro i x y ix iy iyF
    simp only [List.getElem?_map,Option.map_eq_some_iff] at ix iy
    obtain ⟨a,w₁,rfl⟩ := ix
    obtain ⟨z,w₂,rfl⟩ := iy
    have gz := inv _ (low _ (List.mem_of_getElem? w₂)) iyF
    have r' := pin _ _ _ w₁ (by rw [gz]; exact w₂) (sub _ iyF)
    exact congrArg f r'
  intro ys m a onF
  have onG (x) (i : x ∈ ys.map g) : x ∈ F.image g := by
    obtain ⟨y,e,rfl⟩ := List.mem_map.mp i
    exact sub _ (onF _ e)
  have onR (x) (i : x ∈ (ys.map g).map r) : x < p := by
    obtain ⟨y,e,rfl⟩ := List.mem_map.mp i
    exact hb _ (onG _ e)
  have kept := k.preserves onR (u _ _ (w.2.2 _ _ onF a.1) onG)
  refine ⟨by simpa only [List.map_map] using kept,?_⟩
  intro z e
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact k.lower (hb _ (sub _ (onF _ i)))

theorem basic (h : Fact zs l) (last : zs.getLast? = some p) :
    Basic (BelowR Fact q) q (zs.map f) l := by
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have eq : zs.dropLast ++ [p] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have low := before_last (xs:=zs.dropLast) (l:=l) (d:=p) (by rwa [eq])
  have lim (x) (i : x ∈ zs) : x ≤ p := by
    rw [← eq] at i
    exact (List.mem_append.mp i).elim (fun j => (low _ j).le)
      (fun j => (List.mem_singleton.mp j).le)
  have z := k.keeps lim
  refine ⟨(z.shape (fun _ => id) l).mpr (fact_shape h),k.reflect h last,?_⟩
  intro l3 n
  have len : zs.length = 6 := by simpa using n
  obtain ⟨a,r⟩ := (fact_unfold last h).1.2.2 l3 len
  have lt : (zs.drop 3).getLast? = some p := by
    rw [List.getLast?_drop,if_neg (by omega),last]
  have ptr := fact_of_basic (l:=1) lt ⟨a,r,by omega⟩ (by simp [Suitable])
  rw [← List.map_drop]
  exact ⟨(z.shape (fun _ i => List.mem_of_mem_drop i) 1).mpr a,k.reflect ptr lt⟩
theorem requests (h : Fact zs l) (last : zs.getLast? = some p)
    (s : Suitable zs l) (r : ReqAt (zs.map f) l us) :
    us.map f = us ∧ ReqAt zs l us := by
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have eq : zs.dropLast ++ [p] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have low := before_last (xs:=zs.dropLast) (l:=l) (d:=p) (by rwa [eq])
  have len := s.1
  have num := s.2
  have t := k.low h last s
  have j : f (zs[l]'(by omega)) ∈ (zs.map f).drop l := by
    have e := List.getElem_mem (l:=(zs.map f).drop l) (n:=0) (by simp; omega)
    simpa using e
  have lu (x) (i : x ∈ us) := (((r.2.2 _ i).2 _ j).trans_eq (k.fix _ t)).trans t
  have w : us.map f = us :=
    (List.map_congr_left (g:=id) (fun x a => k.fix _ (lu _ a))).trans (List.map_id _)
  have lim (x) (i : x ∈ zs ++ us) : x ≤ p := by
    rcases List.mem_append.mp i with e|e
    · rw [← eq] at e
      exact (List.mem_append.mp e).elim (fun j => (low _ j).le)
        (fun j => (List.mem_singleton.mp j).le)
    exact (lu _ e).le.trans k.le
  exact ⟨w,((k.keeps lim).reqAt (xs:=zs) (us:=us) (fun _ i => List.mem_append_left _ i)
    (fun _ i => List.mem_append_right _ i) l).mp (by rwa [w])⟩

theorem answers (h : Fact zs l) (last : zs.getLast? = some p) (s : Suitable zs l)
    (r : Answer (BelowR Fact p) zs l us ys)
    (v : Fact (fList zs us ys l) (l+us.length)) :
    Answer (BelowR Fact q) (zs.map f) l (us.map f) (ys.map f) := by
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have eq : zs.dropLast ++ [p] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have low := before_last (xs:=zs.dropLast) (l:=l) (d:=p) (by rwa [eq])
  have n : zs.dropLast.length = 2*l := by simp [s.1]
  have w : Fact (expand zs.dropLast us ys l ++ [p]) (l+us.length) := by
    rw [← final_eq n,eq]; exact v
  have lim (x) (i : x ∈ zs ++ ys) : x ≤ p := by
    rcases List.mem_append.mp i with e|e
    · rw [← eq] at e
      exact (List.mem_append.mp e).elim (fun j => (low _ j).le)
        (fun j => (List.mem_singleton.mp j).le)
    exact (before_last w _ (List.mem_append_right _ e)).le
  refine (answer_iff _ _ _ _ _).mpr ⟨((k.keeps lim).place (fun _ a => List.mem_append_left _ a)
    (fun _ a => List.mem_append_right _ a) l).mpr ((answer_iff _ _ _ _ _).mp r).1,?_⟩
  intro i hi
  rw [List.length_map] at hi
  rw [kList_map]
  have li (x) (ix : x ∈ kList zs us ys l i) : x < p := by
    have j : x ∈ kList (zs.dropLast ++ [p]) us ys l i := by rwa [eq]
    exact before_last w x (intermediate_mem n j)
  refine ⟨k.preserves li (r.2.2.2 _ hi).1,?_⟩
  intro z e
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact k.lower (li _ i)

theorem carries (h : Fact zs l) (last : zs.getLast? = some p) :
    Fact (zs.map f) l := by
  let G : Set (List Ω × ℕ) := {w | ∃ z : List Ω, w.1 = z.map f ∧
    Fact z w.2 ∧ z.getLast? = some p}
  suffices r : G ≤ Φ (BelowR Fact q) q G from
    coinduct q G r (zs.map f,l) ⟨zs,rfl,h,last⟩
  rintro ⟨_,m⟩ ⟨z,rfl,g,e⟩
  refine ⟨by rw [List.getLast?_map,e,Option.map_some,k.last],k.basic g e,?_⟩
  intro s us u
  have a : Suitable z m := ⟨by simpa using s.1,s.2⟩
  obtain ⟨w,t⟩ := k.requests g e a u
  obtain ⟨ys,v,j⟩ := (fact_unfold e g).2 a us t
  refine ⟨ys.map f,by simpa only [w] using k.answers g e a v j,
    fList z us ys m,by rw [← fList_map,w],j,?_⟩
  have rm : z.drop (2*m) ≠ [] := by
    intro d
    have l := congrArg List.length d
    simp [a.1] at l
  have n := a.1
  rw [fList,List.getLast?_append_of_ne_nil _ rm,List.getLast?_drop,if_neg (by omega),e]

theorem copy (low : ∀ x ∈ F, x ≤ p) : PosCopy b F f := by
  refine ⟨fun _ _ _ j h => k.strict h (low _ j),fun _ _ => k.fix _,?_⟩
  intro zs l sub h
  have ne : zs ≠ [] := by
    intro t
    have := (fact_shape h).2
    simp [t] at this
  have last := List.getLast?_eq_some_getLast ne
  rcases (low _ (sub _ (List.getLast_mem ne))).lt_or_eq with e|e
  · apply k.preserves _ h
    intro x i
    rw [← List.dropLast_append_getLast ne] at i
    rcases List.mem_append.mp i with j|j
    · exact (before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
        (by rwa [List.dropLast_append_getLast ne]) _ j).trans e
    exact (List.mem_singleton.mp j).trans_lt e
  rw [e] at last
  exact k.carries h last

end Section

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Section.reflect
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Section.carries
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Section.copy
