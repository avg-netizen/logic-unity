import LogicUnity.CrossRepo.ImageCoreCofinalLiftDouble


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
# Lifting through two final points

A pin from b to c moves the pair consisting of b and its successor
up to c and its successor. Reflection uses the pin as a retraction.
The interval in which requests are made lies below b and stays fixed.
A response may end at b, and its image is still a valid response.
-/

open CompletionLos (Keeps answer_iff kList_map fList_map)
variable {ys us : List Ω}

structure Rise (b c p q : Ω) (f : Ω → Ω) : Prop where
  pin : Pin b c
  left : b ⋖ p
  right : c ⋖ q
  fix : ∀ x < b, f x = x
  first : f b = c
  last : f p = q

namespace Rise
variable (k : Rise b c p q f)

include k

theorem lower (e : x < p) : f x < q := by
  have u := le_of_not_gt fun t => k.left.2 t e
  rcases u.lt_or_eq with t|t
  · rw [k.fix _ t]; exact t.trans (k.pin.lt.trans k.right.1)
  rw [t,k.first]; exact k.right.1

theorem strict (u : x < y) (v : y ≤ p) : f x < f y := by
  rcases v.lt_or_eq with e|e
  · have t := le_of_not_gt fun r => k.left.2 r e
    rw [k.fix _ (u.trans_le t)]
    rcases t.lt_or_eq with l|l
    · rw [k.fix _ l]; exact u
    rw [l,k.first]; exact (u.trans_eq l).trans k.pin.lt
  rw [e,k.last]; exact k.lower (u.trans_eq e)

theorem keeps (u : ∀ x ∈ xs, x ≤ p) : Keeps xs f := by
  intro x i y j
  refine ⟨fun l => k.strict l (u _ j),?_⟩
  intro h
  rcases lt_trichotomy x y with l|l|l
  · exact l
  · exact (h.ne (congrArg f l)).elim
  exact (h.not_ge (k.strict l (u _ i)).le).elim

theorem preserves (low : ∀ x ∈ zs, x < p) (h : Fact zs l) : Fact (zs.map f) l := by
  have le (x) (i : x ∈ zs.toFinset) : x ≤ b :=
    le_of_not_gt fun t => k.left.2 t (low _ (List.mem_toFinset.mp i))
  obtain ⟨g,v,u,_⟩ := raise_top k.pin.reach le
  have eq : zs.map f = zs.map g := by
    apply List.map_congr_left
    intro x i
    have j := List.mem_toFinset.mpr i
    rcases (le x j).lt_or_eq with e|e
    · exact (k.fix _ e).trans (v.2.1 _ j e).symm
    rw [e,k.first,u]
  rw [eq]
  exact v.2.2 _ _ (fun _ i => List.mem_toFinset.mpr i) h

/-- If the two images are unpinned, the new reflection is vacuous.
With a nontrivial shift, its head lies strictly below b, so fixing
low parameters survives the composition. -/
theorem reflect (t : Refl (BelowR Fact p) xs p l) (low : ∀ x ∈ xs, x < p)
    (pw : xs.Pairwise (· < ·)) (l0 : 0 < l) :
    Refl (BelowR Fact q) (xs.map f) q l := by
  intro F lim
  by_cases short : xs.length ≤ l
  · refine ⟨id,fun _ _ _ _ v => v,fun _ _ _ => rfl,?_,fun _ _ u _ => by simpa using u⟩
    intro i x y _ e
    simp [List.getElem?_eq_none (by simp; omega : (xs.map f).length ≤ i+l)] at e
  have le (x) (i : x ∈ F) := le_of_not_gt fun h => k.right.2 h (lim _ i)
  obtain ⟨g,w,gc,m⟩ := k.pin.test le
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem g i
  have bound (x) (i : x ∈ F.image g) : x < p := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (m _ j).trans_lt k.left.1
  obtain ⟨h,hb,v,j,pin,r⟩ := bounded_refl low t bound
  have bot (x) (i : x ∈ xs) (y) (e : y < x) : y < b :=
    e.trans_le (le_of_not_gt fun z => k.left.2 z (low _ i))
  have lo (x) (i : x ∈ F) (u : ∀ y ∈ xs.map f, x < y) : x < b := by
    have d := List.pairwise_iff_getElem.mp pw 0 l (by omega) (by omega) l0
    have s := bot _ (List.getElem_mem _) _ d
    have e := u _ (List.mem_map_of_mem (f:=f) (List.getElem_mem (l:=xs) (n:=0) (by omega)))
    rw [k.fix _ s] at e
    exact e.trans s
  refine ⟨h ∘ g,fun _ i _ a z => v _ (sub _ i) _ (sub _ a) (w.1 _ i _ a z),?_,?_,?_⟩
  · intro x i u
    have e := lo x i u
    have gx := w.2.1 _ i e
    refine (j _ (sub _ i) ?_).trans gx
    intro y a
    rw [gx]
    rcases (le_of_not_gt fun z => k.left.2 z (low _ a)).lt_or_eq with r|r
    · exact (u _ (List.mem_map_of_mem a)).trans_eq (k.fix _ r)
    exact e.trans_eq r.symm
  · intro i x y ix iy iyF
    simp only [List.getElem?_map,Option.map_eq_some_iff] at ix iy
    obtain ⟨u,w₁,rfl⟩ := ix
    obtain ⟨z,w₂,rfl⟩ := iy
    have uz : u < z := by
      rw [List.getElem?_eq_some_iff] at w₁ w₂
      obtain ⟨a,rfl⟩ := w₁
      obtain ⟨d,rfl⟩ := w₂
      exact List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
    have zxs := List.mem_of_getElem? w₂
    have gz : g (f z) = z := by
      rcases (le_of_not_gt fun r => k.left.2 r (low _ zxs)).lt_or_eq with e|e
      · exact (w.2.1 _ iyF ((k.fix _ e).trans_lt e)).trans (k.fix _ e)
      rw [e,k.first,gc]
    rw [k.fix _ (bot _ zxs _ uz),Function.comp_apply]
    exact pin _ _ _ w₁ (by rw [gz]; exact w₂) (sub _ iyF)
  intro ys n u onF
  have onG (x) (i : x ∈ ys.map g) : x ∈ F.image g := by
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp i
    exact sub _ (onF _ a)
  refine ⟨by simpa only [List.map_map] using r _ _ (w.2.2 _ _ onF u.1) onG,?_⟩
  intro z e
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  have pq : p < q :=
    (le_of_not_gt fun y => k.left.2 k.pin.lt y).trans_lt k.right.1
  exact (hb _ (sub _ (onF _ i))).trans pq

theorem basic (h : Fact zs l) (last : zs.getLast? = some p) :
    Basic (BelowR Fact q) q (zs.map f) l := by
  obtain ⟨⟨s,t,u⟩,_⟩ := fact_unfold last h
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
  refine ⟨(z.shape (fun _ => id) l).mpr s,?_,?_⟩
  · rw [← List.map_dropLast]
    exact k.reflect t low (s.1.sublist (List.dropLast_sublist _)) s.2.1
  intro l3 n
  obtain ⟨a,r⟩ := u l3 (by simpa using n)
  rw [← List.map_drop]
  refine ⟨(z.shape (fun _ i => List.mem_of_mem_drop i) 1).mpr a,?_⟩
  rw [← List.map_dropLast]
  apply k.reflect r _ (a.1.sublist (List.dropLast_sublist _)) a.2.1
  intro x i
  rw [List.dropLast_drop_eq_drop_dropLast] at i
  exact low _ (List.mem_of_mem_drop i)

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
  have d : zs[l]'(by omega) < zs[l+1]'(by omega) :=
    List.pairwise_iff_getElem.mp (fact_shape h).1 _ _ _ _ (by omega)
  have i : zs[l+1]'(by omega) ∈ zs.dropLast := by
    have e := List.getElem_mem (l:=zs.dropLast) (n:=l+1) (by simp; omega)
    simpa using e
  have t := d.trans_le (le_of_not_gt fun e => k.left.2 e (low _ i))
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
    exact ((lu _ e).trans k.left.1).le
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

end Rise

theorem Pin.rise (h : Pin b c) (t : b ⋖ p) (u : c ⋖ q) : ∃ f, Rise b c p q f := by
  let f (x) := if x = b then c else if x = p then q else x
  exact ⟨f,h,t,u,fun x j => by simp [f,j.ne,(j.trans t.1).ne],by simp [f],
    by simp [f,t.1.ne']⟩

variable (reg : Reg Ω)

include reg in
theorem Double.tree (v : Double a c) (h : Pin b c) (u : a < b) : Double a b := by
  have e := run_cov reg b 1
  have t := run_cov reg b 0
  have r := run_cov reg a 0
  have s := run_cov reg c 0
  obtain ⟨f,k⟩ := h.rise t s
  apply (double_iff reg).mpr
  refine (triple_iff u (t.1.trans e.1)).mpr ?_
  intro F _ low
  have lim (x) (i : x ∈ F) := le_of_not_gt fun l => e.2 l (low _ i)
  have upper (x) (i : x ∈ F.image f) : x ≤ run reg c 1 := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    rcases (lim y j).lt_or_eq with d|d
    · exact (k.lower d).le
    rw [d,k.last]
  obtain ⟨g,w,gc,_,m⟩ := v.test r s upper
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have ab := le_of_not_gt fun t => r.2 u t
  exact ⟨g ∘ f,posCopy_comp u.le (k.copy lim) sub w,by simp only [Function.comp_apply,k.first,gc],
    fun _ i => (m _ (sub _ i)).trans_lt (ab.trans_lt (t.1.trans e.1))⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Rise.carries
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Rise.copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Double.tree
