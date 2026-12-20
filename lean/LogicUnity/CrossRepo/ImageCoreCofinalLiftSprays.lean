import LogicUnity.CrossRepo.ImageCoreCofinalLiftMultiplicity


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
# Signed copies of one pair with any finite collection of roofs

Every positive multiple of the stride before the roof is also a
pivot, with the original head and roof. Thus a diagram whose only
triples are based at its first two points contains no multi-pin rows.
An earliest head with sufficiently many roofs realizes such a diagram
and excludes all unwanted signs.
-/

/-- Composing two bounded shift tests allows us to skip a pin. -/
theorem multiple_triple (h : Fact zs l) (last : zs.getLast? = some c)
    (j : 0 < n) (v : n*l+2 ≤ zs.length) :
    Fact [zs[0]'(by omega),zs[n*l]'(by omega),c] 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at v ⊢
      exact pivot_triple h v last
    simp only [Nat.succ_mul] at v ⊢
    have k := ih (by omega) (by omega)
    have pw := (fact_shape h).1
    have l0 := (fact_shape h).2.1
    have ne : zs ≠ [] := by intro t; simp [t] at v
    have aux := last
    rw [List.getLast?_eq_some_getLast ne] at aux
    have sub : ∀ y ∈ zs.dropLast, y < c := by
      rw [← Option.some.inj aux]
      exact before_last (xs:=zs.dropLast) (l:=l) (by rw [List.dropLast_append_getLast ne]; exact h)
    have idx (i : ℕ) (q : i+1 < zs.length) :
        zs.dropLast[i]? = some (zs[i]'(by omega)) := by
      rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
    have t := sub _ (List.mem_of_getElem? (idx (n*l+l) (by omega)))
    refine (triple_iff (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)) t).mpr ?_
    intro F ip low
    obtain ⟨f,b,m,w,g,u⟩ := bounded_refl sub (fact_unfold last h).1.2.1 low
    have e : f (zs[n*l+l]'(by omega)) = zs[n*l]'(by omega) :=
      g (n*l) _ _ (idx _ (by omega)) (idx _ (by omega)) ip
    have cp : PosCopy (zs[0]'(by omega)) F f := by
      refine ⟨m,?_,fun ys r s a => u ys r a s⟩
      intro x hx a
      apply w _ hx
      intro y hy
      obtain ⟨i,d,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast hy)
      exact a.trans_le (low_of_at pw d (Nat.zero_le _) le_rfl)
    have ii : zs[n*l]'(by omega) ∈ F.image f := e ▸ Finset.mem_image_of_mem f ip
    have ll (x) (i : x ∈ F.image f) : x < c := by
      obtain ⟨y,r,rfl⟩ := Finset.mem_image.mp i
      exact b _ r
    obtain ⟨a,ap,ae,ab⟩ := (triple_iff (triple_shape k).1 (triple_shape k).2).mp k _ ii ll
    exact ⟨a ∘ f,posCopy_comp le_rfl cp (fun _ i => Finset.mem_image_of_mem f i) ap,
      by simp only [Function.comp_apply,e,ae],fun _ i => ab _ (Finset.mem_image_of_mem f i)⟩

structure Spray (G : Finset Ω) (x y : Ω) : Prop where
  head : x ∈ G
  pivot : y ∈ G
  lt : x < y
  first : ∀ a ∈ G, a = x ∨ y ≤ a
  all : ∀ z ∈ G, y < z → Fact [x,y,z] 1
  only : ∀ a ∈ G, ∀ p ∈ G, ∀ z ∈ G, Fact [a,p,z] 1 → p = y

theorem Spray.row (k : Spray G x y) (s : ∀ a ∈ zs, a ∈ G)
    (shape : ShapedFacts.Shape zs l) (v : l+2 ≤ zs.length) :
    Fact zs l ↔ zs.length = l+2 ∧ zs[l]'(by omega) = y := by
  have ne : zs ≠ [] := by intro t; simp [t] at v
  have last := List.getLast?_eq_some_getLast ne
  have pw := List.pairwise_iff_getElem.mp shape.1
  have head (e : zs[l]'(by omega) = y) (i : ℕ) (u : i < l) :
      zs[i]'(by omega) = x :=
    (k.first _ (s _ (List.getElem_mem _))).resolve_right
      ((pw _ _ _ _ u).trans_eq e).not_ge
  constructor
  · intro h
    have t := pivot_triple h v last
    have e := k.only _ (s _ (List.getElem_mem _)) _ (s _ (List.getElem_mem _))
      _ (s _ (List.getLast_mem ne)) t
    refine ⟨?_,e⟩
    have lp := shape.2.1
    have le : l ≤ 1 := le_of_not_gt fun z =>
      (pw 0 1 (by omega) (by omega) (by omega)).ne ((head e 0 lp).trans (head e 1 z).symm)
    by_contra w
    have t := multiple_triple h last (n:=2) (by decide) (by omega)
    have m := k.only _ (s _ (List.getElem_mem _)) _ (s _ (List.getElem_mem _))
      _ (s _ (List.getLast_mem ne)) t
    exact (pw l (2*l) (by omega) (by omega) (by omega)).ne (e.trans m.symm)
  rintro ⟨t,e⟩
  rw [one_pin_iff shape t last,head e 0 shape.2.1,e]
  apply k.all _ (s _ (List.getLast_mem ne))
  rw [List.getLast_eq_getElem ne,← e]
  exact pw _ _ _ _ (by omega)

theorem Spray.copy (k : Spray G p q) (u : Spray (G.image f) (f p) (f q))
    (v : ∀ x ∈ G, d ≤ x) (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) :
    Copy d G f := by
  refine ⟨mono,fun _ i w => (w.not_ge (v _ i)).elim,?_⟩
  intro zs l sub
  have eq := shape_map_iff_of_strictMonoOn (l:=l) mono sub
  rcases lt_or_ge zs.length (l+2) with n|n
  · rw [fact_iff_shape_of_len_lt n,fact_iff_shape_of_len_lt (by simpa using n)]
    exact eq
  by_cases sh : ShapedFacts.Shape zs l
  · have m (x) (i : x ∈ zs.map f) : x ∈ G.image f := by
      obtain ⟨t,j,rfl⟩ := List.mem_map.mp i
      exact Finset.mem_image_of_mem f (sub _ j)
    rw [k.row sub sh n,u.row m (eq.mp sh) (by simpa using n)]
    simp only [List.getElem_map,List.length_map]
    apply and_congr_right
    intro _
    refine ⟨congrArg f,fun e => ?_⟩
    rcases lt_trichotomy (zs[l]'(by omega)) q with a|a|a
    · exact ((mono _ (sub _ (List.getElem_mem _)) _ k.pivot a).ne e).elim
    · exact a
    exact ((mono _ k.pivot _ (sub _ (List.getElem_mem _)) a).ne e.symm).elim
  exact iff_of_false (fun a => sh (fact_shape a)) (fun a => sh (eq.mpr (fact_shape a)))

theorem Earliest.pivot (k : Earliest F b d n a) (low : ∀ t ∈ F, t ≤ b)
    (xy : a < y) (first : ∀ x ∈ G, x = a ∨ y ≤ x)
    (inside : ∀ x ∈ G, Inside F b d x)
    (all : ∀ z ∈ G, y < z → Fact [a,y,z] 1)
    (i : x ∈ G) (j : z ∈ G) (h : Pin x z) : z = y := by
  have u := k.1.1
  have ax := (first _ i).elim (fun e => e.ge) (fun e => xy.le.trans e)
  rcases ((first _ j).resolve_left ((ax.trans_lt h.lt).ne.symm)).lt_or_eq with lt|eq
  · have t := all _ j lt
    have no := k.no_pin low u le_rfl t le_rfl u.2.2
    rcases first _ i with rfl|v
    · exact (no h).elim
    rcases v.lt_or_eq with l|e
    · exact (k.no_active low u le_rfl (all _ i l) (inside _ i).2.1.le
        (inside _ i).2.2 h.active).elim
    subst x
    exact (no (Pin.trans ⟨_,t⟩ h)).elim
  exact eq.symm

theorem Spray.assign (k : Spray G x y) (m : Earliest F b d (G.card+1) a)
    (low : ∀ t ∈ F, t ≤ b) :
    ∃ f : Ω → Ω, f x = a ∧ (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
      Spray (G.image f) (f x) (f y) ∧ ∀ z ∈ G, Inside F b d (f z) := by
  obtain ⟨ia,p,q,ip,h,e⟩ := m.1
  have u (z : Ω) := Nat.lt_succ_of_le (place_le G z)
  have ap := (triple_shape (h 0 (by omega)).2).1
  let f := fun z => if z = x then a else if z = y then p else q (place G z)
  have fx : f x = a := by simp [f]
  have fy : f y = p := by simp [f,k.lt.ne']
  have fz (z) (l : y < z) : f z = q (place G z) := by
    simp [f,l.ne',(k.lt.trans l).ne']
  have full (z) (l : y < z) : Fact [a,p,f z] 1 := fz z l ▸ (h _ (u z)).2
  have div (z) (i : z ∈ G) : z = x ∨ z = y ∨ y < z :=
    (k.first _ i).imp id (fun l => l.eq_or_lt.imp Eq.symm id)
  have first (z) (i : z ∈ G) : f z = a ∨ p ≤ f z := by
    rcases div _ i with rfl|rfl|lt
    exacts [Or.inl fx,Or.inr fy.ge,Or.inr (triple_shape (full _ lt)).2.le]
  have mono (t) (i : t ∈ G) (w) (j : w ∈ G) (l : t < w) : f t < f w := by
    have xw : x < w :=
      ((k.first _ i).elim (fun e => e.ge) (fun e => k.lt.le.trans e)).trans_lt l
    rcases div _ i with rfl|rfl|u'
    · rw [fx]
      rcases (div _ j).resolve_left xw.ne' with rfl|g
      exacts [ap.trans_eq fy.symm,ap.trans (triple_shape (full _ g)).2]
    · rw [fy]; exact (triple_shape (full _ l)).2
    rw [fz _ u',fz _ (u'.trans l)]
    exact e _ _ (place_strict i l) (u w)
  have inner (z) (i : z ∈ G) : Inside F b d (f z) := by
    rcases div _ i with rfl|rfl|l
    · rwa [fx]
    · rwa [fy]
    rw [fz _ l]; exact (h _ (u z)).1
  have first' (z) (i : z ∈ G.image f) : z = a ∨ p ≤ z := by
    obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp i
    exact first _ j
  have inner' (z) (i : z ∈ G.image f) : Inside F b d z := by
    obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp i
    exact inner _ j
  have all (z) (i : z ∈ G.image f) (l : p < z) : Fact [a,p,z] 1 := by
    obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp i
    rcases div _ j with rfl|rfl|v
    · exact (l.not_ge (fx.le.trans ap.le)).elim
    · exact (l.not_ge fy.le).elim
    exact full _ v
  refine ⟨f,fx,mono,?_,inner⟩
  rw [fx,fy]
  exact ⟨fx ▸ Finset.mem_image_of_mem f k.head,fy ▸ Finset.mem_image_of_mem f k.pivot,
    ap,first',all,fun _ i _ j _ _ t => m.pivot low ap first' inner' all i j ⟨_,t⟩⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Spray.clearLift (k : Spray G x y) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b v
  obtain ⟨r,dr,br,scr⟩ := ((least_blocks reg).stopped reg).screen v low
  have low' (t) (i : t ∈ F) := (scr _ i).1
  obtain ⟨a,h⟩ := exists_earliest reg (G.card+1) low dr
  obtain ⟨f,e,m,t,u⟩ := k.assign h low'
  have c := k.copy t high m
  have clear : Clear D (G.image f) := by
    rw [e] at t
    have inner (z) (i : z ∈ G.image f) : Inside F r D z := by
      obtain ⟨w,j,rfl⟩ := Finset.mem_image.mp i
      exact u _ j
    intro w i z j row
    have eq := h.pivot low' t.lt t.first inner t.all i j ⟨_,row⟩
    have wx := (t.first _ i).resolve_right (fun l => ((triple_shape row).1.trans_eq eq).not_ge l)
    exact h.clear reg low' (inner _ i) wx.le _ row
  obtain ⟨g,s,q,w,z⟩ := clear_of_tests reg scr dr high c
    (fun _ i => ⟨(u _ i).1,(u _ i).2.1⟩) (fun _ i => (u _ i).2.2) clear
  exact ⟨g,s,q,fun _ i => ⟨br.trans_lt (w _ i).1,(w _ i).2⟩,z⟩

theorem Spray.signed (k : Spray G x y) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u⟩ := (k.clearLift reg high).lift ∅ (by simp) b bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem Spray.no_loss (k : Spray G x y) : ¬ HighLoss D F G := by
  intro t
  exact (k.clearLift reg t.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.multiple_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Spray.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Spray.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Spray.no_loss
