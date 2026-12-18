import LogicUnity.CrossRepo.DotJointPinsSigned

/-! Positive cores allow a simultaneous descent of the two middle pins even
though a positive map need not preserve the signed demand. -/
namespace LogicUnity.CrossRepo.DotJointPinsSigned
open DotJointPinsLeastShift Ordinal Order
open scoped Ordinal

private theorem lt2 (a : O) : a+1<a+2 := by
  convert lt_add_one (a+1) using 1
  rw [add_assoc]; congr 1 <;> exact one_add_one_eq_two.symm

private theorem lt3 (a : O) : a+2<a+3 := by
  convert lt_add_one (a+2) using 1
  rw [add_assoc]; congr 1 <;> exact one_add_one_eq_two.symm

private theorem add2_le {a b : O} (h : a+1<b) : a+2≤b := by
  convert add_one_le_of_lt' h using 1
  rw [add_assoc]; congr 1 <;> exact one_add_one_eq_two.symm

private theorem add3_le {a b : O} (h : a+2<b) : a+3≤b := by
  convert add_one_le_of_lt' h using 1
  rw [add_assoc]; congr 1 <;> exact one_add_one_eq_two.symm

private theorem strict₁ {a b : O} (h : a<b) : a+1<b+1 :=
  (add_one_le_of_lt' h).trans_lt (lt_add_one b)

private theorem strict₂ {a b : O} (h : a<b) : a+2<b+2 := by
  convert strict₁ (strict₁ h) using 1 <;> rw [add_assoc] <;> congr 1 <;> exact one_add_one_eq_two.symm

private theorem strict₃ {a b : O} (h : a<b) : a+3<b+3 := by
  convert strict₁ (strict₂ h) using 1 <;> rw [add_assoc] <;> congr 1 <;> exact one_add_one_eq_two.symm

theorem RightCore.relocate {a b c x y : O} (B : RightCore x y) (A : Row a b c)
    (xb : x<b) (top : y+2<c) : ∃ (a' b' : O), a'<a ∧ RightCore a' b' := by
  classical
  obtain ⟨w,l⟩ := B.lower2
  let F : Finset O := {w,x,x+1,x+2,y,y+1,y+2,b}
  have low : ∀ p∈F,p<c := by
    intro p hp
    have ytop := ((lt_add_one y).trans (lt2 y)).trans top
    have x2 := B.gap.trans ytop
    have x1 := (lt2 x).trans x2
    have x0 := (lt_add_one x).trans x1
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [l.left.trans x0,x0,x1,x2,ytop,(lt2 y).trans top,top,A.right]
  obtain ⟨f,R⟩ := A.respond low
  have fmono {p q : O} (hp : p∈F) (hq : q∈F) (e : p<q) : f p<f q := R.mono _ hp _ hq e
  have fb : f b=a := by simpa using R.pin 0 (by decide) (by simp [F])
  have r := l.image R (by simp [F]) (by simp [F]) (by simp [F])
  have m := B.main2.image R (by simp [F]) (by simp [F]) (by simp [F])
  have hx : f x+2≤f (x+2) := add2_le ((add_one_le_of_lt' (fmono (by simp [F]) (by simp [F])
    (lt_add_one x))).trans_lt (fmono (by simp [F]) (by simp [F]) (lt2 x)))
  have hy : f y+2≤f (y+2) := add2_le ((add_one_le_of_lt' (fmono (by simp [F]) (by simp [F])
    (lt_add_one y))).trans_lt (fmono (by simp [F]) (by simp [F]) (lt2 y)))
  refine ⟨f x,f y,?_,⟨hx.trans_lt (fmono (by simp [F]) (by simp [F]) B.gap),
    ⟨f w,r.clip ((lt_add_one _).trans (lt2 _)) hx⟩,
    m.clip ((lt_add_one _).trans (lt2 _)) hy⟩⟩
  exact (fmono (by simp [F]) (by simp [F]) xb).trans_eq fb

theorem LeftCore.relocate {a b c q x y : O} (B : LeftCore q x y) (A : Row a b c)
    (xb : x<b) (top : y+3<c) : ∃ (q' a' b' : O), a'<a ∧ LeftCore q' a' b' := by
  classical
  obtain ⟨w,qw,l⟩ := B.lower1
  let F : Finset O := {q,w,x,x+1,y,y+1,y+2,y+3,b}
  have low : ∀ p∈F,p<c := by
    intro p hp
    have y2 := (lt3 y).trans top
    have y1 := (lt2 y).trans y2
    have y0 := (lt_add_one y).trans y1
    have x1 := B.gap.trans y0
    have x0 := (lt_add_one x).trans x1
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [qw.trans (l.left.trans x0),l.left.trans x0,x0,x1,y0,y1,y2,top,A.right]
  obtain ⟨f,R⟩ := A.respond low
  have fmono {p q : O} (hp : p∈F) (hq : q∈F) (e : p<q) : f p<f q := R.mono _ hp _ hq e
  have fb : f b=a := by simpa using R.pin 0 (by decide) (by simp [F])
  have l' := l.image R (by simp [F]) (by simp [F]) (by simp [F])
  have u' := B.upper2.image R (by simp [F]) (by simp [F]) (by simp [F])
  have m := B.main3.image R (by simp [F]) (by simp [F]) (by simp [F])
  have hx : f x+1≤f (x+1) := add_one_le_of_lt' (fmono (by simp [F]) (by simp [F]) (lt_add_one x))
  have hy : f y+2≤f (y+2) := add2_le ((add_one_le_of_lt' (fmono (by simp [F]) (by simp [F])
    (lt_add_one y))).trans_lt (fmono (by simp [F]) (by simp [F]) (lt2 y)))
  have h3 : f y+3≤f (y+3) := add3_le (hy.trans_lt (fmono (by simp [F]) (by simp [F]) (lt3 y)))
  refine ⟨f q,f x,f y,?_,⟨fmono (by simp [F]) (by simp [F]) B.za,
    hx.trans_lt (fmono (by simp [F]) (by simp [F]) B.gap),
    ⟨f w,fmono (by simp [F]) (by simp [F]) qw,l'.clip (lt_add_one _) hx⟩,
    u'.clip ((lt_add_one _).trans (lt2 _)) hy,
    m.clip (((lt_add_one _).trans (lt2 _)).trans (lt3 _)) h3⟩⟩
  exact (fmono (by simp [F]) (by simp [F]) xb).trans_eq fb

theorem RightCore.reflect {a b x y : O} (A : RightCore a b) (B : RightCore x y)
    (yb : y<b) : ∃ (a' b' : O), a'<a ∧ RightCore a' b' :=
  B.relocate A.main2 (((lt_add_one x).trans (lt2 x)).trans (B.gap.trans yb)) (strict₂ yb)

theorem LeftCore.reflect {z a b q x y : O} (A : LeftCore z a b) (B : LeftCore q x y)
    (yb : y<b) : ∃ (q' a' b' : O), a'<a ∧ LeftCore q' a' b' :=
  B.relocate A.main3 ((lt_add_one x).trans (B.gap.trans yb)) (strict₃ yb)

theorem RightCore.leastPins (exists_ : ∃ a b, RightCore a b) :
    ∃ a b, RightCore a b ∧ ∀ x y, RightCore x y → a≤x ∧ b≤y := by
  obtain ⟨a,h,min⟩ := wellFounded_lt.has_min {a | ∃ b,RightCore a b} exists_
  obtain ⟨b,h⟩ := h
  refine ⟨a,b,h,fun x y B => ⟨not_lt.mp (min x ⟨y,B⟩),?_⟩⟩
  by_contra! yb
  obtain ⟨u,v,l,r⟩ := h.reflect B yb
  exact min u ⟨v,r⟩ l

theorem LeftCore.leastPins (exists_ : ∃ z a b, LeftCore z a b) :
    ∃ z a b, LeftCore z a b ∧ ∀ q x y, LeftCore q x y → a≤x ∧ b≤y := by
  obtain ⟨z,a,b,h⟩ := exists_
  obtain ⟨a,h,min⟩ := wellFounded_lt.has_min {a | ∃ z b,LeftCore z a b} ⟨a,z,b,h⟩
  obtain ⟨z,b,h⟩ := h
  refine ⟨z,a,b,h,fun q x y B => ⟨not_lt.mp (min x ⟨q,y,B⟩),?_⟩⟩
  by_contra! yb
  obtain ⟨q',u,v,l,r⟩ := h.reflect B yb
  exact min u ⟨q',v,r⟩ l

#print axioms RightCore.reflect
#print axioms LeftCore.reflect
#print axioms RightCore.leastPins
#print axioms LeftCore.leastPins

/-- A rival with a smaller start cannot hide arbitrarily high up the order.
It must have its lower pin in the bounded window reaching to the least
upper pin plus two. This still leaves comparison inside that window. -/
theorem RightCore.rival_below {a b z w x s y t d : O} (A : RightCore a b)
    (minA : ∀ u v, RightCore u v → a≤u) (P : Right z w x s y t d)
    (low : z≤a) : x<b+2 := by
  by_contra! xbig
  have H := first_at_lower P.main P.upper (P.zw.trans P.wa) P.td
  obtain ⟨u,v,l,C⟩ := A.relocate H
    (((lt_add_one a).trans ((lt2 a).trans A.gap)).trans_le (le_self_add.trans xbig))
    (xbig.trans_lt (lt_add_one x))
  exact (not_lt_of_ge (minA u v C)) (l.trans_le low)

theorem RightCore.twoRoof_rival_below {a b z w x s y t d : O} (A : RightCore a b)
    (minA : ∀ u v, RightCore u v → a≤u) (P : Right z w x s y t d)
    (low : w≤a) : x<b+2 := by
  by_contra! xbig
  have H : Row w x (x+1) := P.lower.clip (lt_add_one _) (add_one_le_of_lt' P.lower.right)
  obtain ⟨u,v,l,C⟩ := A.relocate H
    (((lt_add_one a).trans ((lt2 a).trans A.gap)).trans_le (le_self_add.trans xbig))
    (xbig.trans_lt (lt_add_one x))
  exact (not_lt_of_ge (minA u v C)) (l.trans_le low)

theorem LeftCore.rival_below {z a b q w x s y t d : O} (A : LeftCore z a b)
    (minA : ∀ h u v, LeftCore h u v → a≤u) (P : Left q w x s y t d)
    (low : q≤a) : x<b+3 := by
  by_contra! xbig
  obtain ⟨v,u,p,l,C⟩ := A.relocate P.upper
    (((lt_add_one a).trans A.gap).trans_le (le_self_add.trans xbig) |>.trans (P.lower.right.trans P.sb))
    (xbig.trans_lt (P.lower.right.trans (P.sb.trans P.upper.right)))
  exact (not_lt_of_ge (minA v u p C)) (l.trans_le low)

#print axioms RightCore.rival_below
#print axioms RightCore.twoRoof_rival_below
#print axioms LeftCore.rival_below
end LogicUnity.CrossRepo.DotJointPinsSigned

