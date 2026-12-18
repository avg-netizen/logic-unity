import LogicUnity.CrossRepo.DotJointPinsSignedPins

/-! A narrow test for the entire right branch: if its two least middle pins
lie in one finite ordinal tail, the seven coordinates have a common minimum.
No assertion that this finite-gap test holds is made here. -/
namespace LogicUnity.CrossRepo.DotJointPinsSigned
open DotJointPinsLeastShift Ordinal Order
open scoped Ordinal

theorem source_not_succ {a b c : O} (H : Row a b c) (p : O) : a ≠ p+1 := by
  intro eq
  have pa : p<a := eq ▸ lt_add_one p
  classical
  let F : Finset O := {p,a,b}
  obtain ⟨f,R⟩ := H.respond (S:=F) (by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    exacts [pa.trans (H.left.trans H.right),H.left.trans H.right,H.right])
  have fp : f p=p := R.fix p (by simp [F]) (by simpa using pa)
  have fb : f b=a := by simpa using R.pin 0 (by decide) (by simp [F])
  have lower : p<f a := fp ▸ R.mono p (by simp [F]) a (by simp [F]) pa
  have upper : f a<a := (R.mono a (by simp [F]) b (by simp [F]) H.left).trans_eq fb
  have c : p+1≤f a := add_one_le_of_lt' lower
  rw [←eq] at c
  exact (not_lt_of_ge c) upper

theorem source_same_in_finite_tail {a x b d : O} (H : Row x b d) (ax : a≤x) (up : x<a+ω) :
    x=a := by
  have cut : a+(x-a)<a+ω := by rwa [Ordinal.add_sub_cancel_of_le ax]
  obtain ⟨n,hn⟩ := lt_omega0.1 ((add_lt_add_iff_left a).mp cut)
  have eq : x=a+(n : O) := by rw [←hn,Ordinal.add_sub_cancel_of_le ax]
  cases n with
  | zero => simpa using eq
  | succ n => exact (source_not_succ H (a+(n : O))
      (by simpa only [Nat.cast_succ,add_assoc] using eq)).elim

theorem RightCore.least_of_finiteGap {a b : O} (A : RightCore a b)
    (min : ∀ x y, RightCore x y → a≤x ∧ b≤y) (gap : b<a+ω) :
    ∃ z w, Right z w a (a+2) b (b+1) (b+2) ∧
      ∀ {z' w' x s y t d}, Right z' w' x s y t d →
        z≤z' ∧ w≤w' ∧ a≤x ∧ a+2≤s ∧ b≤y ∧ b+1≤t ∧ b+2≤d := by
  obtain ⟨z,w,H,localMin⟩ := A.least
  refine ⟨z,w,H,?_⟩
  intro z' w' x s y t d P
  have ⟨ax,by'⟩ := min x y P.core
  have lim : IsSuccLimit (a+ω) := isSuccLimit_add a isSuccLimit_omega0
  have b2 : b+2<a+ω := by
    convert lim.add_one_lt (lim.add_one_lt gap) using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  have zmin : z≤z' := by
    by_contra! bad
    have c := A.rival_below (fun u v r => (min u v r).1) P (bad.trans (H.zw.trans H.wa)).le
    have e := source_same_in_finite_tail P.main ax (c.trans b2)
    subst x
    exact (not_lt_of_ge (localMin P).1) bad
  have wmin : w≤w' := by
    by_contra! bad
    have c := A.twoRoof_rival_below (fun u v r => (min u v r).1) P (bad.trans H.wa).le
    have e := source_same_in_finite_tail P.main ax (c.trans b2)
    subst x
    exact (not_lt_of_ge (localMin P).2.1) bad
  have s' : x+2≤s := by
    have p := first_at_lower P.main P.upper (P.zw.trans P.wa) P.td
    have l : x+1<s := by
      by_contra! h
      exact P.negative (p.clip P.lower.right h)
    convert add_one_le_of_lt' l using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  have t' : y+1≤t := add_one_le_of_lt' P.upper.right
  have d' : y+2≤d := by
    convert add_one_le_of_lt' (t'.trans_lt P.td) using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  exact ⟨zmin,wmin,ax,(add_le_add_left ax _).trans s',by',(add_le_add_left by' _).trans t',
    (add_le_add_left by' _).trans d'⟩

/-- Left's stronger high start also supports two low roofs. This is not
inferred from the unsigned three-row projection or from a one-roof clip. -/
theorem first_two_at_lower {z a b d : O} (main : Row a b d) (upper : Row z b (b+2))
    (za : z<a) (td : b+2<d) : Row z a (a+2) := by
  classical
  let F : Finset O := {z,b,b+1,b+2}
  have l2 : b+1<b+2 := by
    convert lt_add_one (b+1) using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  obtain ⟨f,R⟩ := main.respond (S:=F) (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    exacts [za.trans (main.left.trans main.right),main.right,l2.trans td,td])
  have fz : f z=z := R.fix z (by simp [F]) (by simpa using za)
  have fb : f b=a := by simpa using R.pin 0 (by decide) (by simp [F])
  have ra := upper.image R (by simp [F]) (by simp [F]) (by simp [F])
  rw [fz,fb] at ra
  have af : a<f (b+1) := by
    rw [←fb]
    exact R.mono b (by simp [F]) _ (by simp [F]) (lt_add_one b)
  have comp : a+1<f (b+2) := (add_one_le_of_lt' af).trans_lt (R.mono _ (by simp [F]) _ (by simp [F]) l2)
  have upper : a+2≤f (b+2) := by
    convert add_one_le_of_lt' comp using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  exact ra.clip (lt_trans (lt_add_one a) (by convert lt_add_one (a+1) using 1; rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm)) upper

#print axioms source_same_in_finite_tail
#print axioms RightCore.least_of_finiteGap
#print axioms first_two_at_lower


/-- A strict comparison at a named pin: some roof accepts x and rejects y. -/
def Stronger (x y p : O) := ∃ t, Row x p t ∧ ¬ Row y p t

theorem Stronger.asymm {x y p : O} (h : Stronger x y p) : ¬ Stronger y x p := by
  obtain ⟨t,xt,yt⟩ := h
  rintro ⟨r,yr,xr⟩
  rcases le_total t r with h|h
  · exact yt (yr.clip xt.right h)
  · exact xr (xt.clip yr.right h)

theorem Left.strengths {z w a s b t d : O} (h : Left z w a s b t d) :
    Stronger z w a ∧ Stronger z w b := by
  obtain ⟨r,_,_,p,n⟩ := separate_roofs h.main h.td (h.zw.trans h.wa) h.wa h.upper h.negative
  exact ⟨⟨r,p,n⟩,⟨t,h.upper,h.negative⟩⟩

theorem Right.strengths {z w a s b t d : O} (h : Right z w a s b t d) :
    Stronger w z a ∧ ∀ r<d, Row z b r → Row w b r := by
  refine ⟨⟨s,h.lower,h.negative⟩,?_⟩
  intro r rd p
  exact (either_roof h.main rd (h.zw.trans h.wa) p h.lower).resolve_left h.negative

/-- The two exclusive branches occur under the same finite chart supply.
Their least-roof laws are not vacuous under that supply. -/
theorem both_from_chart (X : ℕ→O)
    (inc : ∀ i j, i<j → j≤7 → X i<X j)
    (rows : ∀ i j k, i<j → j<k → k≤7 → Row (X i) (X j) (X k)) :
    (∃ z w a s b t d, Left z w a s b t d) ∧
      (∃ z w a s b t d, Right z w a s b t d) := by
  have h (i j) (l : i<j) (b : j≤7) := inc i j l b
  have l2 (a : O) : a+1<a+2 := by
    convert lt_add_one (a+1) using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  have l3 (a : O) : a+2<a+3 := by
    convert lt_add_one (a+2) using 1
    rw [add_assoc]; congr 1
  have a2 {a b : O} (h : a+1<b) : a+2≤b := by
    convert add_one_le_of_lt' h using 1
    rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm
  have a3 {a b : O} (h : a+2<b) : a+3≤b := by
    convert add_one_le_of_lt' h using 1
    rw [add_assoc]; congr 1
  have five : X 4+1≤X 5 := add_one_le_of_lt' (h 4 5 (by decide) (by decide))
  have six : X 4+2≤X 6 := a2 (five.trans_lt (h 5 6 (by decide) (by decide)))
  have seven : X 4+3≤X 7 := a3 (six.trans_lt (h 6 7 (by decide) (by decide)))
  have pre : X 2+1≤X 3 := add_one_le_of_lt' (h 2 3 (by decide) (by decide))
  have lh : LeftCore (X 0) (X 2) (X 4) := ⟨h 0 2 (by decide) (by decide),
    pre.trans_lt (h 3 4 (by decide) (by decide)),
    ⟨X 1,h 0 1 (by decide) (by decide),
      (rows 1 2 3 (by decide) (by decide) (by decide)).clip (lt_add_one _) pre⟩,
    (rows 0 4 6 (by decide) (by decide) (by decide)).clip ((lt_add_one _).trans (l2 _)) six,
    (rows 2 4 7 (by decide) (by decide) (by decide)).clip (((lt_add_one _).trans (l2 _)).trans (l3 _)) seven⟩
  have rl : X 1+2≤X 3 := a2 ((add_one_le_of_lt' (h 1 2 (by decide) (by decide))).trans_lt (h 2 3 (by decide) (by decide)))
  have rh : RightCore (X 1) (X 4) := ⟨rl.trans_lt (h 3 4 (by decide) (by decide)),
    ⟨X 0,(rows 0 1 3 (by decide) (by decide) (by decide)).clip ((lt_add_one _).trans (l2 _)) rl⟩,
    (rows 1 4 6 (by decide) (by decide) (by decide)).clip ((lt_add_one _).trans (l2 _)) six⟩
  obtain ⟨w,hl,_⟩ := lh.least
  obtain ⟨z,r,hr,_⟩ := rh.least
  exact ⟨⟨_,w,_,_,_,_,_,hl⟩,⟨z,r,_,_,_,_,_,hr⟩⟩

#print axioms Left.strengths
#print axioms Right.strengths
#print axioms both_from_chart


/-- Both pins and all three roofs attain their global lower bounds in
one signed copy; not five separately optimized copies. -/
theorem right_five_least (occ : ∃ z w a s b t d, Right z w a s b t d) :
    ∃ z w a b, Right z w a (a+2) b (b+1) (b+2) ∧
      ∀ {z' w' x s y t d}, Right z' w' x s y t d →
      a≤x ∧ a+2≤s ∧ b≤y ∧ b+1≤t ∧ b+2≤d := by
  obtain ⟨z,w,a,s,b,t,d,h⟩ := occ
  obtain ⟨a,b,C,lo⟩ := RightCore.leastPins ⟨a,b,h.core⟩
  obtain ⟨z,w,P,_⟩ := C.least
  refine ⟨z,w,a,b,P,?_⟩
  intro z' w' x s y t d Q
  obtain ⟨ax,by'⟩ := lo x y Q.core
  obtain ⟨z,w,R,lb⟩ := Q.core.least
  obtain ⟨_,_,hx,hy,hd⟩ := lb Q
  exact ⟨ax,(add_le_add_left ax _).trans hx,by',(add_le_add_left by' _).trans hy,
    (add_le_add_left by' _).trans hd⟩

theorem left_five_least (occ : ∃ z w a s b t d, Left z w a s b t d) :
    ∃ z w a b, Left z w a (a+1) b (b+2) (b+3) ∧
      ∀ {z' w' x s y t d}, Left z' w' x s y t d →
      a≤x ∧ a+1≤s ∧ b≤y ∧ b+2≤t ∧ b+3≤d := by
  obtain ⟨z,w,a,s,b,t,d,h⟩ := occ
  obtain ⟨z,a,b,C,lo⟩ := LeftCore.leastPins ⟨z,a,b,h.core⟩
  obtain ⟨w,P,_⟩ := C.least
  refine ⟨z,w,a,b,P,?_⟩
  intro z' w' x s y t d Q
  obtain ⟨ax,by'⟩ := lo z' x y Q.core
  obtain ⟨w,R,lb⟩ := Q.core.least
  obtain ⟨_,hx,hy,hd⟩ := lb Q
  exact ⟨ax,(add_le_add_left ax _).trans hx,by',(add_le_add_left by' _).trans hy,
    (add_le_add_left by' _).trans hd⟩

#print axioms right_five_least
#print axioms left_five_least

end LogicUnity.CrossRepo.DotJointPinsSigned
