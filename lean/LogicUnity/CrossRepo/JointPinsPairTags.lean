import LogicUnity.CrossRepo.JointPinsPairIndex

/-!
# Exact comparison and unique decomposition of the paired block slots
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


noncomputable def tag (n a b : ℕ) : ℕ :=
  if h : toLex (a,b) ∈ cells (bases n) then
    P n + 1 + (((cells (bases n)).orderIsoOfFin rfl).symm ⟨_,h⟩).val
  else P n

theorem band (h : Pair a b) (l : b < P n) : P n < tag n a b ∧ tag n a b < P (n+1) := by
  have v := (member _ _ _).mpr ⟨h,l⟩
  rw [tag,dif_pos v,step]
  exact ⟨Nat.lt_of_succ_le (Nat.le_add_right _ _),Nat.add_lt_add_left
    (((cells (bases n)).orderIsoOfFin rfl).symm ⟨_,v⟩).isLt _⟩

theorem compare (h : Pair a b) (l : b < P n) (u : Pair c d) (v : d < P n) :
    tag n a b < tag n c d ↔ a < c ∨ a = c ∧ b < d := by
  have x := (member _ _ _).mpr ⟨h,l⟩
  have y := (member _ _ _).mpr ⟨u,v⟩
  let e := ((cells (bases n)).orderIsoOfFin rfl).symm
  rw [tag,dif_pos x,tag,dif_pos y,Nat.add_lt_add_iff_left]
  change e ⟨_,x⟩ < e ⟨_,y⟩ ↔ _
  rw [e.lt_iff_lt]
  exact Prod.Lex.lt_iff (x:=toLex (a,b)) (y:=toLex (c,d))

theorem tag_eq (h : Pair a b) (l : b < P n) (u : Pair c d) (v : d < P n) :
    tag n a b = tag n c d ↔ a = c ∧ b = d := by
  rw [eq_iff_le_not_lt,←not_lt,compare u v h l,compare h l u v]
  omega

theorem below (h : Pair a b) (l : b < P n) : b < tag n a b := l.trans (band h l).1

theorem above (h : Pair a b) (l : b < P n) (m : ℕ) :
    P m < tag n a b ↔ m ≤ n := by
  constructor
  · intro g
    exact Nat.le_of_lt_succ (inc.lt_iff_lt.mp (g.trans (band h l).2))
  exact fun g => (inc.monotone g).trans_lt (band h l).1

theorem before (h : Pair a b) (l : b < P n) (m : ℕ) :
    tag n a b < P m ↔ n < m := by
  constructor
  · intro g
    exact inc.lt_iff_lt.mp ((band h l).1.trans g)
  exact fun g => (band h l).2.trans_le (inc.monotone g)

theorem distinct (h : Pair a b) (l : b < P n) (m : ℕ) : tag n a b ≠ P m := by
  rcases lt_or_ge n m with e|e
  · exact ((before h l m).mpr e).ne
  exact ((above h l m).mpr e).ne'

theorem compare_all (h : Pair a b) (l : b < P n) (u : Pair c d) (v : d < P m) :
    tag n a b < tag m c d ↔ n < m ∨ n = m ∧ (a < c ∨ a = c ∧ b < d) := by
  rcases lt_trichotomy n m with g|rfl|g
  · exact iff_of_true (((before h l m).mpr g).trans (band u v).1) (.inl g)
  · simpa only [lt_self_iff_false,false_or,true_and] using compare h l u v
  exact iff_of_false (((before u v n).mpr g).trans (band h l).1).not_gt (by omega)

theorem same (h : Pair a b) (l : b < P n) (u : Pair c d) (v : d < P m)
    (e : tag n a b = tag m c d) : n = m ∧ a = c ∧ b = d := by
  have q := blocks.floor_eq (band h l).1.le (band h l).2
  rw [e,blocks.floor_eq (band u v).1.le (band u v).2] at q
  subst m
  exact ⟨rfl,(tag_eq h l u v).mp e⟩

theorem decompose (i : ℕ) :
    (∃ n, i = P n) ∨ ∃ n a b, Pair a b ∧ b < P n ∧ i = tag n a b := by
  let n := Blocks.floor P i
  obtain ⟨g,l⟩ := blocks.interval i
  rcases g.eq_or_lt with e|e
  · exact .inl ⟨_,e.symm⟩
  change i < P (n+1) at l
  change P n < i at e
  rw [step] at l
  let r : Fin (cells (bases n)).card := ⟨i-(P n+1),by omega⟩
  let iso := (cells (bases n)).orderIsoOfFin rfl
  obtain ⟨⟨a,b⟩,z⟩ := toLex.surjective (iso r).val
  have m : toLex (a,b) ∈ cells (bases n) := z.symm ▸ (iso r).property
  obtain ⟨h,w⟩ := (member a b n).mp m
  have t : (⟨_,m⟩ : cells (bases n)) = iso r := Subtype.ext z
  refine .inr ⟨n,a,b,h,w,?_⟩
  rw [tag,dif_pos m,t]
  change i = P n + 1 + (iso.symm (iso r)).val
  rw [OrderIso.symm_apply_apply]
  exact (Nat.add_sub_of_le e).symm


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.tag_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.distinct
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.compare_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.decompose
