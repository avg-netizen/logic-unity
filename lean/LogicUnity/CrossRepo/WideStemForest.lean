import LogicUnity.TrackA.ForestRank

/-! Ordered forests generalize a head capsule: a root has
several retained leads and an ordered forest of child first
rows. Paying one lead can split the root into two roots
of strictly smaller lead budget. -/
namespace LogicUnity.CrossRepo.WideStemForest

open Ordinal

inductive Wood
  | nil
  | snoc (earlier : Wood) (leads : ℕ) (kids : Wood)
  deriving Inhabited, Repr

def Wood.append (A : Wood) : Wood→Wood
  | .nil => A
  | .snoc L k K => .snoc (append A L) k K

def Wood.rows : Wood→ℕ
  | .nil => 0
  | .snoc L k K => L.rows+(k+1)+K.rows

def Wood.rep (A : Wood) (k : ℕ) (K : Wood) : ℕ→Wood
  | 0 => A
  | n+1 => .snoc (rep A k K n) k K

noncomputable def stemLevel : ℕ→Ordinal.{0}
  | 0 => 0
  | n+1 => let b := stemLevel n; b+ω^b+1

noncomputable def value : Wood→Ordinal.{0}
  | .nil => 0
  | .snoc L k K => value L+ω^(stemLevel k+value K)

theorem value_append (A : Wood) :
    ∀ B, value (A.append B)=value A+value B
  | .nil => by simp [Wood.append,value]
  | .snoc L k K => by simp only [Wood.append,value,value_append,add_assoc]

theorem value_rep (A : Wood) (k : ℕ) (K : Wood) :
    ∀ n,value (A.rep k K n)=value A+ω^(stemLevel k+value K)*(n : Ordinal.{0})
  | 0 => by simp [Wood.rep]
  | n+1 => by simp only [Wood.rep,value,value_rep,Nat.cast_succ,mul_add_one,mul_one,add_assoc]

theorem parent_strict {K K' : Wood} (h : value K'<value K) (L : Wood) (k : ℕ) :
    value (.snoc L k K')<value (.snoc L k K) := by
  unfold value
  apply add_lt_add_right
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (add_lt_add_right h _)

theorem stem_payment (L : Wood) (k : ℕ) :
    value (.snoc L k (.snoc .nil k .nil))<value (.snoc L (k+1) .nil) := by
  simp only [value,add_zero,zero_add,stemLevel]
  apply add_lt_add_right
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)

theorem leaf_value (L : Wood) : value (.snoc L 0 .nil)=value L+1 := by
  simp [value,stemLevel]

theorem leaf_strict (L : Wood) : value L<value (.snoc L 0 .nil) := by
  rw [leaf_value]
  exact lt_add_one _

theorem gate_payment (L : Wood) (k : ℕ) (K : Wood) (m : ℕ) :
    value (L.rep k K m)<value (.snoc L k (.snoc K 0 .nil)) := by
  rw [value_rep,value,leaf_value,←add_assoc,←Order.succ_eq_add_one,opow_succ]
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)

inductive Focus
  | root (left : Wood)
  | child (outer : Focus) (closedLeads : ℕ) (left : Wood)

def Focus.plug : Focus→Wood→Wood
  | .root left,forest => left.append forest
  | .child outer k left,forest => outer.plug (.snoc .nil k (left.append forest))

theorem focus_strict (F : Focus) {A B : Wood} (h : value A<value B) :
    value (F.plug A)<value (F.plug B) := by
  induction F generalizing A B with
  | root L =>
    rw [Focus.plug,Focus.plug,value_append,value_append]
    exact add_lt_add_right h _
  | child F k L ih =>
    apply ih
    apply parent_strict _ _ k
    rw [value_append,value_append]
    exact add_lt_add_right h _

end LogicUnity.CrossRepo.WideStemForest

#print axioms LogicUnity.CrossRepo.WideStemForest.stem_payment
#print axioms LogicUnity.CrossRepo.WideStemForest.gate_payment
