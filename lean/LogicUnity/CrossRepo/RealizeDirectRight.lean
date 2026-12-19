import LogicUnity.CrossRepo.RealizeDirectSlots

/-!
# Recover the strict order inside a block by right application

The left input must be active in the block. One right application
strictly lowers the slot. Conversely, the entire order is generated
by these steps. The proof only uses a generator in a common stage.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit Proofs.III25
namespace Series
variable (C : Series)


def Live (k : C.Levels) (x : C.Space) := C.cut k x ≠ C.unit

def Reaches (k : C.Levels) (y x : C.Space) :=
  ∃ z, C.cut k y = C.cut k (C.applyAt x z)

def Right (k : C.Levels) (y x : C.Space) := C.Live k x ∧ C.Reaches k y x

def Steel (k : C.Levels) (y x : C.Space) := C.Live k y ∧ C.Reaches k y x

theorem live_put (i k : ℕ) (x : Point) :
    C.Live (C.atLevel i k) (C.put i x) ↔ x.val k ≠ 2^k := by
  rw [Live,ne_eq,←C.cut_unit (C.atLevel i k),←C.put_top i,cut_test]
  rfl

theorem place_lt (i k : ℕ) (x y : Point) :
    C.place (C.atLevel i k) (C.put i y) < C.place (C.atLevel i k) (C.put i x) ↔
    x.val k < y.val k := by
  rw [place_at,place_at,atSlot,(leg_mono _ _).lt_iff_lt,address_lt]
  simp

theorem apply_less {k : C.Levels} {x : C.Space} (h : C.Live k x) (z : C.Space) :
    C.place k (C.applyAt x z) < C.place k x := by
  obtain ⟨i,k,x,z,rfl,rfl,rfl⟩ := C.level_two k x z
  rw [apply_put,place_lt]
  rw [live_put] at h
  exact (value_range (range x k).1 (range x k).2 (range z k).1 (range z k).2).2.2
    (lt_of_le_of_ne (range x k).2 h)

theorem right_less {k : C.Levels} {x y : C.Space} (h : C.Right k y x) :
    C.place k y < C.place k x := by
  obtain ⟨h,z,e⟩ := h
  rw [(C.place_same _ _ _).mpr e]
  exact C.apply_less h z

theorem climb (i k : ℕ) (x y : Point) (h : x.val k < y.val k) :
    Relation.TransGen (C.Right (C.atLevel i k)) (C.put i y) (C.put i x) := by
  have a := (range y k).2
  have l : x.val k < 2^k := h.trans_le a
  have e : (tick x).val k = x.val k + 1 := (value_source _).first (range _ _).1 l
  have r (w : Point) (d : w.val k = (tick x).val k) :
      C.Right (C.atLevel i k) (C.put i w) (C.put i x) :=
    ⟨(C.live_put i k x).mpr l.ne, C.put i gen, by rw [apply_put,cut_test]; exact d⟩
  rcases (show (tick x).val k ≤ y.val k by omega).eq_or_lt with p|p
  · exact .single (r _ p.symm)
  · exact (climb i k (tick x) y p).tail (r _ rfl)
termination_by 2^k - x.val k
decreasing_by omega

theorem inside (k : C.Levels) (x y : C.Space) :
    C.place k y < C.place k x ↔ Relation.TransGen (C.Right k) y x := by
  constructor
  · obtain ⟨i,k,x,y,rfl,rfl,rfl⟩ := C.level_two k x y
    rw [place_lt]
    exact C.climb i k x y
  · intro h
    induction h with
    | single u => exact C.right_less u
    | tail _ u ih => exact ih.trans (C.right_less u)

theorem order_test (k l : C.Levels) (x y : C.Space) :
    C.place k x < C.place l y ↔ k < l ∨ k = l ∧ Relation.TransGen (C.Right k) x y := by
  rcases lt_trichotomy k l with h|rfl|h
  · exact iff_of_true (C.place_before h x y) (.inl h)
  · simp only [inside,lt_self_iff_false,true_and,false_or]
  · exact iff_of_false (C.place_before h y x).not_gt
      (fun e => e.elim h.not_gt (fun a => h.ne' a.1))

abbrev Blocks := {p : C.Levels × C.Space // C.cut p.1 p.2 = p.2}

noncomputable def encode (p : C.Blocks) := C.place p.val.1 p.val.2

theorem encode_bijective : Function.Bijective C.encode := by
  constructor
  · intro p q e
    obtain ⟨a,b⟩ := (C.place_eq _ _ _ _).mp e
    apply Subtype.ext
    refine Prod.ext a ?_
    exact p.prop.symm.trans (b.trans ((congrArg (fun t => C.cut t q.val.2) a).trans q.prop))
  · intro s
    obtain ⟨k,x,rfl⟩ := C.place_hits s
    have t : C.cut k (C.cut k x) = C.cut k x := by rw [cut_min,min_self]
    exact ⟨⟨(k,C.cut k x),t⟩,(C.place_same _ _ _).mpr t⟩

noncomputable def blockEquiv : C.Blocks ≃ C.Slots := Equiv.ofBijective _ C.encode_bijective

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.right_less
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.climb
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inside
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.order_test
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.blockEquiv
