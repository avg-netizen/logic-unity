import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
namespace LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore
open Function
variable {K α : Type*} [LinearOrder α]

/-- A critical sequence and its elementary addition, with the
omission code u_i and its self-application v_i acting on
critical points as the two adjacent shift thresholds. -/
structure Data (K α : Type*) [LinearOrder α] where
  act : K→α→α
  c : ℕ→α
  tag : α
  add : α→α→α
  u : ℕ→K
  v : ℕ→K
  c_mono : StrictMono c
  tag_small : tag<c 0
  act_strict : ∀ a,StrictMono (act a)
  tag_fixed : ∀ a,act a tag=tag
  image_add : ∀ a x y,act a (add x y)=add (act a x) (act a y)
  add_right : ∀ x,StrictMono (add x)
  closed : ∀ n a b,a<c n→b<c n→add a b<c n
  u_fixed : ∀ i x,x<c i→act (u i) x=x
  v_fixed : ∀ i x,x<c (i+1)→act (v i) x=x
  u_shift : ∀ i j,i≤j→act (u i) (c j)=c (j+1)
  v_shift : ∀ i j,i<j→act (v i) (c j)=c (j+1)
  tag_order : ∀ x,x<add x tag
  add_left_le : ∀ x y,x≤add x y
variable (D : Data K α)

def tail (s : ℕ→Bool) : ℕ→α
  | 0 => D.tag
  | m+1 => if s m then D.add (D.c m) (tail s m) else tail s m

theorem tail_below (s : ℕ→Bool) (m : ℕ) : tail D s m<D.c m := by
  induction m with
  | zero => exact D.tag_small
  | succ m IH =>
    rw [tail]
    split
    · exact D.closed _ _ _ (D.c_mono (Nat.lt_succ_self m)) (IH.trans (D.c_mono (Nat.lt_succ_self m)))
    · exact IH.trans (D.c_mono (Nat.lt_succ_self m))

theorem tail_ge_tag (s : ℕ→Bool) (m : ℕ) : D.tag≤tail D s m := by
  induction m with
  | zero => exact le_rfl
  | succ m IH =>
    rw [tail]
    split
    · exact (D.tag_small.le.trans (D.c_mono.monotone (Nat.zero_le m))).trans (D.add_left_le _ _)
    · exact IH

/-- Every selected omission bit independently controls one
strict forward comparison. No other tail bit affects it. -/
theorem tail_test (s : ℕ→Bool) (m : ℕ) (i : ℕ) (I : i<m) :
    (s i=true→D.act (D.v i) (tail D s m)<D.act (D.u i) (tail D s m)) ∧
    (s i=false→D.act (D.v i) (tail D s m)=D.act (D.u i) (tail D s m)) := by
  induction m generalizing i with
  | zero => omega
  | succ m IH =>
    rcases (Nat.lt_succ_iff.mp I).eq_or_lt with Eq|Lt
    · subst i
      have U := D.u_fixed m _ (tail_below D s m)
      have V := D.v_fixed m _ ((tail_below D s m).trans (D.c_mono (Nat.lt_succ_self m)))
      have C := D.v_fixed m (D.c m) (D.c_mono (Nat.lt_succ_self m))
      have S := D.u_shift m m le_rfl
      constructor
      · intro H
        simp only [tail,H,if_true,D.image_add,U,V,C,S]
        exact (D.closed (m+1) _ _ (D.c_mono (Nat.lt_succ_self m))
          ((tail_below D s m).trans (D.c_mono (Nat.lt_succ_self m)))).trans_le (D.add_left_le _ _)
      · intro H
        simp only [tail,H,Bool.false_eq_true,if_false,U,V]
    · have C := D.v_shift i m Lt
      have S := D.u_shift i m Lt.le
      obtain ⟨A,B⟩:=IH i Lt
      constructor
      · intro H
        cases E : s m with
        | false => simpa only [tail,E,Bool.false_eq_true,if_false] using A H
        | true =>
          simp only [tail,E,if_true,D.image_add,C,S]
          exact D.add_right _ (A H)
      · intro H
        cases E : s m with
        | false => simpa only [tail,E,Bool.false_eq_true,if_false] using B H
        | true =>
          simp only [tail,E,if_true,D.image_add,C,S,B H]

def extend {m : ℕ} (s : Fin m→Bool) (k : ℕ) : Bool := if H : k<m then s ⟨k,H⟩ else false
def point (m : ℕ) (s : Fin m→Bool) : α :=
  D.add (D.c m) (tail D (extend s) m)

theorem point_test {m : ℕ} (s : Fin m→Bool) (i : Fin m) :
    D.act (D.v i.val) (point D m s)<D.act (D.u i.val) (point D m s)↔s i=true := by
  obtain ⟨A,B⟩:=tail_test D (extend s) m i.val i.prop
  have E : D.act (D.v i.val) (D.c m)=D.act (D.u i.val) (D.c m) :=
    (D.v_shift i.val m i.prop).trans (D.u_shift i.val m i.prop.le).symm
  unfold point
  rw [D.image_add,D.image_add,E,(D.add_right _).lt_iff_lt]
  cases H : s i with
  | true =>
    have Q : extend s i.val=true := by simp [extend,i.prop,H]
    exact iff_of_true (A Q) rfl
  | false =>
    have Q : extend s i.val=false := by simp [extend,i.prop,H]
    exact iff_of_false (B Q).not_lt Bool.noConfusion

/-- Under every code, the support variation lies strictly above
the same leading critical, and its entire tail stays below that
critical. Thus any named band closed under addition contains
all the variants' outputs together. -/
theorem point_image (m : ℕ) (s : Fin m→Bool) (a : K) :
    D.act a (point D m s)=D.add (D.act a (D.c m)) (D.act a (tail D (extend s) m)) ∧
    D.tag≤D.act a (tail D (extend s) m) ∧
    D.act a (tail D (extend s) m)<D.act a (D.c m) ∧
    D.act a (D.c m)<D.act a (point D m s) := by
  have E : D.act a (point D m s)=D.add (D.act a (D.c m)) (D.act a (tail D (extend s) m)) :=
    D.image_add _ _ _
  have L := (D.act_strict a).monotone (tail_ge_tag D (extend s) m)
  rw [D.tag_fixed] at L
  have U := (D.act_strict a) (tail_below D (extend s) m)
  exact ⟨E,L,U,(D.tag_order _).trans_le ((D.add_right _).monotone L) |>.trans_eq E.symm⟩

/-- These m comparisons realize all 2^m Boolean order profiles
in the same onepoint support family. -/
theorem all_profiles (m : ℕ) (s : Fin m→Bool) :
    ∃ x : α,∀ i : Fin m,D.act (D.v i.val) x<D.act (D.u i.val) x↔s i=true :=
  ⟨point D m s,point_test D s⟩

theorem profile_injective (m : ℕ) :
    Injective (fun s : Fin m→Bool=>fun i : Fin m=> (D.act (D.v i.val) (point D m s)<D.act (D.u i.val) (point D m s))) := by
  intro s r H
  funext i
  have E := congrFun H i
  have A := point_test D s i
  have B := point_test D r i
  cases h₁ : s i <;> cases h₂ : r i <;> simp_all

#print axioms tail_test
#print axioms point_test
#print axioms profile_injective
end LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore

