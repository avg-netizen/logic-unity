import Uniform

/-! An optimal-cost three-helper chain at depth 68.
The middle helper uses a dyadic denominator on this progression. -/
namespace Row314

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def base68 : F := ⟨237027025208049083895,295147905179352825856⟩

theorem hard68 (n : ℕ) :
    2^68 ∣ X n + 1 ↔ ∃ t, n = base68.atN t := by
  have e : (2:ℕ)^68 = 295147905179352825856 := by decide +kernel
  rw [e]
  unfold X base68 F.atN
  dsimp
  constructor
  · rintro ⟨w,hw⟩
    let M : ℕ := 295147905179352825856
    let a : ℕ := 97332980364740090059
    let r : ℕ := 237027025208049083895
    have id : n + M*(6491*n+168) = r + M*(a*w) := by
      calc
        _ = r + a*(506+19683*n+1) := by unfold M r a; ring
        _ = _ := by rw [hw]; unfold M; ring
    have md := congrArg (fun x => x%M) id
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show r<M by decide +kernel)] at md
    refine ⟨n/M,?_⟩
    have eq := Nat.mod_add_div n M
    rw [md] at eq
    exact eq.symm
  · rintro ⟨t,rfl⟩
    exact ⟨15807+19683*t,by ring⟩


def first68 : F := ⟨796228767943685140190855166,991470287811447751905902592⟩
def mid68 : F := ⟨383053395440938598755467263,476981083220345064800649216⟩
def last68 : F := ⟨46601409372104114286433214,58028439341502200385896448⟩

theorem formula68 (t : ℕ) :
    let x := X (base68.atN t)
    X (first68.atN t)+38860 = 3359232*(x+1) ∧
    524288*(X (mid68.atN t)+19177) = 847288609443*(x+1) ∧
    X (last68.atN t)+201868 = 196608*(x+1) := by
  unfold X base68 first68 mid68 last68 F.atN
  dsimp
  omega

theorem meets68 (t : ℕ) :
    let n := base68.atN t
    let a := first68.atN t
    let b := mid68.atN t
    let c := last68.atN t
    T^[11] (X n) = T^[20] (X a) ∧
    T^[77] (Y a) = T^[49] (Y b) ∧
    T^[49] (X b) = T^[84] (X c) ∧
    T^[29] (Y c) = T^[13] (Y n) := by
  have u := join_eq (f:=base68.left) (g:=first68.left)
    (i:=11) (j:=20) (by decide +kernel) t
  have v := join_eq (f:=first68.right) (g:=mid68.right)
    (i:=77) (j:=49) (by decide +kernel) t
  have w := join_eq (f:=mid68.left) (g:=last68.left)
    (i:=49) (j:=84) (by decide +kernel) t
  have z := join_eq (f:=last68.right) (g:=base68.right)
    (i:=29) (j:=13) (by decide +kernel) t
  rw [(sides _ _).1,(sides _ _).1] at u
  rw [(sides _ _).2,(sides _ _).2] at v
  rw [(sides _ _).1,(sides _ _).1] at w
  rw [(sides _ _).2,(sides _ _).2] at z
  exact ⟨u,v,w,z⟩

theorem signed68 {P : ℕ → Prop} (inv : Inv P) (t : ℕ) :
    Test P (base68.atN t) ↔
    (Test P (first68.atN t) ↔ (Test P (mid68.atN t) ↔ Test P (last68.atN t))) := by
  obtain ⟨u,v,w,z⟩ := meets68 t
  unfold Test
  rw [equal inv ⟨11,20,u⟩,equal inv ⟨77,49,v⟩,equal inv ⟨49,84,w⟩,equal inv ⟨29,13,z⟩]
  rw [iff_comm (a:=P (X (last68.atN t))) (b:=P (Y (mid68.atN t)))]
  rw [← parity]
  exact parity _ _ _

def Outside68 (n : ℕ) := ¬ 2^68 ∣ X n+1

theorem escape68 (t : ℕ) :
    Outside68 (first68.atN t) ∧ Outside68 (mid68.atN t) ∧ Outside68 (last68.atN t) := by
  have small (m : ℕ) (h : ¬16 ∣ X m+1) : Outside68 m :=
    fun hit => h (dvd_trans (by decide +kernel : 16 ∣ (2:ℕ)^68) hit)
  refine ⟨small _ ?_,small _ ?_,small _ ?_⟩ <;>
    simp only [X,F.atN,first68,mid68,last68] <;> omega

theorem outside68 {P : ℕ → Prop} (inv : Inv P) :
    (∀ n, Test P n) ↔ (∀ n, Outside68 n → Test P n) := by
  refine ⟨fun all n _ => all n, fun rest n => ?_⟩
  by_cases h : 2^68 ∣ X n+1
  · obtain ⟨t,rfl⟩ := (hard68 n).mp h
    obtain ⟨p,q,r⟩ := escape68 t
    rw [signed68 inv]
    simp [rest _ p, rest _ q, rest _ r]
  · exact rest n h

#print axioms hard68
#print axioms formula68
#print axioms signed68
#print axioms outside68
end Row314
