import Reroute

/-! Two and three helper chains on the normalized line. -/

namespace Row314

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def base124 : F := ⟨16019618363466677016041736300943058423,21267647932558653966460912964485513216⟩

theorem hard124 (n : ℕ) :
    2^124 ∣ X n + 1 ↔ ∃ t, n = base124.atN t := by
  have e : (2:ℕ)^124 = 21267647932558653966460912964485513216 := by decide +kernel
  rw [e]
  unfold X base124 F.atN
  dsimp
  constructor
  · rintro ⟨w,hw⟩
    let M : ℕ := 21267647932558653966460912964485513216
    let a : ℕ := 20942414887408008493519555711916792011
    let r : ℕ := 16019618363466677016041736300943058423
    have id : n + M*(19382*n+500) = r + M*(a*w) := by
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
    exact ⟨14826+19683*t,by ring⟩


def base70 : F := ⟨1122470740746107561463,1180591620717411303424⟩

theorem hard70 (n : ℕ) :
    2^70 ∣ X n + 1 ↔ ∃ t, n = base70.atN t := by
  have e : (2:ℕ)^70 = 1180591620717411303424 := by decide +kernel
  rw [e]
  unfold X base70 F.atN
  dsimp
  constructor
  · rintro ⟨w,hw⟩
    let M : ℕ := 1180591620717411303424
    let a : ℕ := 982776695902798567627
    let r : ℕ := 1122470740746107561463
    have id : n + M*(16385*n+423) = r + M*(a*w) := by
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
    exact ⟨18714+19683*t,by ring⟩


def aff (b s : ℕ) (f : F) : F := ⟨b+s*f.b,s*f.s⟩
theorem aff_eq (b s : ℕ) (f : F) (t : ℕ) : (aff b s f).atN t=b+s*(f.atN t) := by
  unfold aff F.atN
  dsimp
  ring

def A (n : ℕ) := 86526+3359232*n
def D (n : ℕ) := 6751+262144*n
def E (n : ℕ) := 6745+262144*n
def G (n : ℕ) := 292030+11337408*n
def J (n : ℕ) := 486159+18874368*n

theorem two_meet {n : ℕ} (h : 2^124 ∣ X n+1) :
    T^[14] (X n) = T^[20] (X (G n)) ∧
    T^[79] (Y (G n)) = T^[94] (X (J n)) ∧
    T^[145] (Y (J n)) = T^[124] (Y n) := by
  obtain ⟨t,rfl⟩ := (hard124 n).mp h
  have u := join_eq (f:=base124.left) (g:=(aff 292030 11337408 base124).left)
    (i:=14) (j:=20) (by decide +kernel) t
  have v := join_eq (f:=(aff 292030 11337408 base124).right)
    (g:=(aff 486159 18874368 base124).left) (i:=79) (j:=94) (by decide +kernel) t
  have w := join_eq (f:=(aff 486159 18874368 base124).right) (g:=base124.right)
    (i:=145) (j:=124) (by decide +kernel) t
  rw [(sides _ _).1,(sides _ _).1,aff_eq] at u
  rw [(sides _ _).2,(sides _ _).1,aff_eq,aff_eq] at v
  rw [(sides _ _).2,(sides _ _).2,aff_eq] at w
  exact ⟨u,v,w⟩

theorem three_meet {n : ℕ} (h : 2^70 ∣ X n+1) :
    T^[11] (X n) = T^[20] (X (A n)) ∧
    T^[79] (Y (A n)) = T^[88] (Y (D n)) ∧
    T^[80] (X (D n)) = T^[80] (X (E n)) ∧
    T^[46] (Y (E n)) = T^[28] (Y n) := by
  obtain ⟨t,rfl⟩ := (hard70 n).mp h
  have u := join_eq (f:=base70.left) (g:=(aff 86526 3359232 base70).left)
    (i:=11) (j:=20) (by decide +kernel) t
  have v := join_eq (f:=(aff 86526 3359232 base70).right)
    (g:=(aff 6751 262144 base70).right) (i:=79) (j:=88) (by decide +kernel) t
  have w := join_eq (f:=(aff 6751 262144 base70).left)
    (g:=(aff 6745 262144 base70).left) (i:=80) (j:=80) (by decide +kernel) t
  have z := join_eq (f:=(aff 6745 262144 base70).right) (g:=base70.right)
    (i:=46) (j:=28) (by decide +kernel) t
  rw [(sides _ _).1,(sides _ _).1,aff_eq] at u
  rw [(sides _ _).2,(sides _ _).2,aff_eq,aff_eq] at v
  rw [(sides _ _).1,(sides _ _).1,aff_eq,aff_eq] at w
  rw [(sides _ _).2,(sides _ _).2,aff_eq] at z
  exact ⟨u,v,w,z⟩

theorem parity (p q r : Prop) : (p ↔ r) ↔ ((p ↔ q) ↔ (q ↔ r)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp,hq,hr]

theorem two {P : ℕ → Prop} (inv : Inv P) {n : ℕ} (h : 2^124 ∣ X n+1) :
    Test P n ↔ (Test P (G n) ↔ Test P (J n)) := by
  obtain ⟨u,v,w⟩ := two_meet h
  unfold Test
  rw [equal inv ⟨14,20,u⟩,equal inv ⟨145,124,w⟩,equal inv ⟨79,94,v⟩]
  exact parity _ _ _

theorem three {P : ℕ → Prop} (inv : Inv P) {n : ℕ} (h : 2^70 ∣ X n+1) :
    Test P n ↔ (Test P (A n) ↔ (Test P (D n) ↔ Test P (E n))) := by
  obtain ⟨u,v,w,z⟩ := three_meet h
  unfold Test
  rw [equal inv ⟨11,20,u⟩,equal inv ⟨79,88,v⟩,equal inv ⟨80,80,w⟩,equal inv ⟨46,28,z⟩]
  rw [iff_comm (a:=P (X (E n))) (b:=P (Y (D n)))]
  rw [← parity]
  exact parity _ _ _

def Avoid (n : ℕ) := ¬ 2^70 ∣ X n+1

theorem escape (n : ℕ) : Avoid (A n) ∧ Avoid (D n) ∧ Avoid (E n) := by
  have small (m : ℕ) (h : ¬16 ∣ X m+1) : Avoid m :=
    fun hit => h (dvd_trans (by decide +kernel : 16 ∣ (2:ℕ)^70) hit)
  refine ⟨small _ ?_,small _ ?_,small _ ?_⟩ <;> simp only [X,A,D,E] <;> omega

theorem outside70 {P : ℕ → Prop} (inv : Inv P) :
    (∀ n, Test P n) ↔ (∀ n, Avoid n → Test P n) := by
  refine ⟨fun all n _ => all n, fun rest n => ?_⟩
  by_cases h : 2^70 ∣ X n+1
  · obtain ⟨p,q,r⟩ := escape n
    rw [three inv h]
    simp [rest _ p, rest _ q, rest _ r]
  · exact rest n h

#print axioms two
#print axioms three
#print axioms outside70
end Row314
