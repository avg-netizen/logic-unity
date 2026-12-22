import Reroute

/-! The centre -142/17 on the physical row. Two strict size decreases
from the original caller, with identical identities throughout the cylinder.
No assumption comparing the two helpers with each other is used. -/

namespace Row314.Centre

def b : F := ⟨1515870802,77309411328⟩
def c : F := ⟨1079169742,55037657088⟩
def d : F := ⟨1152414172,58773123072⟩
def U (a : F) : F := ⟨9*a.b-1,9*a.s⟩

theorem covered (n : ℕ) :
    n%576=82 ∧ 2^33 ∣ 17*n+142 ↔ ∃ t, n=b.atN t := by
  have h : (2:ℕ)^33 = 8589934592 := by decide +kernel
  rw [h]
  unfold b F.atN
  dsimp
  constructor
  · rintro ⟨h1,⟨w,hw⟩⟩
    have m := Nat.mod_add_div n 77309411328
    refine ⟨n/77309411328,?_⟩
    omega
  · rintro ⟨t,rfl⟩
    exact ⟨by omega,⟨3+153*t,by ring⟩⟩

theorem relations (t : ℕ) :
    1024*c.atN t = 729*b.atN t + 1150 ∧
    2097152*d.atN t = 1594323*b.atN t + 981098 := by
  unfold b c d F.atN
  dsimp
  omega

theorem prices (t : ℕ) :
    Valid (b.atN t) ∧ Valid (c.atN t) ∧ Valid (d.atN t) ∧
    c.atN t < b.atN t ∧ d.atN t < b.atN t ∧
    c.atN t % 64 = 14 ∧ d.atN t % 64 = 28 := by
  unfold Valid b c d F.atN
  dsimp
  omega

theorem meet (t : ℕ) :
    T^[16] (b.atN t) = T^[6] (c.atN t) ∧
    T^[14] (9*c.atN t-1) = T^[3] (d.atN t) ∧
    T^[12] (9*d.atN t-1) = T^[33] (9*b.atN t-1) := by
  have f := join_eq (f:=b) (g:=c) (i:=16) (j:=6) (by decide +kernel) t
  have g := join_eq (f:=U c) (g:=d) (i:=14) (j:=3) (by decide +kernel) t
  have h := join_eq (f:=U d) (g:=U b) (i:=12) (j:=33) (by decide +kernel) t
  have ub : (U b).atN t = 9*b.atN t-1 := by unfold U b F.atN; dsimp; omega
  have uc : (U c).atN t = 9*c.atN t-1 := by unfold U c F.atN; dsimp; omega
  have ud : (U d).atN t = 9*d.atN t-1 := by unfold U d F.atN; dsimp; omega
  rw [uc] at g
  rw [ud,ub] at h
  exact ⟨f,g,h⟩

theorem chain {P : ℕ → Prop} (inv : Inv P) (t : ℕ) (h : Q P (c.atN t))
    (k : Q P (d.atN t)) : Q P (b.atN t) := by
  obtain ⟨u,v,w⟩ := meet t
  have a : P (b.atN t) ↔ P (c.atN t) := equal inv ⟨16,6,u⟩
  have e : P (9*c.atN t-1) ↔ P (d.atN t) := equal inv ⟨14,3,v⟩
  have f : P (9*d.atN t-1) ↔ P (9*b.atN t-1) := equal inv ⟨12,33,w⟩
  exact a.trans (h.trans (e.trans (k.trans f)))

theorem by_size {P : ℕ → Prop} (inv : Inv P) {n : ℕ}
    (row : n%576=82) (res : 2^33 ∣ 17*n+142)
    (ih : ∀ x, Valid x → x<n → Q P x) : Q P n := by
  obtain ⟨t,rfl⟩ := (covered n).mp ⟨row,res⟩
  obtain ⟨_,p,q,h,k,_⟩ := prices t
  exact chain inv t (ih _ p h) (ih _ q k)

#print axioms covered
#print axioms prices
#print axioms meet
#print axioms chain
#print axioms by_size
end Row314.Centre
