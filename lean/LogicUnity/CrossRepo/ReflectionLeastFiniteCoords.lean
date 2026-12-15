import LogicUnity.CrossRepo.ReflectionLeastSelectors

/-! Executable finite coordinates for both local least placements.
This is the arithmetic used by an ordered signed forest allocator. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastFiniteCoords

open Ordinal Order LeastSelectors
open TransfiniteWaveInduction (rho cutoff)
abbrev O := Ordinal.{0}

structure Coord where
  major : ℕ
  minor : ℕ
  offset : ℕ
  deriving DecidableEq, Repr

noncomputable def ordinal (x : Coord) : O :=
  cutoff*(x.major:O)+rho*(x.minor:O)+(x.offset:O)

def index (n : ℕ) : ℕ := n/2 + if n%2=0 then 0 else 1

def bump (n : ℕ) : ℕ := 2*index n+1

def nextSmall (x : Coord) : Coord := ⟨x.major,bump x.minor,0⟩
def endSmall (x : Coord) : Coord := ⟨x.major,bump x.minor+1,0⟩
def nextLarge (x : Coord) : Coord := ⟨bump x.major,0,0⟩
def endLarge (x : Coord) : Coord := ⟨bump x.major+1,0,0⟩
def nextFree (x : Coord) : Coord := ⟨x.major,x.minor,x.offset+1⟩

theorem nextFree_val (x : Coord) : ordinal (nextFree x)=ordinal x+1 := by
  simp only [ordinal,nextFree,Nat.cast_succ,add_assoc]

theorem nat_short (n : ℕ) : (n:O) < rho :=
  (natCast_lt_omega0 n).trans_le (Ordinal.right_le_opow ω one_lt_omega0)

theorem residual_short (n k : ℕ) : rho*(n:O)+(k:O) < cutoff := by
  rw [theta_eq]
  have h : rho*(n:O)+(k:O) < rho*((n:O)+1) := by
    rw [mul_add,mul_one]
    exact (isNormal_add_right _).strictMono (nat_short k)
  have r : (n:O)+1 < rho := by rw [←Nat.cast_succ]; exact nat_short (n+1)
  exact h.trans ((isNormal_mul_right WaveGeometry.rho_pos).strictMono r)

theorem ordinal_bound (x : Coord) : ordinal x < TwoScaleCore.G rho := by
  change ordinal x < TransfiniteWaveInduction.D cutoff
  rw [theta_eq]
  have geom : TransfiniteWaveInduction.D (rho*rho)=cutoff*rho := by
    rw [TransfiniteWaveInduction.D,←mul_assoc (2:O) rho rho,
      show 2*rho=rho from WaveGeometry.two_mul_rho,←mul_assoc,←theta_eq]
  rw [geom]
  have h : ordinal x < cutoff*((x.major:O)+1) := by
    rw [ordinal,add_assoc,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono (residual_short _ _)
  exact h.trans ((isNormal_mul_right FirstLongWave.cutoff_pos).strictMono
    (by rw [←Nat.cast_succ]; exact nat_short _))

theorem div_small (x : Coord) : ordinal x/rho=rho*(x.major:O)+(x.minor:O) := by
  rw [ordinal,theta_eq,mul_assoc,←mul_add,mul_add_div _ (b := rho) WaveGeometry.rho_pos.ne',
    div_eq_zero_of_lt (nat_short _),add_zero]

theorem div_large (x : Coord) : ordinal x/cutoff=(x.major:O) := by
  rw [ordinal,add_assoc,mul_add_div _ FirstLongWave.cutoff_pos.ne',
    div_eq_zero_of_lt (residual_short _ _),add_zero]

private theorem cast_index (n : ℕ) :
    (index n:O)=(n:O)/2 + if (n:O)%2=0 then 0 else 1 := by
  have m : ((n%2:ℕ):O)=(n:O)%2 := by simpa only [Nat.cast_ofNat] using (Ordinal.natCast_mod n 2)
  simp only [index,Nat.cast_add,Ordinal.natCast_div,Nat.cast_ofNat,←m,Nat.cast_eq_zero]
  split <;> simp

theorem small_slot (x : Coord) : slot rho (ordinal x)=rho*(x.major:O)+(index x.minor:O) := by
  unfold slot
  rw [div_small]
  have two : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)
  have twice : 2*(rho*(x.major:O))=rho*(x.major:O) := by
    rw [←mul_assoc,show 2*rho=rho from WaveGeometry.two_mul_rho]
  have quot : (rho*(x.major:O)+(x.minor:O))/2 =
      rho*(x.major:O)+(x.minor:O)/2 := by
    conv_lhs => rw [←twice]
    rw [mul_add_div _ two.ne']
  have rem : (rho*(x.major:O)+(x.minor:O))%2=(x.minor:O)%2 := by
    conv_lhs => rw [←twice]
    exact mul_add_mod_self _ _ _
  rw [quot,rem,cast_index,add_assoc]

theorem large_slot (x : Coord) : slot cutoff (ordinal x)=(index x.major:O) := by
  rw [slot,div_large,cast_index]

theorem nextSmall_val (x : Coord) : ordinal (nextSmall x)=head rho (ordinal x) := by
  rw [head,small_slot,mul_add (2:O),←mul_assoc (2:O) rho,show 2*rho=rho from WaveGeometry.two_mul_rho,
    add_assoc,mul_add rho]
  simp only [ordinal,nextSmall,bump,Nat.cast_add,Ordinal.natCast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,add_zero,theta_eq,mul_assoc]

theorem endSmall_val (x : Coord) : ordinal (endSmall x)=roof rho (ordinal x) := by
  rw [roof,small_slot,mul_add (2:O),←mul_assoc (2:O) rho,show 2*rho=rho from WaveGeometry.two_mul_rho,
    add_assoc,mul_add rho]
  simp only [ordinal,endSmall,bump,Nat.cast_add,Ordinal.natCast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,add_zero,theta_eq,mul_assoc,add_assoc,show (1:O)+1=2 by norm_num]

theorem nextLarge_val (x : Coord) : ordinal (nextLarge x)=head cutoff (ordinal x) := by
  rw [head,large_slot]
  simp only [ordinal,nextLarge,bump,Nat.cast_add,Ordinal.natCast_mul,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero]

theorem endLarge_val (x : Coord) : ordinal (endLarge x)=roof cutoff (ordinal x) := by
  rw [roof,large_slot]
  simp only [ordinal,endLarge,bump,Nat.cast_add,Ordinal.natCast_mul,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,add_assoc,show (1:O)+1=2 by norm_num]

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastFiniteCoords

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastFiniteCoords.nextSmall_val
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastFiniteCoords.nextLarge_val
