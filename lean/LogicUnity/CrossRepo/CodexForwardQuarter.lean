import LogicUnity.CrossRepo.CodexForwardUnique

/-!
# A late offset costs four times an earlier one

In the final block of eight, a live offset fixing the midpoint
gives another offset with its critical point at the block start.
The latter reaches the cut at a quarter of the original price or
less. This is an unconditional finite-action estimate.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Scale Returns pow_le pow_lt Triple triple_iff)
open GeminiWitnessForwardFiveD (fork_d2_of_dvd)

variable {a N : ℕ} {h : LTerm}

theorem cut_quarter_strong (dv : 8 ∣ a) (rn : 2^(a+8) < N)
    (lo : 2^(a+4) < sigN N h) (hi : sigN N h < 2^(a+8))
    (live : actN N h (2^(a+8)) < N) :
    ∃ g, sigN N g = 2^a ∧ 4 * 2^(a+8) ≤ actN N g (2^a) ∧
      4 * actN N g (2^(a+8)) ≤ actN N h (2^(a+8)) := by
  let A := 2^a
  let C := 2^(a+2)
  let M := 2^(a+4)
  let R := 2^(a+8)
  have ac : A < C := pow_lt (by omega)
  have cm : C < M := pow_lt (by omega)
  have mr : M < R := pow_lt (by omega)
  have first : Triple A M R := (Scale.divides (n:=3) dv).jump
  have second : Triple C M R := fork_d2_of_dvd dv
  have dv' : 2^2 ∣ a+4 := dvd_add ((by decide : 2^2 ∣ 8).trans dv) (dvd_refl _)
  have ret : Returns R M := (Scale.divides dv').returns
  obtain ⟨y,t,ry,yt,price,tr⟩ := ret.reduce h rn hi (actN_fix lo) live
  have ct := tr.back yt second cm mr ry
  have tn := price.trans_lt live
  obtain ⟨v,crit,vy,vt⟩ := (triple_iff ((cm.trans mr).trans rn) (yt.trans tn) tn).mp ct
  have vp := (actN_mono N v ry).trans_eq vt
  have vr := vp.trans_lt tn
  have am : actN N v A = A := actN_fix (ac.trans_eq crit.symm)
  have vz := actN_fix ((Nat.two_pow_pos _).trans_eq crit.symm)
  have big : 4*R ≤ actN N v M := by
    have gr := RealizeTapePointwise.growth (p:=a+2) (n:=2) vz
      ((actN_mono N v mr.le).trans_lt vr)
    exact (Nat.mul_le_mul_left 4 (ry.trans_eq vy.symm)).trans gr
  have u := first.transport (ac.trans cm) mr rn vr
  rw [am] at u
  have mn := (actN_mono N v mr.le).trans_lt vr
  obtain ⟨g,sg,gv,gg⟩ := (triple_iff ((ac.trans (cm.trans mr)).trans rn) mn vr).mp u
  have x : 2^(a+8+2) ≤ actN N v M := by
    rw [pow_add _ (a+8),Nat.mul_comm];exact big
  have bound := (actN_mono N g x).trans_eq gg
  have gz := actN_fix ((Nat.two_pow_pos _).trans_eq sg.symm)
  have gr := RealizeTapePointwise.growth (p:=a+8) (n:=2) gz (bound.trans_lt vr)
  exact ⟨g,sg,big.trans_eq gv.symm,gr.trans (bound.trans (vp.trans price))⟩

theorem cut_quarter (dv : 8 ∣ a) (rn : 2^(a+8) < N)
    (lo : 2^(a+4) < sigN N h) (hi : sigN N h < 2^(a+8))
    (live : actN N h (2^(a+8)) < N) :
    ∃ g, sigN N g = 2^a ∧ 4 * actN N g (2^(a+8)) ≤ actN N h (2^(a+8)) := by
  obtain ⟨g,sg,_,price⟩ := cut_quarter_strong dv rn lo hi live
  exact ⟨g,sg,price⟩

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.cut_quarter
