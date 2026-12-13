import LogicUnity.Lanes.AstraA7.RepeatImage
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

def host (P : Pat) (h : ℕ) := P++[rt h]

def ReadyAt (P : Pat) (h : ℕ) (U : Pat) (p : ℕ) :=
  Under P (U++[pt p (U.length+1)]) ∧ Valid U ∧ LongTail U ∧
    3≤p ∧ p≤U.length ∧ Ranked (U++[pt p (U.length+1)]) ∧
    ∀ k,Carries (host P h) h (h+1) (spreadAt U p k)

/-- Only a W6 acting on a non-singleton interval. Its old source
already carries *every* finite repetition at the internal target. -/
def LaterSix (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      Ranked (Z++tr (action h (h+1) i j) D)

theorem point_eq (v : Valid U) (lo : 3≤p) :
    mapRow (rename h b c) (pt p (U.length+1))=
      pointRow h b c (c+(p-2)) (c+(body h b c U).length) := by
  have := v.base_len
  have sz := body_len v h b c
  simp [pt,mapRow,rename,pointRow,show p≠0 by omega,show p≠1 by omega,show U.length≠0 by omega];omega

theorem six_branch (hh : 3<h) (ad : P.length+1=h)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (u : Under Floor.F (host P h++D++S++[pointRow h (h+1) c j i])) :
    Branch (host P h++D++S++[pointRow h (h+1) c j i])
      (fun _=>host P h++D++S++tr (action h (h+1) i j) D) := by
  have g := AstraA9.under_floor _ u
  have gd := AstraA9.under_floor _ (floor_pre u
    ((List.prefix_append ..).trans (List.prefix_append ..)) (by simp [host];omega :
      2≤(host P h++D).length))
  have y := enclosed_good hh (by omega) (by simp [host];omega) z gd.valid gd.stable rd
  exact point_copy (y.get hh (by omega)).1 hh (by omega) (by simp [host];omega) eq
    (List.prefix_append ..) g.valid g.stable

theorem six_output (hh : 3<h) (ad : P.length+1=h) (test : LaterSix P h)
    (a : ReadyAt P h U p) (eq : h+1+D.length=c) (z : Enclosed h (h+1) D)
    (rd : Ranked (host P h++D)) (rz : Ranked (image (host P h++D) (rename h (h+1) c) U))
    (u : Under Floor.F (image (host P h++D) (rename h (h+1) c) U++
      [mapRow (rename h (h+1) c) (pt p (U.length+1))])) :
    Ranked (image (host P h++D) (rename h (h+1) c) U++
      [mapRow (rename h (h+1) c) (pt p (U.length+1))]) := by
  obtain ⟨_,v,_,lo,hi,_,k⟩ := id a
  by_cases n : 1<D.length
  · rw [point_eq v lo] at u ⊢
    have br := six_branch (S:=body h (h+1) c U) hh ad eq z rd u
    exact br.iff_rank.mpr (fun _=>test U p a D c eq n z rd rz u)
  have e : D=[pt h (h+1)] := by
    obtain ⟨B,rfl,_⟩ := z
    have : B=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append,List.length_singleton] at n;omega)
    simp [this]
  subst D
  subst c
  rw [←image_snoc v] at u ⊢
  have g := AstraA9.under_floor _ u
  have br := internal_read (V:=host P h) hh (by omega : h<h+1) (by simp [host];omega)
    v lo hi g.valid g.stable
  exact br.iff_rank.mpr fun m=>k _ _ _ rfl z rd (sub u (under_call (br.call m)))

#print axioms point_eq
#print axioms six_branch
#print axioms six_output
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
