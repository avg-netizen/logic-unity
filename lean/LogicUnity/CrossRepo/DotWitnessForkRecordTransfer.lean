import LogicUnity.CrossRepo.DotWitnessForkRecord
import LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary

set_option maxHeartbeats 700000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised

/-- A smaller literal row at the height of the lower return, whose
period is longer than the column of its middle address. -/
def EarlierLive (B R c : ℕ) : Prop :=
  ∃ g : LTerm, evalL (R+1) g < 2^B-2^c ∧ actN (R+1) g B ≤ R

theorem earlier_iff_cell {B R c : ℕ} (br : B≤R) :
    EarlierLive B R c ↔ ∃ j, 0<j ∧ j<2^B-2^c ∧
      Width.cell (R+1) j (2^B) < 2^(R+1) := by
  constructor
  · rintro ⟨g,h,l⟩
    let j:=evalL (R+1) g
    have x:In (R+1) j:=evalL_range _ _
    have num:evalL (R+1) (shiftWord (j-1))=j:=
      RealizeTapePointwise.numeral_at x.1 x.2
    have act:actN (R+1) (shiftWord (j-1)) B≤R:=
      (RoadWitnessRigid.same_residue num).2 B |>.trans_le l
    have ns:¬Hit (R+1) j B:=fun H=>by
      have z:=(hit_iff (by omega) x).mp H
      omega
    exact ⟨j,x.1,h,lt_of_le_of_ne (x.mul (In.pow (by omega))).2 ns⟩
  · rintro ⟨j,j0,jl,jh⟩
    have jN:In (R+1) j:=⟨j0,(jl.le.trans (Nat.sub_le _ _)).trans (pow_le (by omega))⟩
    let g:=shiftWord (j-1)
    have num:evalL (R+1) g=j:=RealizeTapePointwise.numeral_at j0 jN.2
    have h:actN (R+1) g B≠R+1:=fun H=>jh.ne ((hit_iff (by omega) jN).mpr H)
    have b:actN (R+1) g B≤R+1:=sigN_le _ _
    exact ⟨g,num.trans_lt jl,by omega⟩

theorem no_upper_of_earlier {p n c : ℕ}
    (rB : Returns (2^(p+n)) (2^p))
    (rR : Returns (2^(p+n+n)) (2^p))
    (cp : 0<c) (cb : c<2^(p+n))
    (lower : Triple c (2^(p+n)) (2^(p+n+n)))
    (early : EarlierLive (2^(p+n)) (2^(p+n+n)) c) :
    ¬Triple (2^(p+n)) (2^(p+n+n)) (2^(p+n+n+n+n)) := by
  intro u
  obtain ⟨g,h,l⟩:=early
  exact (live_record rB rR cp cb lower u g h).not_ge l

/-- The first row with a long period is characterized by the absence
of earlier live rows, when the lower triple is already available. -/
theorem first_record {p n c : ℕ}
    (rB : Returns (2^(p+n)) (2^p))
    (cp : 0<c) (cb : c<2^(p+n))
    (lower : Triple c (2^(p+n)) (2^(p+n+n))) :
    ¬EarlierLive (2^(p+n)) (2^(p+n+n)) c ↔
    IsLeast {j : ℕ | 0<j ∧ j≤2^(2^(p+n+n)+1) ∧
      Width.cell (2^(p+n+n)+1) j (2^(2^(p+n))) < 2^(2^(p+n+n)+1)}
      (2^(2^(p+n))-2^c) := by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let v:=2^B-2^c
  have br:B≤R:=pow_le (by omega)
  have v0:0<v:=Nat.sub_pos_of_lt (pow_lt cb)
  have vN:v≤2^(R+1):=(Nat.sub_le _ _).trans (pow_le (by omega))
  have gv:actN (R+1) (shiftWord (v-1)) B=R:=
    (canonical_triple rB cp cb lower (N:=R+1) le_rfl).2.2.1
  have vhit:Width.cell (R+1) v (2^B)<2^(R+1):=by
    have w:In (R+1) v:=⟨v0,vN⟩
    exact lt_of_le_of_ne (w.mul (In.pow (by omega))).2 (fun H=>by
      have e:=(hit_iff (by omega) w).mp H
      omega)
  change ¬EarlierLive B R c ↔ IsLeast {j : ℕ | 0<j ∧ j≤2^(R+1) ∧
      Width.cell (R+1) j (2^B)<2^(R+1)} v
  rw [earlier_iff_cell br]
  constructor
  · intro h
    refine ⟨⟨v0,vN,vhit⟩,fun j m=>?_⟩
    exact le_of_not_gt (fun l=>h ⟨j,m.1,l,m.2.2⟩)
  · rintro h ⟨j,j0,jl,cell⟩
    exact jl.not_ge (h.2 ⟨j0,jl.le.trans vN,cell⟩)

/-- A finite action with a live value at address R strictly preserves
the order of every literal column up to 2^R. -/
theorem left_order {N R j v : ℕ} {h : LTerm} (RN : R≤N)
    (ha:actN N h R<N) (j0:0<j) (jv:j<v) (vR:v≤2^R) :
    Width.cell N (evalL N h) j < Width.cell N (evalL N h) v := by
  let x:=evalL N h
  have hx:In N x:=evalL_range _ _
  have vN:v≤2^N:=vR.trans (pow_le RN)
  rcases hx.2.eq_or_lt with eq|lt
  · change Width.cell N x j < Width.cell N x v
    rw [eq,Width.cell,Width.cell,(value_source _).top j0 (jv.le.trans vN),
      (value_source _).top (j0.trans jv) vN]
    exact jv
  have step : ∀ i : ℕ, 0 < i → i < v → Width.cell N x i < Width.cell N x (i+1) := by
    intro i ip iv
    exact cell_step hx lt ip (iv.trans_le vN)
      (no_top_before (rfl : evalL N h=x) hx lt RN ha ip (iv.le.trans vR))
  have run:∀ k,j+1+k≤v→Width.cell N x (j+1)+k≤Width.cell N x (j+1+k):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro kv
      have u:=ih (by omega)
      have a:=step (j+1+k) (by omega) (by omega)
      rw [show j+1+(k+1)=j+1+k+1 by omega]
      omega
  have a:=step j j0 jv
  have b:=run (v-(j+1)) (by omega)
  rw [Nat.add_sub_of_le (by omega : j+1≤v)] at b
  exact a.trans_le (le_trans (Nat.le_add_right _ _) b)

/-- Earlier live rows transport through every finite action that
maps the lower triple and preserves the upper return anchor. The
transport uses numeric order of actual Laver application, not only
preservation of the predicate Triple. -/
theorem earlier_transport {p n p' n' c c' : ℕ}
    (rB : Returns (2^(p+n)) (2^p))
    (rB' : Returns (2^(p'+n')) (2^p'))
    (cp:0<c) (cb:c<2^(p+n)) (cp':0<c') (cb':c'<2^(p'+n'))
    (lower : Triple c (2^(p+n)) (2^(p+n+n)))
    (h : LTerm)
    (rr:2^(p+n+n)≤2^(p'+n'+n'))
    (hC:actN (2^(p'+n'+n')+1) h c=c')
    (hB:actN (2^(p'+n'+n')+1) h (2^(p+n))=2^(p'+n'))
    (hR:actN (2^(p'+n'+n')+1) h (2^(p+n+n))=2^(p'+n'+n'))
    (early : EarlierLive (2^(p+n)) (2^(p+n+n)) c) :
    EarlierLive (2^(p'+n')) (2^(p'+n'+n')) c' := by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let B':=2^(p'+n')
  let R':=2^(p'+n'+n')
  let N:=R'+1
  let v:=2^B-2^c
  have RN:R<N:=Nat.lt_succ_of_le rr
  have br:B≤R:=pow_le (by omega)
  have vR:v≤2^R:=(Nat.sub_le _ _).trans (pow_le br)
  let g₀:=shiftWord (v-1)
  obtain ⟨gs,ga,gb,gv⟩:=canonical_triple rB cp cb lower (N:=N) (by omega)
  have gs':sigN N g₀=c:=gs
  have ga':actN N g₀ c=B:=ga
  have gb':actN N g₀ B=R:=gb
  have gv':evalL N g₀=v:=gv
  have sch:sigN N (.dot h g₀)=c':=by rw [sigN_app,gs',hC]
  have fir:actN N (.dot h g₀) c'=B':=by
    have z:=actN_app N h g₀ c
    rwa [hC,ga',hB] at z
  have sec:actN N (.dot h g₀) B'=R':=by
    have z:=actN_app N h g₀ B
    rwa [hB,gb',hR] at z
  have num:evalL N (.dot h g₀)=2^B'-2^c':=pinned rB' _ cp' cb' sch fir sec
  obtain ⟨g,eg,ag⟩:=early
  let j:=evalL (R+1) g
  let w:=shiftWord (j-1)
  have j0:0<j:=(evalL_range _ _).1
  have jv:j<v:=eg
  have wL:evalL (R+1) w=j:=RealizeTapePointwise.numeral_at j0 (jv.le.trans (vR.trans (pow_le (by omega))))
  have wN:evalL N w=j:=RealizeTapePointwise.numeral_at j0 (jv.le.trans (vR.trans (pow_le RN.le)))
  have same:=RoadWitnessRigid.same_residue (wL.trans (rfl : j=evalL (R+1) g))
  have wA:actN (R+1) w B≤R:=(same.2 B).trans_le ag
  have wA':actN N w B≤R:=by
    rw [actN_project (show R+1≤N by omega)] at wA
    omega
  refine ⟨.dot h w,?_ ,?_⟩
  · have jlt:=left_order RN.le (hR.trans_lt (Nat.lt_succ_self _)) j0 jv vR
    change value (2^N) (evalL N h) (evalL N w)<2^B'-2^c'
    change value (2^N) (evalL N h) (evalL N g₀)=_ at num
    rw [wN,←num,gv']
    exact jlt
  · have z:=actN_app N h w B
    rw [hB] at z
    change actN N (.dot h w) B'≤R'
    rw [z]
    exact (actN_mono N h wA').trans_eq hR

#print axioms earlier_iff_cell
#print axioms first_record
#print axioms no_upper_of_earlier
#print axioms left_order
#print axioms earlier_transport
end LogicUnity.CrossRepo.DotWitnessForkRecord
