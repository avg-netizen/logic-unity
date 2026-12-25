import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent

/-! The terminal-roof transport is independent of the shape,
dyadic spacing, stride, or number of fixed row pins. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply RealizeLaverLimit RealizeTapePointwise
open RealizeCompletion.Raised

structure Signature where
  crit : ℕ
  lastSource : ℕ
  fixed : List (ℕ × ℕ)
  deriving Repr

def Bounded (s:Signature) (z:ℕ):Prop :=
  s.crit < z ∧ s.lastSource < z ∧ ∀ a ∈ s.fixed, a.1 < z ∧ a.2 < z

theorem Bounded.mono {s:Signature} {z p:ℕ} (bd:Bounded s z) (zp:z≤p):
    Bounded s p :=
  ⟨bd.1.trans_le zp,bd.2.1.trans_le zp,fun a ha=>⟨(bd.2.2 a ha).1.trans_le zp,
    (bd.2.2 a ha).2.trans_le zp⟩⟩

def WordMatch (s:Signature) (p:ℕ) (w:LTerm):Prop :=
  sigN (p+1) w = s.crit ∧ actN (p+1) w s.lastSource = p ∧
    ∀ a ∈ s.fixed, actN (p+1) w a.1 = a.2

def numeral (x:ℕ):LTerm:=shiftWord (x-1)

def Slice (s:Signature) (p x:ℕ):Prop :=
  0<x ∧ x<2^p ∧ WordMatch s p (numeral x)

theorem WordMatch.same {s:Signature} {p:ℕ} {w v:LTerm}
    (e:evalL (p+1) w=evalL (p+1) v):
    WordMatch s p w ↔ WordMatch s p v := by
  obtain ⟨c,a⟩:=RoadWitnessRigid.same_residue e
  unfold WordMatch
  simp only [c,a]

theorem WordMatch.low {s:Signature} {p:ℕ} (bd:Bounded s p) {w:LTerm}
    (m:WordMatch s p w):evalL (p+1) w < 2^p := by
  exact RoadWitnessRigid.bit_clear (N:=p+1) (Nat.lt_succ_self _) m.2.1 bd.2.1

theorem WordMatch.slice {s:Signature} {p:ℕ} (bd:Bounded s p) {w:LTerm}
    (m:WordMatch s p w):Slice s p (evalL (p+1) w) := by
  have ran:=evalL_range (p+1) w
  exact ⟨ran.1,m.low bd,(WordMatch.same (RealizeTapePointwise.numeral_at ran.1 ran.2).symm).1 m⟩

theorem project_sig_hit {w:LTerm} {z p c:ℕ} (zp:z≤p)
    (e:sigN (z+1) w=c) (cz:c≤z):sigN (p+1) w=c := by
  rw [sigN_project (Nat.succ_le_succ zp)] at e
  exact (min_eq_iff.mp e).elim (fun o=>(Nat.not_succ_le_self _ (o.1.trans_le cz)).elim)
    (fun o=>o.1)

theorem pair_shift_preserves_crit {z p c:ℕ} (zp:z<p) (cz:c<z) (w:LTerm):
    sigN (p+1) (.dot (pairWord z p) w)=c ↔ sigN (z+1) w=c := by
  obtain ⟨sig,hit⟩:=pair_actions zp (Nat.lt_succ_self _)
  rw [sigN_app,sigN_project (N:=p+1) (Nat.succ_le_succ zp.le)]
  constructor
  · intro eq
    have low:sigN (p+1) w < z:=by
      by_contra! high
      have ge:=actN_mono (p+1) (pairWord z p) high
      rw [hit,eq] at ge
      exact cz.not_ge (zp.le.trans ge)
    rw [actN_fix (low.trans_eq sig.symm)] at eq
    rw [eq,min_eq_right (cz.le.trans (Nat.le_succ _))]
  · intro e
    have ec:sigN (p+1) w=c:=
      project_sig_hit zp.le (by rwa [sigN_project (N:=p+1) (Nat.succ_le_succ zp.le)]) cz.le
    rw [ec,actN_fix (cz.trans_eq sig.symm)]

theorem pair_shift_preserves_pin {z p a b:ℕ} (zp:z<p) (az:a<z) (bz:b<z) (w:LTerm):
    actN (p+1) (.dot (pairWord z p) w) a=b ↔ actN (z+1) w a=b := by
  obtain ⟨sig,hit⟩:=pair_actions zp (Nat.lt_succ_self _)
  have e:=actN_app (p+1) (pairWord z p) w a
  rw [actN_fix (az.trans_eq sig.symm)] at e
  rw [e,actN_project (N:=p+1) (Nat.succ_le_succ zp.le)]
  constructor
  · intro eq
    have low:actN (p+1) w a<z:=by
      by_contra! high
      have ge:=actN_mono (p+1) (pairWord z p) high
      rw [hit,eq] at ge
      exact bz.not_ge (zp.le.trans ge)
    rw [actN_fix (low.trans_eq sig.symm)] at eq
    rw [eq,min_eq_right (bz.le.trans (Nat.le_succ _))]
  · intro e
    have ec:actN (p+1) w a=b:=
      project_hit zp.le (by rwa [actN_project (N:=p+1) (Nat.succ_le_succ zp.le)]) bz.le
    rw [ec,actN_fix (bz.trans_eq sig.symm)]

theorem word_move_iff {s:Signature} {z p:ℕ} (zp:z<p) (bd:Bounded s z) (w:LTerm):
    WordMatch s p (.dot (pairWord z p) w) ↔ WordMatch s z w := by
  unfold WordMatch
  rw [pair_shift_preserves_crit zp bd.1,move_image zp bd.2.1]
  constructor
  · rintro ⟨c,h,q⟩
    exact ⟨c,h,fun a ha=>(pair_shift_preserves_pin zp (bd.2.2 a ha).1 (bd.2.2 a ha).2 w).1 (q a ha)⟩
  · rintro ⟨c,h,q⟩
    exact ⟨c,h,fun a ha=>(pair_shift_preserves_pin zp (bd.2.2 a ha).1 (bd.2.2 a ha).2 w).2 (q a ha)⟩

theorem slice_move_iff {s:Signature} {z p x:ℕ} (zp:z<p) (bd:Bounded s z)
    (xp:0<x) (xz:x<2^z):
    Slice s p (move z p x) ↔ Slice s z x := by
  have iv:=move_interval zp xp xz
  have e:=move_word zp xp xz.le
  have rn:evalL (p+1) (numeral (move z p x))=move z p x:=
    RealizeTapePointwise.numeral_at (zero_le.trans_lt iv.1) (iv.2.le.trans (pow_le (Nat.le_succ _)))
  have eq:evalL (p+1) (numeral (move z p x))=
      evalL (p+1) (.dot (pairWord z p) (numeral x)):=rn.trans e.symm
  unfold Slice
  rw [WordMatch.same eq,word_move_iff zp bd]
  simp only [xp,xz,iv.2,zero_le.trans_lt iv.1,true_and]

theorem Slice.transport {s:Signature} {z p x:ℕ} (a:Slice s z x) (bd:Bounded s z) (zp:z≤p):
    Slice s p (move z p x) := by
  rcases zp.lt_or_eq with lt|rfl
  · exact (slice_move_iff lt bd a.1 a.2.1).2 a
  · simpa only [move_self] using a

theorem Slice.prev {s:Signature} {z p y:ℕ} (a:Slice s p y) (bd:Bounded s z)
    (zp:z<p) (yr:2^p-2^z<y):
    ∃ x,Slice s z x∧y=move z p x := by
  obtain ⟨x,xp,xz,rfl⟩:=(move_iff zp).1 ⟨yr,a.2.1⟩
  exact ⟨x,(slice_move_iff zp bd xp xz).1 a,rfl⟩

#print axioms WordMatch.slice
#print axioms word_move_iff
#print axioms slice_move_iff
#print axioms Slice.prev
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
