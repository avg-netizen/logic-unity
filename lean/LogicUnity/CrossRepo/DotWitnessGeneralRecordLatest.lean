import LogicUnity.CrossRepo.DotWitnessGeneralRecordTransfer

/-! The latest lower-half record and all its reply coordinates
are unique for the first matching numeral of any signature. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeTapePointwise
open RealizeCompletion.Raised (move move_self move_add move_lt move_word project_hit)

def First (s:Signature) (p x:ℕ):Prop := IsLeast {y | Slice s p y} x
def Low (s:Signature) (p x:ℕ):Prop := Slice s p x ∧ x+x<2^p
def Record (s:Signature) (p:ℕ):Prop := ∃ x,Low s p x
def ReqsBelow {n:ℕ} (s:Signature) (req:Fin n→ℕ):Prop:=∀ i,req i<s.lastSource
def Reply {n:ℕ} (req:Fin n→ℕ) (p x:ℕ):Fin n→ℕ :=
  fun i=>actN (p+1) (numeral x) (req i)

theorem Slice.no_midpoint {s:Signature} {p x:ℕ} (bd:Bounded s p)
    (a:Slice s (p+1) x):x≠2^p := by
  intro eq
  have e:evalL (p+1+1) (numeral x)=x:=
    RealizeTapePointwise.numeral_at a.1 (a.2.1.le.trans (pow_le (Nat.le_succ _)))
  have v:p≤sigN (p+1+1) (numeral x):=
    (sigN_at_table _ (by omega)).2 (by rw [e,eq])
  rw [a.2.2.1] at v
  exact bd.1.not_ge v

theorem Slice.retract {s:Signature} {b p x:ℕ} (bd:Bounded s b) (bp:b≤p)
    (e:Slice s p x):
    ∃ z, b≤z ∧ z≤p ∧ ∃ y,Slice s z y ∧ (z=b ∨ y+y<2^z) ∧ x=move z p y := by
  induction p,bp using Nat.le_induction generalizing x with
  | base=>exact ⟨_,le_rfl,le_rfl,x,e,Or.inl rfl,(move_self _ _).symm⟩
  | succ p bp ih=>
    rcases lt_or_ge x (2^p) with lo|hi
    · exact ⟨_,Nat.le_succ_of_le bp,le_rfl,x,e,Or.inr (by rw [pow_succ];omega),(move_self _ _).symm⟩
    · have strict:2^p<x:=lt_of_le_of_ne hi (e.no_midpoint (bd.mono bp)).symm
      have cut:2^(p+1)-2^p<x:=by rw [pow_succ];omega
      obtain ⟨w,ww,rfl⟩:=e.prev (bd.mono bp) (Nat.lt_succ_self p) cut
      obtain ⟨z,bz,zp,y,yy,cond,rfl⟩:=ih ww
      exact ⟨z,bz,Nat.le_succ_of_le zp,y,yy,cond,move_add zp (Nat.le_succ _) _⟩

theorem First.last {s:Signature} {z p x y:ℕ} (first:First s p x)
    (bd:Bounded s z) (zp:z≤p) (e:x=move z p y) (a:Slice s z y):
    First s z y ∧ ∀ t,z<t→t≤p→¬Record s t := by
  constructor
  · refine ⟨a,fun w ww=>?_⟩
    have k:=first.2 (ww.transport bd zp)
    rw [e] at k
    exact Nat.le_of_add_le_add_left k
  intro t zt tp ⟨w,ww,lo⟩
  have k:=first.2 (ww.transport (bd.mono zt.le) tp)
  rw [e] at k
  exact (move_lt lo zt tp a.1).not_ge k

theorem Low.unique {s:Signature} {z t p x y:ℕ} (a:Low s z x) (b:Low s t y)
    (zp:z≤p) (tp:t≤p) (e:move z p x=move t p y):
    z=t ∧ x=y := by
  rcases lt_trichotomy z t with lt|rfl|lt
  · exact ((move_lt b.2 lt tp a.1.1).ne e.symm).elim
  · exact ⟨rfl,Nat.add_left_cancel e⟩
  · exact ((move_lt a.2 lt zp b.1.1).ne e).elim

theorem Slice.reply_transport {s:Signature} {n z p x:ℕ} {req:Fin n→ℕ}
    (a:Slice s z x) (bd:Bounded s z) (zp:z≤p) (rb:ReqsBelow s req):
    Reply req p (move z p x)=Reply req z x := by
  rcases zp.lt_or_eq with lt|rfl
  · funext i
    have az:req i<z:=(rb i).trans bd.2.1
    have hlt:actN (z+1) (numeral x) (req i)<z:=by
      have h:=a.2.2.2.1
      have r:actN (z+1) (numeral x) s.lastSource<z+1:=h.trans_lt (Nat.lt_succ_self _)
      exact (actN_strict_active (rb i) ((actN_mono _ _ (rb i).le).trans_lt r)).trans_eq h
    have eq:evalL (p+1) (numeral (move z p x))=
        evalL (p+1) (.dot (pairWord z p) (numeral x)):=by
      have iv:=RealizeCompletion.Raised.move_interval lt a.1 a.2.1
      exact (RealizeTapePointwise.numeral_at (zero_le.trans_lt iv.1)
        (iv.2.le.trans (pow_le (Nat.le_succ _)))).trans (move_word lt a.1 a.2.1.le).symm
    exact ((RoadWitnessRigid.same_residue eq).2 _).trans
      ((pair_shift_preserves_pin lt az hlt _).2 rfl)
  · simp only [move_self]

theorem First.latest_reply {s:Signature} {n b p x:ℕ} {req:Fin n→ℕ}
    (bd:Bounded s b) (bp:b≤p) (rb:ReqsBelow s req) (first:First s p x):
    ∃ z y,b≤z∧z≤p∧First s z y∧(z=b∨Low s z y)∧
      (∀ t,z<t→t≤p→¬Record s t)∧x=move z p y∧Reply req p x=Reply req z y := by
  obtain ⟨z,bz,zp,y,sl,cond,eq⟩:=first.1.retract bd bp
  obtain ⟨f,last⟩:=first.last (bd.mono bz) zp eq sl
  exact ⟨z,y,bz,zp,f,cond.imp id (fun lo=>⟨sl,lo⟩),last,eq,
    eq.symm ▸ sl.reply_transport (bd.mono bz) zp rb⟩

#print axioms Slice.retract
#print axioms Low.unique
#print axioms Slice.reply_transport
#print axioms First.latest_reply
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
