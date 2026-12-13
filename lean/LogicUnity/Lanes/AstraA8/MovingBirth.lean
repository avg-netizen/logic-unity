import LogicUnity.Lanes.AstraA8.MovingDistance

/-! A new six-entry row with a long distance to its third-last
parameter must either read below the old interval, or split this
parameter off from its donor during a later read. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

def LongRow (p d : ℕ) (q r : R) :=
  r.1.length=6 ∧ ¬Lower (p-1) r q ∧ p≤fromEnd r.1 3 ∧
    d≤fromEnd r.1 2-fromEnd r.1 3

theorem late_third (u : RowAt n q) (sz : q.1.length=6)
    (dom : Dom q i) (lt : i<cutLo q) (jump : cutLo q<act q i) :
    act q i=fromEnd q.1 3 := by
  obtain ⟨s,k⟩ := q
  change s.length=6 at sz
  obtain ⟨a,b,c,d,e,j,rfl⟩ : ∃ a b c d e j,s=[a,b,c,d,e,j] := by
    rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨j,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at sz ⊢
  have ne : j=e+1 := by
    have x : e=n := u.own
    rw [x];exact u.next
  subst j
  have inc := u.increasing
  simp [Increasing,List.pairwise_cons] at inc
  have st : StepAllowed 6 k := u.step
  unfold StepAllowed at st
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · exact only_two (by omega) (by omega) (by omega) (by omega) i dom lt jump
  exact only_three (by omega) (by omega) (by omega) (by omega) i dom lt jump

theorem WideCaller.third (w : WideCaller i y q) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) : y.op.f i=fromEnd q.1 3 := by
  obtain ⟨s,_,sz,_,f,len,_⟩ := w
  rw [f,len] at high
  rw [f]
  apply late_third (rowAt_last s.1) sz _ (by omega) high
  intro l
  unfold act at high
  rw [if_pos l] at high
  cases a : apEntry q.1 q.2 i with
  | none => rw [a] at high;exact False.elim (Nat.not_lt_zero _ high)
  | some z => exact ⟨z,rfl⟩

theorem LongRow.pull {f : ℕ→ℕ} {S : ℕ→Prop} {d : ℕ} (l : LongRow p d q (mapRow f t))
    (g : Ren k n S f) (sup : ∀ a∈t.1, S a)
    (low : ∀ a, S a → f a<p → f a=a) (pos : 3≤p) (cut : p≤k+1)
    (big : k<fromEnd t.1 3) (u : RowAt j t) : LongRow p d q t := by
  obtain ⟨sz,no,_,w⟩ := l
  refine ⟨by simpa [mapRow] using sz,?_,by omega,?_⟩
  · intro h
    apply no
    apply h.sub
    intro a m b
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rwa [low _ (sup x mx) (by omega)]
  have lt := fromEnd_strict u.increasing (by decide : 0<2) (by decide : 2<3) u.nontrivial
  change d≤fromEnd (t.1.map f) 2-fromEnd (t.1.map f) 3 at w
  rw [g.last,g.last,g.shift _ (by omega),g.shift _ big] at w
  omega

theorem no_long_repeat {T : Pat} {d : ℕ} (kt : K<+:T) (v : Valid T)
    (lo : 3≤p) (le : p≤K.length) (dist : d=K.length+1-p)
    (h : BoundedFrom K.length (p-1) q T)
    (m : r∈(T.take (p-1)++RawTransientClosure.copies p (T.drop (p-1)) n).drop T.length) :
    ¬LongRow p d q r := by
  intro l
  have len := kt.length_le
  rw [List.drop_append,List.drop_eq_nil_of_le (by rw [List.length_take];omega),List.nil_append] at m
  obtain ⟨t,mt,a,rfl⟩ := copies_origin (List.mem_of_mem_drop m)
  have ut := (row_mem v (List.mem_of_mem_drop mt)).choose_spec
  have hit := l.2.2.1
  change p≤fromEnd (t.1.map _) 3 at hit
  rw [(shift_ren lo a).last,sh] at hit
  have big : p-1<fromEnd t.1 3 := by split_ifs at hit <;> omega
  have tlong := l.pull (shift_ren lo a) (by intros;trivial)
    (by intro b _ low;unfold sh at *;split_ifs at low ⊢ <;> omega) lo (by omega) big ut
  have above : K.length+1≤fromEnd t.1 2 := by have := tlong.2.2.2;omega
  have mem := Five.in_drop v (List.mem_of_mem_drop mt) above
  rw [Nat.add_sub_cancel] at mem
  exact tlong.2.1 (h t mem)

#print axioms late_third
#print axioms WideCaller.third
#print axioms LongRow.pull
#print axioms no_long_repeat
end LogicUnity.Lanes.AstraA8.Transform
