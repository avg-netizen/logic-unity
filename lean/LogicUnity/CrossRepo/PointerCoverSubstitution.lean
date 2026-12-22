import LogicUnity.CrossRepo.PointerCoverLayoutCopies

/-!
# Literal Qi rank after substituting moving blocks at all roots
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}

/-- Unallocated addresses all carry the same dummy value. -/
def rates (d : ℕ) (r : ℕ → K) (p : ℕ) : K := if p < d then r p else 1

theorem rates_flat (d : ℕ) (r : ℕ → K) : Flat (rates d r) d := by
  intro p h
  simp [rates,not_lt.mpr h]

def amount (r : ℕ → K) (d : ℕ) (w : Word) := out (rates d r) d w

theorem amount_atom (r : ℕ → K) (w : Word) (l : p < d) :
    amount r d (w++[p]) = amount r d w + r p := by
  rw [amount,old _ _ l,show rates d r p=r p from if_pos l]
  rfl

theorem amount_copy (r : ℕ → K) (s : Word) (d : ℕ) (l : 0<t.length) :
    amount r d ((s++t)++[d+s.length]) =
      ⨆ m : ℕ, amount r d (s++RawPointerWords.blocks (d+s.length) t (2^(m+1))) := by
  rw [Nat.add_comm d]
  have a : Sees (id : K → K) := ⟨monotone_id,fun l f b => Flow.lim_le l f b⟩
  exact opened a (rates_flat d r) s l

theorem stock_atom (h : Stock d D r) (l : p < d)
    (u : 0<w.length → Solid (body 3 D d w) (amount r d w)) :
    Solid (body 3 D d (w++[p])) (amount r d (w++[p])) := by
  rw [amount_atom _ _ l]
  rcases eq_or_ne w [] with e|e
  · subst w
    rw [List.nil_append,root_empty _ _ _ l,show amount r d []=0 by rfl,zero_add]
    exact h p l
  rw [body_atom l]
  exact (u (List.length_pos_iff.mpr e)).sum (h p l)

theorem stock_link (h : Stock d D r) (l : 0<t.length)
    (b : Solid (body 3 D d (s++t)) (amount r d (s++t)))
    (k : ∀ m : ℕ, let w := s++RawPointerWords.blocks (d+s.length) t (2^(m+1))
      Solid (body 3 D d w) (amount r d w)) :
    Solid (body 3 D d ((s++t)++[d+s.length])) (amount r d ((s++t)++[d+s.length])) := by
  rw [body_link]
  rcases eq_or_ne s [] with q|q
  · subst s
    rw [List.nil_append,List.length_nil,Nat.add_zero] at *
    rw [amount,call _ _ l,rep_ord]
    exact b.first
  rw [amount_copy _ _ _ l,body_cat]
  rw [body_cat] at b
  refine basic.close b (point_gt (by rw [body_len];exact width_pos h.full (List.length_pos_iff.mpr q)))
    (by rw [write_len];exact width_pos h.full l) ?_
  intro m
  rw [←body_copies h]
  exact k m

def realizes (D : ℕ → Pat) (d : ℕ) (r : ℕ → K) (w : Word) (_ : K) :=
  ∀ u, lower d u = w → 0<u.length → Solid (body 3 D d u) (amount r d u)

theorem stock_closed (h : Stock d D r) : Closed (realizes D d r) := by
  constructor
  · intro u e l
    have := congrArg List.length e
    simp only [lower_len,List.length_nil] at this
    omega
  · intro w a k u e _
    obtain ⟨z,p,rfl,t,g⟩ := lower_end e
    exact stock_atom h (by unfold low at g;split at g <;>omega) (k z t)
  intro s t x f l b c w e _
  obtain ⟨u,v,rfl,y,q⟩ := lower_link e
  have lv : 0 < v.length := by rw [← lower_len (d:=d),q];exact l
  apply stock_link h lv
  · exact b _ (by rw [lower_cat,y,q]) (by simp only [List.length_append];omega)
  intro m
  have g : u.length=s.length := by simpa using congrArg List.length y
  apply c m
  · rw [lower_cat,lower_blocks,y,q,g]
  rw [List.length_append,RawPointerAccessible.blocks_len]
  exact Nat.add_pos_right _ (Nat.mul_pos lv (Nat.two_pow_pos _))

theorem substitute (h : Stock d D r) (l : 0<w.length) (ok : Allowed (lower d w)) :
    Solid (body 3 D d w) (amount r d w) :=
  (stock_closed h).all ok (rank_code ok) _ rfl l

#print axioms amount_copy
#print axioms stock_link
#print axioms substitute

end
end LogicUnity.CrossRepo.PointerCover.Stack
