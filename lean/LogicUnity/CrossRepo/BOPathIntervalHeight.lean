import LogicUnity.CrossRepo.BOPathIntervalImages

/-!
# A certificate pays for the entire literal height above any lower point
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


open Projection (calls calls_le)

theorem calls_below (s : ChainImage S) (v : Valid P) (c : Cert S P θ) :
    calls P ≤ θ (P.length+1) := by
  have h := acc_of_chainCert S s v c
  induction h generalizing θ with
  | intro P f ih =>
    apply calls_le (.intro _ f)
    intro Q t
    obtain ⟨ψ,d,l⟩ := cert_call_chain S s v c t
    obtain ⟨i,e⟩ := t
    exact (ih Q ⟨i,e⟩ (raw_call_valid v e) d).trans_lt l

theorem cert_above (v : Valid P) (c : Cert S P θ) (h : a<θ 0) :
    Cert (tail S a) P (down a ∘ θ) := by
  have eq (i : ℕ) (t : i≤P.length+1) : (up a ∘ down a ∘ θ) i=θ i :=
    raise (h.trans_le (c.le (Nat.zero_le _) t))
  constructor
  · intro i j l t
    apply (strict a).lt_iff_lt.mp
    change (up a ∘ down a ∘ θ) i < (up a ∘ down a ∘ θ) j
    rw [eq _ (l.le.trans t),eq _ t]
    exact c.mono _ _ l t
  · intro r w
    change S.Fact ((r.1.map (down a ∘ θ)).map (up a)) r.2
    rw [List.map_map]
    have d : r.1.map (up a ∘ down a ∘ θ)=r.1.map θ := by
      refine List.map_congr_left fun i u=>eq _ ?_
      obtain ⟨k,t,rfl⟩ := List.getElem_of_mem w
      exact ((v.rows k t).entry_le u).trans (by omega)
    rw [d]
    exact c.rows _ w

theorem interval_calls (v : Valid P) (c : Cert T.toSys P θ) (h : a<θ 0) :
    a+1+calls P ≤ θ (P.length+1) := by
  have k := calls_below (imageTail T a).chainImage v (cert_above v c h)
  exact ((strict a).monotone k).trans_eq (raise (h.trans_le (c.le (Nat.zero_le _) le_rfl)))

theorem interval_rank (v : Valid P) (c : Cert T.toSys P θ) (h : a<θ 0)
    (r : HasRankRaw P b) : a+1+b ≤ θ (P.length+1) :=
  (add_le_add le_rfl (Projection.rank_le_calls r)).trans (interval_calls v c h)

end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.calls_below
#print axioms LogicUnity.CrossRepo.BOPath.Interval.cert_above
#print axioms LogicUnity.CrossRepo.BOPath.Interval.interval_calls
#print axioms LogicUnity.CrossRepo.BOPath.Interval.interval_rank
