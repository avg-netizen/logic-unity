import LogicUnity.CrossRepo.RealizeChartAnswer

/-!
# The comparison determined by a whole M call

The translation does not consult a model. Combine the computed copy
length and the literal request counts in descending order.
-/

namespace LogicUnity.CrossRepo.RealizeChartSteps
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}

def relay : List ℕ → Pat → ℕ → ℕ
  | [], _ => id
  | k :: ks, R =>
    relay ks (fullcomp R (k+1)) ∘ bump (k+1) (requests R k).length

def forward (P : Pat) : ℕ → ℕ :=
  match copied P with
  | none => id
  | some R => relay (schedule R) R ∘ bump P.length (R.length-P.length)

theorem relay_strict (ks : List ℕ) (P : Pat) : StrictMono (relay ks P) := by
  induction ks generalizing P with
  | nil => exact strictMono_id
  | cons k ks ih => exact (ih _).comp (bump_increasing ..)

theorem forward_strict (P : Pat) : StrictMono (forward P) := by
  unfold forward
  split
  · exact strictMono_id
  · exact (relay_strict _ _).comp (bump_increasing ..)

theorem relay_slots (ks : List ℕ) (h : Realized C j P T) (order : ks.Pairwise (· > ·))
    (items : ∀ k ∈ ks, ∃ i : k < P.length, suitable P[k].1 = true) (b : ℕ) :
    (interpret C j (finish ks P T)).1 (relay ks P b) = (interpret C j T).1 b := by
  induction ks generalizing P T b with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,suit⟩ := items k (by simp)
    obtain ⟨_,keep,len⟩ := fullcomp_post h.valid hk suit
    have next : ∀ i ∈ ks, ∃ hi : i < (fullcomp P (k+1)).length,
        suitable (fullcomp P (k+1))[i].1 = true := by
      intro i hi
      obtain ⟨ip,sp⟩ := items i (by simp [hi])
      have lt := (List.pairwise_cons.mp order).1 i hi
      have eq := keep.getElem (i:=i) (by rw [List.length_take]; omega)
      rw [List.getElem_take] at eq
      exact ⟨ip.trans_le len,(congrArg (fun r : Row × ℕ => suitable r.1) eq.symm).trans sp⟩
    rw [finish,relay,Function.comp_apply,
      ih (h.complete hk suit).1 (List.pairwise_cons.mp order).2 next,completion_slots h hk]

theorem forward_slots (h : Realized C j P T) (r : M P = some Q) :
    ∀ b ≤ P.length+1, (interpret C j (transient P T)).1 (forward P b) =
      (interpret C j T).1 b := by
  unfold M at r
  obtain ⟨R,e,rfl⟩ := Option.map_eq_some_iff.mp r
  have order : (schedule R).Pairwise (· > ·) :=
    List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
  have items : ∀ k ∈ schedule R, ∃ h : k < R.length, suitable R[k].1 = true := by
    intro k hk
    obtain ⟨m,s⟩ := List.mem_filter.mp hk
    have idx := List.mem_range.mp (List.mem_reverse.mp m)
    exact ⟨idx,by simpa only [List.getD_eq_getElem _ _ idx] using s⟩
  intro b hb
  rw [forward,RealizeQiTrace.transient,e]
  exact (relay_slots _ (h.copied e).1 order items _).trans ((copy_slots h e).2 _ hb)

theorem forward_top (h : Realized C j P T) (r : M P = some Q) :
    forward P (P.length+1) = Q.length+1 :=
  (h.transient r).1.mono.injective ((forward_slots h r _ le_rfl).trans (h.transient r).2.1.symm)

section Iterate
variable {Ω Y : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {B : EmbeddingAlgebra ℕ} {L : ComposeLaws B} {a : B.A}
local notation "s" => seed (M:=U)

theorem commutes (h : Realized L a P T) (r : M P = some Q) :
    ∀ x < s (P.length+2), D.includeOld (h.transient r).1.mono
      (shift U _ (forward_strict P) x) = D.includeOld h.mono x :=
  (D.through h.mono (h.transient r).1.mono _ _).mpr
    (fun k t => forward_slots h r k (Nat.le_of_lt_succ t))

theorem membership (h : Realized L a P T) (r : M P = some Q)
    (x : IterUlt U) (b : x < s (Q.length+2)) :
    D.includeOld (h.transient r).1.mono x ∈ Set.range (D.includeOld h.mono) ↔
      x ∈ Set.range (shift U _ (forward_strict P)) := by
  have u := (h.transient r).1.mono
  have v := (h.transient r).2.1
  rw [D.compare,range_iff]
  refine forall_congr' fun i => forall_congr' fun m => ?_
  have small := Nat.le_of_lt_succ ((slots_below x _).mp b i m)
  constructor
  · rintro ⟨k,e⟩
    have l := h.mono.le_iff_le.mp ((e.trans_le (u.monotone small)).trans_eq v)
    exact ⟨k,u.injective ((forward_slots h r k l).trans e)⟩
  · rintro ⟨k,rfl⟩
    have l := (forward_strict P).le_iff_le.mp (small.trans_eq (forward_top h r).symm)
    exact ⟨k,(forward_slots h r k l).symm⟩

end Iterate

end LogicUnity.CrossRepo.RealizeChartSteps

#print axioms LogicUnity.CrossRepo.RealizeChartSteps.forward_strict
#print axioms LogicUnity.CrossRepo.RealizeChartSteps.relay_slots
#print axioms LogicUnity.CrossRepo.RealizeChartSteps.forward_slots
#print axioms LogicUnity.CrossRepo.RealizeChartSteps.forward_top
#print axioms LogicUnity.CrossRepo.RealizeChartSteps.commutes
#print axioms LogicUnity.CrossRepo.RealizeChartSteps.membership
