import LogicUnity.CrossRepo.HeightWilkenTraceLift

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open Wilken2021
open ConeWilkenCompare (Frame Param)
open DotBuchholzWilken (Principal)
variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Parameters in a reading

A local bound on exposed calls gives membership in the Wilken
parameter hull. A stretched child only adds a call at a higher rank.
-/

theorem input_bound (p : Before F N j s u y) (q : Script F N (j+1) s x) :
    input F j x y < F.Ω (j+2) :=
  F.ladder.principal _ (F.ladder.principal _
    (F.ladder.strictMono (show j < j+2 by omega)) q.valid.low)
    (p.good.2.trans (F.ladder.lt_succ _))

theorem input_term (h : j < N) (p : Before F N j s u y) (q : Script F N (j+1) s x) :
    Term F N (input F j x y) :=
  Hull.add (Hull.add (omega_mem F h) q.valid.term) p.good.1

theorem omega_param (hi : i ≤ j) (hj : j < N) (l : F.Ω i < b) :
    Param F N i b (F.Ω j) := by
  rcases hi.eq_or_lt with rfl|h
  · exact Hull.lowβ l
  · rw [← theta_zero hj F.ladder]
    exact Hull.high h hj (F.ladder.pos _) (Hull.zero_mem F.ladder)

def Under (F : Frame) (N i : ℕ) (s : Trace) (b : O) : Prop :=
  ∀ a, Exposed i a s → ∀ x, Node F N i a x → x < b

theorem Under.inner (g : Under F N i s b) (ij : i ≤ j) (p : Exposed j t s) :
    Under F N i t b := fun _ h => g _ (p.compose h ij)

theorem Under.rest (g : Under F N i (.cons j t r) b) : Under F N i r b :=
  fun _ h => g _ h.rest

theorem script_param_of (p : Script F N j s y) (ij : i < j)
    (h : ∀ k a, HeightWilkenPattern.Outer k a s → ∀ x, Node F N k a x → Param F N i b x) :
    Param F N i b y := by
  induction s generalizing y with
  | nil => cases p; exact Hull.zero_mem F.ladder
  | cons k a r _ ih =>
    cases p with
    | @cons _ _ _ _ x v ki n w =>
      refine Hull.add ?_ (ih w fun _ _ g => h _ _ (.rest g))
      have e := h _ _ .here _ n
      unfold stretch
      split
      · rename_i q
        exact Hull.high ij q.2
          (n.valid.low.trans_le (F.ladder.strictMono.monotone (by omega))) e
      · exact e

theorem Node.param (p : Node F N j s y) (l : F.Ω i < b)
    (g : i ≤ j → Under F N i s b)
    (same : i = j → ∀ z, Node F N j s z → z < b) : Param F N i b y := by
  induction n : width s using Nat.strong_induction_on generalizing s j y with
  | h m ih =>
    rcases lt_trichotomy i j with ij|rfl|ji
    · have G := g ij.le
      have down (k : ℕ) (a : Trace) (v : Exposed k a s) (x : O) (h : Node F N k a x) :
          Param F N i b x := by
        apply ih _ (v.short.trans_eq n) h (fun ik => G.inner ik v) _ rfl
        rintro rfl
        exact G _ v
      cases p with
      | inheritAt _ v _ q => exact down _ _ v _ q
      | direct hk _ _ h q =>
        refine Hull.high ij hk (input_bound h q)
          (Hull.add (Hull.add (omega_param ij.le hk l)
            (script_param_of q (by omega) fun _ _ e => down _ _ (outer_exposed e))) ?_)
        cases h with
        | zero => exact Hull.zero_mem F.ladder
        | use e w => exact down _ _ e _ w
    · exact Hull.lowβ (same rfl _ p)
    · exact Hull.lowΩ (p.valid.low.trans_le (F.ladder.strictMono.monotone ji))

theorem input_param (p : Before F N j s u y) (q : Script F N (j+1) s x)
    (l : F.Ω j < b) (g : Under F N j s b) :
    Param F N j b (input F j x y) := by
  refine Hull.add (Hull.add (Hull.lowβ l) (script_param_of q (Nat.lt_succ_self _) ?_)) ?_
  · intro k a h z r
    have v := outer_exposed h
    apply r.param l (fun ik => g.inner ik v)
    rintro rfl
    exact g _ v
  · cases p with
    | zero => exact Hull.zero_mem F.ladder
    | use h r => exact Hull.lowβ (g _ h _ r)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.input_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.input_term
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Node.param
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.input_param

