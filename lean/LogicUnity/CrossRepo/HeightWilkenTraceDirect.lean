import LogicUnity.CrossRepo.HeightWilkenTraceSums
import LogicUnity.CrossRepo.HeightWilkenTraceRight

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
# Comparing letters with an explicit last exponent

If the exponent increases, so does the translated argument and all
parameters are available. Otherwise the earlier prefix on the right
dominates the entire left letter. Equality determines both pieces.
-/

theorem before_equal (H : Related F N n) (h : width s + width t ≤ n)
    (p : Before F N j s u x) (q : Before F N j t v y) (e : u = v) : x = y := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | use _ _ => exact ((call_pos ..).ne e).elim
  | use g r =>
    cases q with
    | zero => exact ((call_pos ..).ne' e).elim
    | use w z =>
      have a := g.short
      have b := w.short
      exact (H (by omega) r z).eq (le_antisymm (atom_mono e.le) (atom_mono e.ge))

structure Direct (F : Frame) (N j : ℕ) (s : Trace) (u x y : O) : Prop where
  rank : j < N
  low : Low N j (call N j s) s
  split : Split u (mass N s) (call N j s)
  prior : Before F N j s u y
  body : Script F N (j+1) s x

noncomputable def output (F : Frame) (N j : ℕ) (x y : O) : O :=
  theta F.Ω N j (input F j x y)

theorem Direct.node (p : Direct F N j s u x y) : Node F N j s (output F N j x y) :=
  .direct p.rank p.low p.split p.prior p.body

theorem Direct.smaller (H : Related F N n) (h : width s + width t ≤ n)
    (p : Direct F N j s u x y) (q : Direct F N j t v c d)
    (e : call N j s < call N j t) : output F N j x y < output F N j c d := by
  rcases lt_or_ge (mass N s) (mass N t) with l|l
  · have xl := (script_order H p.body q.body h).lt l
    have inp := input_lt p.rank q.body p.prior p.split p.body.valid.legal xl d
    have g : Under F N j s (output F N j c d) := by
      intro a z b w
      have width := z.short
      exact (H (by omega) w q.node).lt (w.valid.body.strict ((z.le_call N).trans_lt e))
    have arg := input_param p.prior p.body (omega_lt_input q.rank q.prior q.body) g
    exact theta_lt_theta p.rank inp q.node.valid.low (arg.mono zero_le le_rfl) p.node.valid.low
  · have le : call N j s ≤ v := by
      by_contra! b
      exact e.not_ge (q.split.eq.trans_le (call_suffix b l))
    have right := q.node.valid.low
    cases q.prior with
    | zero => exact ((call_pos ..).not_ge le).elim
    | use a v =>
      have width := a.short
      have b := (H (by omega) p.node v).le (atom_mono le)
      exact b.trans_lt (right_lt q.rank right v.valid.principal v.valid.low)

theorem Direct.align (H : Related F N n) (h : width s + width t ≤ n)
    (p : Direct F N j s u x y) (q : Direct F N j t v c d) :
    Align (atom N j s) (atom N j t) (output F N j x y) (output F N j c d) := by
  refine ⟨fun e => p.smaller H h q (index_lt e), ?_,
    fun e => q.smaller H (by omega) p (index_lt e)⟩
  intro l
  have eq := le_antisymm (q.body.valid.legal.index_le l.le) (p.body.valid.legal.index_le l.ge)
  have a := q.split
  rw [← eq] at a
  obtain ⟨e, f⟩ := p.split.unique a
  rw [(script_order H p.body q.body h).eq e, before_equal H h p.prior q.prior f]

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.before_equal
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Direct.smaller
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Direct.align

