import LogicUnity.CrossRepo.RoadCrossRootMixAll

/-!
# CROSS-ROOT: the action of a word on ranks, for any parts and letters

`Moves S f`: over a block of ε rank `r`, the segment `S` gives a block of rank `f r`; `f` is
monotone and increases ranks. Steps with letters move, and words and closings of moving segments
move. `Moves.row`: a closing or smallest interior row has the same rank over the ranks `r` and
`r'` when `r ≤ r' ≤ f r`. So a closing may be computed over any larger rank that one pass of the
word reaches.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {L M S S' : ℕ → Pat} {G H : O → O} {U V X : Pat} {z r r' p β y : O} {f g : O → O} {o : Op}

structure Moves (S : ℕ → Pat) (f : O → O) : Prop where
  seg : Segment S
  mono : Monotone f
  le : ∀ r, r ≤ f r
  run : ∀ ⦃V : Pat⦄ ⦃r : O⦄, Block V r → 0 < V.length → (ω:O)^r = r →
    Block (V ++ S (slot V)) (f r) ∧ (ω:O)^(f r) = f r

theorem offset_mono (n : IsNormal G) : Monotone (offset G) := fun _ _ h =>
  (offset_spec n _).2 (h.trans_lt (offset_spec n _).1)

/-- A step with a letter. -/
theorem moves_atom (j : Jumps L G) (h : 0 < β)
    (w : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) : Moves S (fun r => tailF G r β) := by
  obtain ⟨ξ,rfl⟩ := one_add_form h.ne'
  have ep0 : (ω:O)^(ε_ (0:O)) = ε_ (0:O) := omega0_opow_epsilon 0
  refine ⟨(w (tail_adv j ep0)).1,fun a b h => ?_,fun r => ?_,fun V r hV l e => ?_⟩
  · simp only [tail_add]
    exact j.normal.strictMono.monotone (add_le_add_left (offset_mono j.normal h) ξ)
  · simp only [tail_add]
    exact (offset_spec j.normal r).1.le.trans (j.normal.strictMono.monotone le_self_add)
  · have act := (w (tail_adv j e)).2
    have b := act (a:=0) (by rw [tail_zero]; exact hV) l
    rw [zero_add] at b
    exact ⟨b,tail_eps j e _⟩

theorem Moves.two (a : Moves S f) (b : Moves S' g) : Moves (Calc.two S S') (g ∘ f) := by
  refine ⟨segment_two a.seg b.seg,b.mono.comp a.mono,fun r => (a.le r).trans (b.le _),
    fun V r hV l e => ?_⟩
  obtain ⟨b1,e1⟩ := a.run hV l e
  rw [two_at]
  exact b.run b1 (by rw [List.length_append]; omega) e1

/-- The limit of the iterates. -/
noncomputable def limF (f : O → O) (r : O) : O := ⨆ n : ℕ, f^[2^(n+1)] r

theorem Moves.iter_mono (m : Moves S f) (n : ℕ) : Monotone f^[n] := m.mono.iterate n

theorem Moves.iter_le (m : Moves S f) (r : O) : ∀ {a b : ℕ}, a ≤ b → f^[a] r ≤ f^[b] r := by
  intro a b h
  exact monotone_nat_of_le_succ (f:=fun n => f^[n] r)
    (fun n => by rw [Function.iterate_succ_apply']; exact m.le _) h

theorem Moves.lim_ge (m : Moves S f) (r : O) (n : ℕ) : f^[n] r ≤ limF f r :=
  (m.iter_le r (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ n)))).trans
    (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] r) n)

theorem Moves.lim_step (m : Moves S f) (r : O) : limF f (f r) = limF f r := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n =>
    (m.iter_mono _ (m.le r)).trans (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] (f r)) n))
  rw [← Function.iterate_succ_apply]
  exact m.lim_ge r _

theorem Moves.lim_mono (m : Moves S f) : Monotone (limF f) := fun _ _ h =>
  Ordinal.iSup_le fun n => (m.iter_mono _ h).trans (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] _) n)

theorem Moves.times (m : Moves S f) (hV : Block V r) (l : 0 < V.length) (e : (ω:O)^r = r) :
    ∀ n : ℕ, Block (Product.sequence V (S (slot V)) n) (f^[n] r) ∧ (ω:O)^(f^[n] r) = f^[n] r
  | 0 => ⟨by rw [Product.sequence_zero]; exact hV,e⟩
  | n+1 => by
    obtain ⟨b,e'⟩ := m.times hV l e n
    rw [Function.iterate_succ_apply',m.seg.repeat_step l]
    exact m.run b (by rw [Product.sequence,List.length_append]; omega) e'

theorem eps_sup {g : ℕ → O} (h : ∀ n, (ω:O)^(g n) = g n) : (ω:O)^(⨆ n, g n) = ⨆ n, g n := by
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact congrArg _ (funext h)

theorem Moves.close (m : Moves S f) (hV : Block V r) (l : 0 < V.length) (e : (ω:O)^r = r) :
    Block (closeAt V (S (slot V))) (limF f r) ∧ (ω:O)^(limF f r) = limF f r :=
  ⟨Block.close (m.run hV l e).1 (m.seg.pos (slot_gt l)) fun n => (m.times hV l e (2^(n+1))).1,
    eps_sup fun n => (m.times hV l e (2^(n+1))).2⟩

theorem Moves.cap (m : Moves S f) : Moves (capStep S) (limF f) := by
  refine ⟨m.seg.cap,m.lim_mono,fun r => m.lim_ge r 0,fun V r hV l e => ?_⟩
  rw [cap_eq]
  exact m.close hV l e

theorem Moves.capN (m : Moves S f) : ∀ n : ℕ, Moves (Calc.capN S n) (limF^[n] f)
  | 0 => m
  | n+1 => by
    rw [Calc.capN,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (m.capN n).cap

theorem Moves.capN_step (m : Moves S f) (r : O) : ∀ n : ℕ, (limF^[n+1] f) (f r) = (limF^[n+1] f) r
  | 0 => m.lim_step r
  | n+1 => by
    have q := m.capN_step r n
    have k := m.capN (n+1)
    rw [Function.iterate_succ_apply']
    rw [← k.lim_step (f r),q,k.lim_step r]

theorem Moves.inner (m : Moves S f) (hV : Block V r) (l : 0 < V.length) (e : (ω:O)^r = r) :
    Block (closeAt (V ++ S (slot V)) [nodeRow (slot V) (slot (V ++ S (slot V)))])
      (⨆ n : ℕ, (limF^[2^(n+1)] f) r) := by
  have step := fun n : ℕ => ((m.capN n).run hV l e).1
  have b1 := step 1
  have h1 : Block ((V ++ S (slot V)) ++ [nodeRow (slot V) (slot (V ++ S (slot V)))])
      ((limF^[1] f) r) := by
    rw [Calc.capN_step,slot_add] at *
    simpa [Calc.capN,List.append_assoc] using b1
  refine Block.close h1 (by simp) fun n => by
    have e := seq_gen m.seg l (2^(n+1)-1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at e
    rw [e]; exact step (2^(n+1))

/-- **Same rank over every base between `r` and `f r`.** -/
theorem Moves.row (m : Moves S f) (hU : Block U r) (l : 0 < U.length) (e : (ω:O)^r = r)
    (hX : Block X r') (l' : 0 < X.length) (e' : (ω:O)^r' = r') (h : r ≤ r') (h' : r' ≤ f r)
    (ho : o ≠ .opn) (b : Block (opRows o X (S (slot X))) y) : Block (opRows o U (S (slot U))) y := by
  cases o with
  | opn => exact absurd rfl ho
  | cls =>
    have q := (m.close hX l' e').1
    rw [hasRankRaw_unique b.rank q.rank,le_antisymm ((m.lim_mono h').trans (m.lim_step r).le)
      (m.lim_mono h)]
    exact (m.close hU l e).1
  | inn =>
    have q := m.inner hX l' e'
    have s : ∀ n : ℕ, (limF^[2^(n+1)] f) r' = (limF^[2^(n+1)] f) r := by
      intro n
      obtain ⟨t,ht⟩ : ∃ t, 2^(n+1) = t+1 := ⟨2^(n+1)-1,(Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [ht]
      have k := (m.capN (t+1)).mono
      exact le_antisymm ((k h').trans (m.capN_step r t).le) (k h)
    rw [hasRankRaw_unique b.rank q.rank,congrArg iSup (funext s)]
    exact m.inner hU l e

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
