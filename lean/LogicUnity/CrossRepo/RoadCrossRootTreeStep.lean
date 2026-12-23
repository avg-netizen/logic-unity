import LogicUnity.CrossRepo.RoadCrossRootPtrLaw

/-!
# CROSS-ROOT: rows with interior pointers as segments

`innStep S` is `S`, its closing row, and the row with the smallest interior pointer; `ptrStep S S'`
is the same for the word `S S'` with the pointer at the cut. Both act on ranks by `innF`, and both
end at a point of the step (`innStep_exact`, `ptrStep_exact`).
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
variable {L : ℕ → Pat} {S S' T : ℕ → Pat} {G : O → O} {U V X : Pat} {z r r' y β β' γ : O} {f g : O → O}

def innStep (S : ℕ → Pat) (j : ℕ) : Pat :=
  capStep S j ++ [nodeRow (j+(S j).length) (j+(S j).length+1)]
def ptrStep (S S' : ℕ → Pat) (j : ℕ) : Pat :=
  capStep (Calc.two S S') j ++ [nodeRow (j+(S j).length) (j+(Calc.two S S' j).length+1)]

theorem inn_eq (S : ℕ → Pat) (U : Pat) :
    U ++ innStep S (slot U) = opRows .inn U (S (slot U)) := by
  rw [innStep,capStep,opRows,closeAt]
  simp only [slot_add,List.append_assoc,List.length_append,List.length_singleton,Nat.add_assoc]

theorem ptr_eq (S S' : ℕ → Pat) (U : Pat) :
    U ++ ptrStep S S' (slot U) = ptrRows U S S' := by
  rw [ptrStep,capStep,ptrRows,closeAt,Calc.two]
  simp only [slot_add,List.append_assoc,List.length_append,List.length_singleton,Nat.add_assoc]

theorem lift_node {c d i j : ℕ} (h : 4 < c) (a : c ≤ i) (b : c ≤ j) :
    liftAt c d [nodeRow i j] = [nodeRow (i+d) (j+d)] := by
  rw [lift_row (by omega) (by omega) b,sh,if_neg (by omega)]

theorem len_shift (s : Segment S) {j : ℕ} (h : 4 < j) (d : ℕ) : (S (j+d)).length = (S j).length := by
  rw [← s.shift j h j h le_rfl d,Above.lift_len]

theorem segment_inn (s : Segment S) : Segment (innStep S) := by
  constructor
  · intro j h
    obtain ⟨R,e⟩ := s.cap.head j h
    exact ⟨R ++ [_],by rw [innStep,e]; rfl⟩
  · intro j h c hc cj d
    rw [innStep,innStep,lift_append,s.cap.shift j h c hc cj d,lift_node hc (by omega) (by omega),
      len_shift s h]
    congr 3 <;> omega

theorem segment_ptr (s : Segment S) (t : Segment S') : Segment (ptrStep S S') := by
  have w := segment_two s t
  constructor
  · intro j h
    obtain ⟨R,e⟩ := w.cap.head j h
    exact ⟨R ++ [_],by rw [ptrStep,e]; rfl⟩
  · intro j h c hc cj d
    rw [ptrStep,ptrStep,lift_append,w.cap.shift j h c hc cj d,lift_node hc (by omega) (by omega),
      len_shift s h,len_shift w h]
    congr 3 <;> omega

/-! ## The action on ranks -/

noncomputable def innF (f : O → O) (r : O) : O := ⨆ n : ℕ, (limF^[2^(n+1)] f) r

theorem Moves.innF_mono (m : Moves S f) : Monotone (innF f) := fun _ _ h =>
  Ordinal.iSup_le fun n => ((m.capN _).mono h).trans
    (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] f) _) n)

theorem Moves.innF_ge (m : Moves S f) (r : O) : f r ≤ innF f r :=
  (m.level_le r (Nat.zero_le (2^(0+1)))).trans (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] f) r) 0)

theorem Moves.innF_step (m : Moves S f) (r : O) : innF f (f r) = innF f r := by
  refine congrArg iSup (funext fun n => ?_)
  obtain ⟨t,ht⟩ : ∃ t, 2^(n+1) = t+1 := ⟨2^(n+1)-1,(Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [ht]
  exact m.capN_step r t

theorem Moves.innF_eps (m : Moves S f) (hV : Block V r) (l : 0 < V.length) (e : (ω:O)^r = r) :
    (ω:O)^(innF f r) = innF f r := eps_sup fun n => ((m.capN (2^(n+1))).run hV l e).2

theorem Moves.innS (m : Moves S f) : Moves (innStep S) (innF f) :=
  ⟨segment_inn m.seg,m.innF_mono,fun r => (m.le r).trans (m.innF_ge r),fun V r hV l e =>
    ⟨by rw [inn_eq]; exact m.inner hV l e,m.innF_eps hV l e⟩⟩

theorem Moves.ptrS (a : Moves S f) (b : Moves S' g) : Moves (ptrStep S S') (innF (g ∘ f)) := by
  have m := a.two b
  exact ⟨segment_ptr a.seg b.seg,m.innF_mono,fun r => (m.le r).trans (m.innF_ge r),fun V r hV l e =>
    ⟨by rw [ptr_eq]; exact a.ptr b hV l e (m.inner hV l e),m.innF_eps hV l e⟩⟩

/-- A function that is constant between `r` and `f r`. -/
theorem Moves.lim_const (m : Moves S f) (h : r ≤ r') (h' : r' ≤ f r) : limF f r' = limF f r :=
  le_antisymm ((m.lim_mono h').trans (m.lim_step r).le) (m.lim_mono h)
theorem Moves.inn_const (m : Moves S f) (h : r ≤ r') (h' : r' ≤ f r) : innF f r' = innF f r :=
  le_antisymm ((m.innF_mono h').trans (m.innF_step r).le) (m.innF_mono h)

/-! ## In a window of a step -/

/-- A segment that ends at a point of the step. -/
def Exact (G : O → O) (z : O) (S : ℕ → Pat) (β : O) : Prop :=
  ∀ ⦃V : Pat⦄ ⦃α r : O⦄, Block V r → 0 < V.length → Mid G z α r →
    Block (V ++ S (slot V)) (tailF G z (α+β))

theorem Exact.pass (j : Jumps L G) (e : (ω:O)^z = z) (s : Segment S) (x : Exact G z S β)
    (h : 0 < β) : Pass G z S β := by
  refine ⟨s,fun V α r hV l m => ⟨_,x hV l m,.point j e _,?_⟩⟩
  refine m.hi.le.trans ((tail_adv j e).normal.strictMono.monotone ?_)
  exact (add_le_add_iff_left α).mpr (Order.one_le_iff_pos.mpr h)

theorem innStep_exact (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β) :
    Exact G z (innStep S) (β*(ω:O)^(ω:O)) := fun V α r hV l m => by
  rw [inn_eq]
  exact s.inner j e h hV l m

theorem ptrStep_exact (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (t : Pass G z S' β')
    (h : 0 < β+β') (a : Moves S f) (b : Moves S' g) :
    Exact G z (ptrStep S S') ((β+β')*(ω:O)^(ω:O)) := fun V α r hV l m => by
  rw [ptr_eq]
  exact a.ptr b hV l m.eps ((s.two t).inner j e h hV l m)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
