import LogicUnity.CrossRepo.RoadCrossRootAnyRank

/-!
# CROSS-ROOT: the rows of a word with a marked cut

A level is a word with the list of items for its start. `fr d L b`: `d` levels, the outermost first, around
the word `b`; `ct d L`: the slot where `b` starts. `Moves.cut`: the row to that slot.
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
variable {k j : ℕ} {f g h : O → O} {rs : List ℕ} {G : O → O} {M : ℕ → Pat} {z β t : O}

abbrev Lvl := Mw × List Itm

def fr : ℕ → (ℕ → Lvl) → (ℕ → Pat) → ℕ → Pat
  | 0, _, b, j => b j
  | d+1, L, b, j => (L 0).1.1.1 j ++ fr d (fun i => L (i+1)) b (j+((L 0).1.1.1 j).length) ++
      itR (L 0).2 j (j+((L 0).1.1.1 j).length+(fr d (fun i => L (i+1)) b (j+((L 0).1.1.1 j).length)).length)

def ct : ℕ → (ℕ → Lvl) → ℕ → ℕ
  | 0, _, j => j
  | d+1, L, j => ct d (fun i => L (i+1)) (j+((L 0).1.1.1 j).length)

theorem qr_snoc : ∀ (k : ℕ) (I : ℕ → List Itm) (rs : List ℕ) (r p : ℕ), rs.length = k →
    qr I (k+1) (rs ++ [r]) p = qr (fun i => I (i+1)) k rs p ++
      itR (I 0) r (p+(qr (fun i => I (i+1)) k rs p).length)
  | 0, I, rs, r, p, h => by
    obtain rfl := List.length_eq_zero_iff.mp h
    simp only [List.nil_append,qr,List.append_nil,List.length_nil,Nat.add_zero]
  | k+1, I, s::rs, r, p, h => by
    rw [List.cons_append,qr,qr_snoc k I rs r _ (Nat.succ_injective h),qr]
    simp only [List.length_append,List.append_assoc,Nat.add_assoc]

theorem ct_st : ∀ (m : ℕ) (L : ℕ → Lvl) (j : ℕ), ct (m+1) L j = stA (fun i => (L i).1.1.1) (m+1) j
  | 0, _, _ => rfl
  | m+1, L, j => by rw [ct,ct_st m,stA_cons _ j (m+1)]

theorem fr_flat (b : ℕ → Pat) : ∀ (m : ℕ) (L : ℕ → Lvl) (j : ℕ), fr (m+1) L b j =
    wdsS (fun i => (L i).1.1.1) m j ++ (b (ct (m+1) L j) ++
      qr (fun i => (L i).2) (m+1) (flA (fun i => (L i).1.1.1) m j).reverse
        (ct (m+1) L j+(b (ct (m+1) L j)).length))
  | 0, L, j => by
    simp only [fr,ct,wdsS,flA,List.reverse_singleton,qr,List.append_nil,List.append_assoc]
  | m+1, L, j => by
    have c := ct_st m (fun i => L (i+1)) (j+((L 0).1.1.1 j).length)
    rw [stA] at c
    rw [fr,fr_flat b m (fun i => L (i+1)),wdsS_cons,flA,List.reverse_cons,
      qr_snoc _ _ _ _ _ (by rw [List.length_reverse,flA_length]),show ct (m+1+1) L j =
        ct (m+1) (fun i => L (i+1)) (j+((L 0).1.1.1 j).length) from rfl]
    set p := ct (m+1) (fun i => L (i+1)) (j+((L 0).1.1.1 j).length) with hp
    simp only [Calc.two,List.length_append,List.append_assoc]
    rw [show j+((L 0).1.1.1 j).length+((wdsS (fun i => (L (i+1)).1.1.1) m (j+((L 0).1.1.1 j).length)).length+
      ((b p).length+(qr (fun i => (L (i+1)).2) (m+1) (flA (fun i => (L (i+1)).1.1.1) m
        (j+((L 0).1.1.1 j).length)).reverse (p+(b p).length)).length)) = p+(b p).length+
      (qr (fun i => (L (i+1)).2) (m+1) (flA (fun i => (L (i+1)).1.1.1) m
        (j+((L 0).1.1.1 j).length)).reverse (p+(b p).length)).length by rw [c]; omega]

theorem fr_ci (L : ℕ → Lvl) (b : ℕ → Pat) (m j : ℕ) : fr (m+1) L b j =
    dnP (fun i => (L i).1.1.1) m (ciP (fun i => (L i).2) m (wordP (L m).1.1.1) b 1) [] j := by
  rw [fr_flat]
  cases m with
  | zero =>
    rw [dnP,ciP_step]
    simp only [ciP,wordP,wdsS,ct,flA,List.reverse_singleton]
  | succ m =>
    rw [dnP_flat,ciP_step,flA_snoc,List.reverse_append,ct_st]
    simp only [ciP,wordP,wdsS,stA,Calc.two,List.reverse_singleton,List.singleton_append,
      List.length_append,List.append_assoc,Nat.add_assoc]

/-- The word with the row to its cut. -/
def ctS (m : ℕ) (L : ℕ → Lvl) (b : ℕ → Pat) : ℕ → Pat := fun j =>
  fr (m+1) L b j ++ [nodeRow (ct (m+1) L j) (j+(fr (m+1) L b j).length)]

theorem ct_cut (L : ℕ → Lvl) (b : ℕ → Pat) (m j : ℕ) : ctS m L b j =
    dnP (fun i => (L i).1.1.1) m (cutP (fun i => (L i).2) m (wordP (L m).1.1.1) b) [] j := by
  rw [ctS,fr_flat]
  cases m with
  | zero =>
    simp only [dnP,cutP,ncl,tailC,wordP,wdsS,ct,flA,List.reverse_singleton,List.length_append,
      List.append_assoc,Nat.add_assoc]
  | succ m =>
    rw [dnP_flat,flA_snoc,List.reverse_append,ct_st]
    simp only [cutP,ncl,tailC,wordP,wdsS,stA,Calc.two,List.reverse_singleton,List.singleton_append,
      List.length_append,List.append_assoc,Nat.add_assoc]

/-- The words of a marked word. -/
def InL (d : ℕ) (L : ℕ → Lvl) (b c : Mw) : Prop :=
  c = b ∨ ∃ i, i < d ∧ (c = (L i).1 ∨ some c ∈ (L i).2)

/-- **A pointer to any cut**: every enclosing start is closed at least once; words and further closings
stand anywhere. -/
theorem Moves.cut (m : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < m+1 → none ∈ (L i).2) :
    ∃ h : O → O, Moves (fr (m+1) L b.1.1) h ∧ Moves (ctS m L b.1.1) (powF h (dpO m)) ∧
      ∀ c, InL (m+1) L b c → ∀ r, c.1.2 r ≤ h r := by
  have na : ∀ i, Nice (L i).1.1.2 := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (L i).1.1.2 := fun i => (L i).1.2
  have A := Mv.word (mw m) m
  obtain ⟨nn,q0,s0⟩ := items_nice (L m).2 ((na m).comp b.nice)
  obtain ⟨nh,q1,s1,t1⟩ := wr_nice (I:=fun i => (L i).2) na m nn
  refine ⟨wr (fun i => (L i).1.1.2) (fun i => (L i).2) m (tmF 0 (L m).2 (b.1.2 ∘ (L m).1.1.2)),?_,?_,?_⟩
  · have p := dnP_mv mw (ciP_mv (fun i => (L i).2) A b.2 1)
    rw [show fr (m+1) L b.1.1 = _ from funext (fr_ci L b.1.1 m),← dn_wr,← items_upw,← upw_comp]
    exact p
  · rw [show ctS m L b.1.1 = _ from funext (ct_cut L b.1.1 m),
      ← any_value (I:=fun i => (L i).2) na b.nice m fun t l => cl t (Nat.lt_succ_of_le l)]
    exact dnP_mv mw (cutP_mv (fun i => (L i).2) A b.2)
  · rintro c (rfl|⟨i,l,rfl|e⟩) r
    · exact ((c.2.mono ((na m).le r)).trans (q0 r)).trans (q1 r)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact s1 i l r
      · exact ((b.2.le _).trans (q0 r)).trans (q1 r)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact t1 i l c e r
      · exact (s0 c e r).trans (q1 r)

/-- The end is exact in a window. -/
theorem pow_exact {S V : ℕ → Pat} (j : Jumps M G) (ez : (ω:O)^z = z) (hV : Moves V (powF h t))
    (hS : Moves S h) (p : Pass G z S β) (h0 : 0 < β) (t0 : t ≠ 0) {W : Pat} (hW : Block W ((ω:O)^t)) :
    Exact G z V (β*(ω:O)^t) := fun U α r hU l m => by
  have ne : (ω:O)^t ≠ 1 := (one_lt_opow.mpr ⟨one_lt_omega0,t0⟩).ne'
  have x := p.over j ez h0 hW ne hU l m
  have y := ((hS.over hW).run hU l m.eps).1
  rw [log_pow] at y
  rw [hasRankRaw_unique x.rank y.rank]
  exact (hV.run hU l m.eps).1

/-- The tower with `n+1` letters. -/
def dpN : ℕ → NONote
  | 0 => omegaNote
  | n+1 => towN n

theorem dpN_repr : ∀ n, (dpN n).repr = dpO n
  | 0 => by
    change omegaNote.repr = ω
    simp [omegaNote,NONote.repr,ONote.repr]
  | n+1 => towN_repr n

theorem dpN_ne : ∀ n, dpN n ≠ 0
  | 0 => by decide
  | n+1 => towN_ne n

theorem itR_append : ∀ (l l' : List Itm) (r j : ℕ),
    itR (l ++ l') r j = itR l r j ++ itR l' r (j+(itR l r j).length)
  | [], _, _, _ => rfl
  | none::l, l', r, j => by
    rw [List.cons_append,itR,itR_append l,itR,List.length_cons,List.cons_append,
      show j+((itR l r (j+1)).length+1) = j+1+(itR l r (j+1)).length by omega]
  | some c::l, l', r, j => by
    rw [List.cons_append,itR,itR_append l,itR,List.length_append,List.append_assoc,Nat.add_assoc]

/-- One more level outside. -/
def consL (l : Lvl) (L : ℕ → Lvl) : ℕ → Lvl
  | 0 => l
  | i+1 => L i

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
