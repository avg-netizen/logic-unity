import LogicUnity.CrossRepo.BOPathLiteralLabels

/-!
# Joining countably many literal subtrees below a principal ordinal

Only the finite sums of the individual lengths have to fit below
the chosen label of the parent.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}


noncomputable def offset (v : ℕ → O) : ℕ → O
  | 0 => 0
  | n+1 => offset v n + (v n+1)

theorem offset_strict (v : ℕ → O) : StrictMono (offset v) :=
  strictMono_nat_of_lt_succ fun n=>by
    rw [offset]
    exact lt_add_of_pos_right _ (lt_add_one _).bot_lt

theorem offset_small {v : ℕ → O} (p : IsPrincipal (· + ·) a)
    (l : IsSuccLimit a) (t : ∀ i,v i<a) (n : ℕ) : offset v n<a := by
  induction n with
  | zero => exact l.bot_lt
  | succ n ih => rw [offset];exact p ih (l.add_one_lt (t _))

theorem branching {q : ℕ → Pat} (p : IsPrincipal (· + ·) a) (l : IsSuccLimit a)
    (e : ∀ i,rawStep P i=some (q i)) (v : ∀ i,Fits (q i) a) : HasTop P a := by
  choose b t r using v
  choose f w using r
  let g : List ℕ → O := fun s=>match s with
    | [] => a
    | i::us => offset b i + f i us
  have inside {i xs} (h : Uses P (i::xs)) : g (i::xs)<offset b (i+1) := by
    rw [offset]
    exact (isNormal_add_right _).strictMono
      (((w i).le ((live_cons (e i)).mp h)).trans_lt (lt_add_one _))
  refine ⟨g,rfl,?_⟩
  intro xs ys h k y
  cases y with
  | beforeRoot => exact (inside h).trans (offset_small p l t _)
  | @earlier i j xs ys d =>
    exact (inside h).trans_le
      (((offset_strict b).monotone (show i+1≤j from d)).trans (le_self_add (b:=f j ys)))
  | @same i xs ys d =>
    exact (isNormal_add_right _).strictMono
      ((w i).mono ((live_cons (e i)).mp h) ((live_cons (e i)).mp k) d)

theorem Fits.only (t : Fits Q a) (l : IsSuccLimit a)
    (e : ∀ i, rawStep P i=if i=0 then some Q else none) : Fits P a := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,l.add_one_lt u,unique_step e v⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.offset_strict
#print axioms LogicUnity.CrossRepo.BOPath.Literal.offset_small
#print axioms LogicUnity.CrossRepo.BOPath.Literal.branching
#print axioms LogicUnity.CrossRepo.BOPath.Literal.Fits.only
