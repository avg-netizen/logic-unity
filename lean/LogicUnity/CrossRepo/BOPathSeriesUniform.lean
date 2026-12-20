import LogicUnity.CrossRepo.BOPathSeriesTransfer

/-!
# Comparing two primitive recursive chains at equal indices

If their root heights have enough separation, a bounded change
of the numeric height carries a one-step cut reduction.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open CarlsonRankedBetaCalculus Ordinal
variable {p q : ℕ → Pat} {f g : ℕ → O}

def origin (p : ℕ → Pat) (i : ℕ) := (select p i).unpair.1

def rootNumber (p : ℕ → Pat) (n : ℕ) := index p (baseCode n)

def send (p q : ℕ → Pat) (i : ℕ) := rootNumber q (origin p i)

theorem Chain.send_pr (h : Chain p f) (t : Chain q g) : Primrec (send p q) := by
  have a : Primrec (origin p) := fst.comp (Primrec.unpair.comp h.select_pr)
  have b : Primrec (rootNumber q) := t.index_pr.comp (Primrec₂.natPair.comp Primrec.id (const 0))
  exact b.comp a

theorem Chain.root_sel (h : Chain p f) (n : ℕ) :
    select p (rootNumber p n)=baseCode n := h.select_index (h.first_ok n)

theorem Chain.root_val (h : Chain p f) (n : ℕ) : h.val (rootNumber p n)=f n := by
  have e := (h.rep (rootNumber p n)).1
  rw [h.root_sel] at e
  exact unique e (h.first n).1

theorem Chain.send_le (h : Chain p f) (t : Chain q g) (i : ℕ) :
    let k := i*i+i
    send p q i ≤ k*k+k := by
  dsimp only [send]
  have s : origin p i ≤ i*i+i :=
    (Nat.unpair_left_le _).trans ((h.bounds i).2.trans_eq (baseCode_eq i))
  have d := (t.bounds (rootNumber q (origin p i))).1
  rw [t.root_sel] at d
  exact (d.trans (baseCode_mono.monotone s)).trans_eq (baseCode_eq _)

theorem Chain.send_height (h : Chain p f) (t : Chain q g)
    (l : ∀ n, (ω : O)^f n ≤ g n) (i : ℕ) :
    (ω : O)^h.val i ≤ t.val (send p q i) := by
  rw [send,t.root_val]
  exact ((isNormal_opow one_lt_omega0).monotone (h.bound (h.rep i).1)).trans (l _)

theorem Chain.reduce (h : Chain p f) (t : Chain q g)
    (l : ∀ n, (ω : O)^f n ≤ g n) {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt (ξ+1))))) :
    Derivable (ranked q (CInf (SigmaAt ξ))) (Γ,send p q i) := by
  have a : Derivable (CInfOrd (SigmaAt (ξ+1))) (Γ,h.val i) := (h.pseudo _ _ _).mp d
  obtain ⟨P,k,s⟩ := Notation.ranked_step.mp (cut_elimination_single ξ _ _ a)
  refine (t.proof _ _ _).mpr (Notation.ranked_step.mpr ⟨P,k,fun x m => ?_⟩)
  obtain ⟨j,r,b⟩ := s x m
  exact ⟨j,r.trans_le (h.send_height t l i),b⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.send_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.root_val
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.send_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.send_height
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.reduce
