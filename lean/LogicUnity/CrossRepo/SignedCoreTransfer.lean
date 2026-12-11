import LogicUnity.CrossRepo.HigherSourceTransfer
import Proofs.N61.CoreExtraction

/-! Conservation for entire finite signed samples, including minimality.
The endpoint bound can be advanced by any finite word of IV-6 successor
operations. No bound is assumed on the size of a diagram. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R S : Rows} {n m : ℕ}

/-- Start at the actual IV-6 intersection minimum and move to the next
member of each specified finite level, in list order. -/
noncomputable def levelWalk (hS : presents (· ≤ 1) true S) (word : List ℕ) : O :=
  word.foldl (fun a k => nextEpsLevel hS a k) epsilonIntersectionMin

theorem levelWalk_lt_higher_source (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (hS : presents (· ≤ 1) true S) (word : List ℕ) {a : O}
    (ha : a ∈ higherSources (· ≤ n) R) : levelWalk hS word < a := by
  obtain ⟨c,hc,hm⟩ := wellFounded_lt.has_min (higherSources (· ≤ n) R) ⟨a,ha⟩
  have first : IsLeast (higherSources (· ≤ n) R) c := ⟨hc,fun x hx => not_lt.mp (hm x hx)⟩
  obtain ⟨_,cof,levels⟩ := first_higher_incoming hR (Nat.zero_le _) hn hS first
  suffices ∀ t < c, word.foldl (fun z k=>nextEpsLevel hS z k) t < c from
    (this _ (iv6_lt_higher_source hR (Nat.zero_le _) hn ((iv6_exact_remaining _).mpr rfl) hc)).trans_le
      (first.2 ha)
  induction word with
  | nil => exact fun _ h=>h
  | cons k rest ih =>
    intro t tc
    obtain ⟨x,xc,tx,hit⟩ := cof t tc
    exact ih _ (((nextEpsLevel_isLeast hS t k).2 ⟨levels x xc hit k,tx⟩).trans_lt xc)

theorem signed_diagram_transfer (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (hS : presents (· ≤ 1) true S) (word : List ℕ) {f g : Fin m → O}
    (hf : StrictMono f) (hg : StrictMono g)
    (bf : ∀ i, f i ≤ levelWalk hS word) (bg : ∀ i, g i ≤ levelWalk hS word) :
    signedDiagram R n true f = signedDiagram R n true g ↔
    signedDiagram S 1 true f = signedDiagram S 1 true g := by
  have agrees (k : ℕ) (hk : k≤1) {x y : O} (hy : y ≤ levelWalk hS word) :
      R k x y ↔ S k x y :=
    lower_rows_conservative_through hR hS (fun _ h=>h.trans hn) (levelWalk hS word)
      (fun j j1 jn u v uv edge =>
        (levelWalk_lt_higher_source hR hn hS word ⟨j,j1,jn,v,uv,edge⟩).le)
      y (hy.trans (Order.le_succ _)) k hk x
  have diag (k : ℕ) (hk : 1<k) (kn : k≤n) {x y : O} (hy : y ≤ levelWalk hS word) :
      R k x y ↔ x=y := by
    refine ⟨fun h=>?_,fun e=>e ▸ row_reflexive hR (by omega) kn _⟩
    by_contra ne
    have xy := lt_of_le_of_ne (presented_row_le hR kn h) ne
    exact (xy.trans_le hy).not_ge (levelWalk_lt_higher_source hR hn hS word ⟨k,hk,kn,y,xy,h⟩).le
  rw [signedDiagram_exact,signedDiagram_exact]
  apply and_congr_left'
  constructor
  · intro rows k i j
    have h : k.val ≤ 1 := Nat.le_of_lt_succ k.isLt
    exact (agrees _ h (bf j)).symm.trans ((rows ⟨k,Nat.lt_succ_of_le (h.trans hn)⟩ i j).trans
      (agrees _ h (bg j)))
  · intro rows k i j
    by_cases h : k.val≤1
    · exact (agrees _ h (bf j)).trans ((rows ⟨k,Nat.lt_succ_of_le h⟩ i j).trans
        (agrees _ h (bg j)).symm)
    · have kn := Nat.le_of_lt_succ k.isLt
      rw [diag k (lt_of_not_ge h) kn (bf j),diag k (lt_of_not_ge h) kn (bg j),
        hf.injective.eq_iff,hg.injective.eq_iff]

/-- Deleting the higher rows preserves and reflects signed minimality
for every sample bounded by a level walk. A smaller competitor lies
under the same bound, so the reverse direction loses no witnesses. -/
theorem signed_minimal_transfer (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (hS : presents (· ≤ 1) true S) (word : List ℕ) {f : Fin m → O}
    (bf : ∀ i, f i ≤ levelWalk hS word) :
    SignedMinimal R n true (signedDiagram R n true f) f ↔
    SignedMinimal S 1 true (signedDiagram S 1 true f) f := by
  constructor
  · rintro ⟨⟨hf,cl,_⟩,least⟩
    refine ⟨⟨hf,cl,rfl⟩,?_⟩
    rintro g ⟨hg,cg,eq⟩ le
    exact least g ⟨hg,cg,(signed_diagram_transfer hR hn hS word hg hf
      (fun i=>(le i).trans (bf i)) bf).mpr eq⟩ le
  · rintro ⟨⟨hf,cl,_⟩,least⟩
    refine ⟨⟨hf,cl,rfl⟩,?_⟩
    rintro g ⟨hg,cg,eq⟩ le
    exact least g ⟨hg,cg,(signed_diagram_transfer hR hn hS word hg hf
      (fun i=>(le i).trans (bf i)) bf).mp eq⟩ le

end LogicUnity.CrossRepo
