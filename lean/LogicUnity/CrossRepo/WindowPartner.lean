import LogicUnity.CrossRepo.WindowRank
import LogicUnity.CrossRepo.WindowSearch
import LogicUnity.CrossRepo.LongSample

/-! Two finite initial programs. The input to the search is the common
window of all signed samples up to the requested width, without a
distinguished tuple or a supplied ordinal. -/
namespace LogicUnity.CrossRepo.Window
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows} {n m : ℕ} {a : O}

def Query.width : Query → ℕ
  | .long k => k+5
  | .howard => 4

/-- This part uses only the Boolean tables. -/
def compileQuery (q : Query) (width : ℕ) {size : ℕ} (d : SignedDiagram 1 size) : Option State :=
  (search q d).map fun i => .cut width i.val

noncomputable def chart (R : Rows) (n : ℕ) : SignedDiagram 1 (pool R n).card :=
  signedDiagram R 1 true (read R n)

noncomputable def runAt (R : Rows) (q : Query) (n : ℕ) : Option State :=
  compileQuery q n (chart R n)

noncomputable def start (R : Rows) (q : Query) : Option State := runAt R q q.width

noncomputable def Query.target : Query → O
  | .long k => longMinimum (k+1)
  | .howard => howardThreshold

theorem include_sample {d : SignedDiagram 1 m} {f : Fin m → O}
    (h : SignedMinimal R 1 true d f) (le : m ≤ n) : Set.range f ⊆ Set.range (read R n) := by
  rw [range_read]
  exact fun _ hx => mem_pool.mpr ⟨m,le,d,f,h,hx⟩

theorem locate (hR : presents (· ≤ 1) true R) (q : Query) (le : q.width ≤ n) :
    ∃ i, search q (chart R n) = some i ∧ read R n i = q.target := by
  cases q with
  | long k =>
    obtain ⟨m,l,d,f,h,_,hy,hc,hm⟩ := longMinimum_signedSample hR k
    have sub := include_sample h (l.trans le)
    exact search_long hR (read R n).strictMono k (fun r _ hr => sub (hm r hr)) (sub hy) (sub hc)
  | howard =>
    have sub := include_sample (howard_four_minimal hR le_rfl) (n := n) le
    exact search_howard hR (read R n).strictMono (sub ⟨1,rfl⟩) (sub ⟨2,rfl⟩) (sub ⟨3,rfl⟩)

theorem runAt_eq (hR : presents (· ≤ 1) true R) (q : Query) (le : q.width ≤ n) :
    runAt R q n = some (atCut R n q.target) ∧ q.target ∈ pool R n := by
  obtain ⟨i,e,hi⟩ := locate hR q le
  refine ⟨?_,hi ▸ Finset.orderEmbOfFin_mem _ _ _⟩
  rw [runAt,compileQuery,e,atCut,← hi,slot_read]
  rfl

/-- Re-running a query in an enlarged table picks exactly the relocation
of the old slot. Thus the literal expansion and completion steps can
also be computed by searching the new table from scratch. -/
theorem restart (hR : presents (· ≤ 1) true R) (q : Query) (le : q.width ≤ n) (m : ℕ) :
    ∃ i j, runAt R q n = some (.cut n i) ∧ runAt R q (n+m) = some (.cut (n+m) j) ∧
      (machine R).E (.cut n i) m = some (.scan n i m) ∧
      (machine R).M (.scan n i m) = some (Machine.resolve (n+m) j) := by
  obtain ⟨e,h⟩ := runAt_eq hR q le
  refine ⟨_,_,e,(runAt_eq hR q (le.trans (Nat.le_add_right _ m))).1,rfl,?_⟩
  change some (Machine.resolve _ (relocate R n (slot R n q.target) m)) = _
  rw [relocate_slot h]

theorem start_rank (hR : presents (· ≤ 1) true R) (q : Query) :
    ∃ s, start R q = some s ∧ Acc (machine R).Step s ∧
      ∀ a, (machine R).Rank s a ↔ a = q.target := by
  obtain ⟨eq,u⟩ := runAt_eq hR q le_rfl
  have rank := rank_cut hR u
  exact ⟨_,eq,Machine.rank_acc rank,fun _ => ⟨fun g => Machine.rank_unique g rank,fun h => h.symm ▸ rank⟩⟩

theorem long_rank (hR : presents (· ≤ 1) true R) (k : ℕ) :
    ∃ s, start R (.long k) = some s ∧ (machine R).Rank s (longMinimum (k+1)) ∧
      IsLeast {a : O | ∃ b, LongPartner R k a b} (longMinimum (k+1)) := by
  obtain ⟨s,e,_,h⟩ := start_rank hR (.long k)
  exact ⟨s,e,(h _).mpr rfl,longMinimum_least hR k⟩

theorem howard_rank (hR : presents (· ≤ 1) true R) :
    ∃ s, start R .howard = some s ∧ (machine R).Rank s howardThreshold ∧
      IsLeast {a : O | ∃ b, a < b ∧ R 1 a (b+b) ∧ R 1 b (b+b)} howardThreshold := by
  obtain ⟨s,e,_,h⟩ := start_rank hR .howard
  refine ⟨s,e,(h _).mpr rfl,?_⟩
  have eq : {a : O | ∃ b, a < b ∧ R 1 a (b+b) ∧ R 1 b (b+b)} =
      {a : O | R 1 a (ε_ (a+1))} := Set.ext fun a => (howard_iff_double hR a).symm
  rw [eq]
  exact howard_least hR (Nat.zero_le _) le_rfl

theorem cut_range (hR : presents (· ≤ 1) true R) (a : O) :
    (∃ n i, i < (pool R n).card ∧ (machine R).Rank (.cut n i) a) ↔
      a < epsilonIntersectionMin := by
  constructor
  · rintro ⟨n,i,h,r⟩
    have u : read R n ⟨i,h⟩ ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
    have e := rank_cut hR u
    rw [atCut,slot_read] at e
    exact (Machine.rank_unique r e).trans_lt ((pool_cover hR _).mp ⟨n,u⟩)
  intro lt
  obtain ⟨n,h⟩ := (pool_cover hR a).mpr lt
  exact ⟨n,_,slot_ok h,rank_cut hR h⟩

end LogicUnity.CrossRepo.Window
