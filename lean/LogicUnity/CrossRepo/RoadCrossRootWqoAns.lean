import LogicUnity.CrossRepo.RoadCrossRootWqoFind
/-!
# CROSS-ROOT: the choice of markers

`g` is any pair of exact tests for small blocks and for tapes (for example `smT` and `descT`), `D` the description of a tape, `C` a good canonical word.
* **`amount_iff`**: the program `Co.am` gives `c` exactly if some word of the class with the rows of `C` has the amount `c`.
* **`amount_rows`**: the amount does not depend on the markers, only on the rows.
* **`marker_forced`**: a word with a nonempty amount in the step `k` has `k` as its largest step; so in every closing that has an
  amount the marker is the largest step of the closed word.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}

/-- The test for small blocks with the budget computed from the rows. -/
def smT (X : Pat) : Option NONote := smallG (rowsFuel X.length) X

theorem smT_iff (X : Pat) (f : NONote) : smT X = some f ↔ ∃ n, smallG n X = some f :=
  ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => smallG_enough le_rfl h⟩

/-- `smT` and `descT` are exact tests. -/
theorem descT_exact : ExaR ⟨smT,descT⟩ := ⟨smT_iff,descT_iff⟩

namespace Co

/-- Every word with an amount: its canonical form, and what the program finds for it. -/
theorem find (hg : ExaR g) (r : Reads V D) {e : Wd} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) (h : e.inc D k = some c) :
    ∃ C, Comp g D (e.red true) j k c C ∧ C.den j = e.den j := by
  obtain ⟨C,P⟩ := comp hg r.ok (over_reads r) (e.red true) (red_uses true e) hj sk (red_inc true r.ok e h)
  exact ⟨C,P,by rw [P.den]; exact (red_ok true e (inc_san_all e h)).den j hj⟩

/-- **Part 1.** Some choice of markers gives the amount `c` exactly if the program returns it. -/
theorem amount_iff (hg : ExaR g) (r : Reads V D) {C : Co} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) (o : C.Ok j) (cc : C.canon = C) :
    am (keyG g) (letG g) D C j k = some c ↔ ∃ e : Wd, e.den j = C.den j ∧ e.inc D k = some c := by
  constructor
  · intro h
    obtain ⟨e,E⟩ := am_word hg.snd r.ok C hj sk h
    exact ⟨e,E.den,E.inc⟩
  · rintro ⟨e,de,h⟩
    obtain ⟨C',P,d⟩ := find hg r hj sk h
    have := (den_canon hj P.ok o).mp (d.trans de)
    rw [P.can,cc] at this
    exact this ▸ P.am

/-- **Part 1, decided.** Whether some choice of markers gives an amount. -/
theorem amount_isSome (hg : ExaR g) (r : Reads V D) {C : Co} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) (o : C.Ok j) (cc : C.canon = C) :
    (am (keyG g) (letG g) D C j k).isSome = true ↔ ∃ e : Wd, e.den j = C.den j ∧ (e.inc D k).isSome = true := by
  simp only [Option.isSome_iff_exists,amount_iff hg r hj sk o cc]
  exact ⟨fun ⟨c,e,a,b⟩ => ⟨e,a,c,b⟩,fun ⟨e,a,c,b⟩ => ⟨c,e,a,b⟩⟩

end Co

/-- **Part 2.** Two words with the same rows at one slot over one described tape have the same amount in the same step, if both have one. -/
theorem amount_rows (r : Reads V D) (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) {e e' : Wd} (h : e.inc D k = some c)
    (h' : e'.inc D k = some d) (de : e'.den j = e.den j) : d = c := by
  obtain ⟨s,sk⟩ := sk
  obtain ⟨g1,j1⟩ := s.jumps sk
  exact Wd.inc_unique r.ok g1 j1 (Co.over_reads r j hj) h h' de

/-- **The markers are forced.** A word with a nonempty amount in the step `k` has `k` as largest step of its canonical form. -/
theorem marker_forced (hg : ExaR g) (r : Reads V D) {e : Wd} {C : Co} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k)
    (h : e.inc D k = some c) (ne : c ≠ []) (o : C.Ok j) (cc : C.canon = C) (de : C.den j = e.den j) :
    Co.top (keyG g) C j = some k := by
  have a := (Co.amount_iff hg r hj sk o cc).mpr ⟨e,de.symm,h⟩
  obtain ⟨m,t,_,q⟩ := Co.am_top hg.snd (sp_good sk) C hj a
  rw [t,q ne]

/-- A word with a step above `k` has no amount in the step `k`, whatever the markers. -/
theorem no_amount (hg : ExaR g) (r : Reads V D) {C : Co} {m : SKey} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) (o : C.Ok j) (cc : C.canon = C)
    (t : Co.top (keyG g) C j = some m) (l : ¬ SLe m k) : ∀ e : Wd, e.den j = C.den j → e.inc D k = none := by
  intro e de
  cases h : e.inc D k with
  | none => rfl
  | some c =>
    obtain ⟨m',t',l',_⟩ := Co.am_top hg.snd (sp_good sk) C hj ((Co.amount_iff hg r hj sk o cc).mpr ⟨e,de,h⟩)
    rw [t] at t'; obtain rfl := Option.some.inj t'
    exact absurd l' l

/-- The marker of a closing row that has an amount in any step. -/
theorem cap_marker (hg : ExaR g) (r : Reads V D) {s : Sp} {a : Wd} {C : Co} (hj : 4 < j) (h : (Wd.cap s a).inc D k = some c)
    (o : C.Ok j) (cc : C.canon = C) (de : C.den j = a.den j) : s.key = Co.top (keyG g) C j := by
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next ne => rw [hk,marker_forced hg r hj ⟨s,hk⟩ hx (fun q => ne (by rw [q]; rfl)) o cc de]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
