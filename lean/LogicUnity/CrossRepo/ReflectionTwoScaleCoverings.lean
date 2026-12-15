import LogicUnity.CrossRepo.ReflectionFirstWaveCoverings
import LogicUnity.CrossRepo.ReflectionWaveGeometry

/-! Two-level block covers, sufficient for induced covers of the
laminar layout. The semantic interpretation is explained on paper;
the executable relation and its WQO are checked here. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCoverings

open FirstWaveCoverings

inductive Token where
  | free
  | active (inside : List ℕ)

def TokenLE : Token → Token → Prop
  | .free,.free => True
  | .active a,.active b => FirstWaveCoverings.Covers a b
  | _,_ => False

instance : IsPreorder Token TokenLE where
  refl t := by
    cases t with
    | free => trivial
    | active s =>
      change FirstWaveCoverings.Covers s s
      exact _root_.refl s
  trans a b c h k := by
    cases a <;> cases b <;> cases c <;> simp_all [TokenLE]
    exact _root_.trans h k

def isFree : Token → Bool
  | .free => true
  | .active _ => false

def payload : Token → List ℕ
  | .free => []
  | .active xs => xs

theorem topToken_wqo : WellQuasiOrdered TokenLE := by
  intro f
  by_cases h : ∀ n, ∃ m, n≤m ∧ isFree (f m)=true
  · obtain ⟨i,_,hi⟩ := h 0
    obtain ⟨j,ij,hj⟩ := h (i+1)
    refine ⟨i,j,by omega,?_⟩
    cases e : f i <;> cases e' : f j <;> simp_all [isFree,TokenLE]
  · push Not at h
    obtain ⟨n,rare⟩ := h
    obtain ⟨i,j,hij,hij'⟩ := fragment_wqo (fun m => payload (f (m+n)))
    refine ⟨i+n,j+n,by omega,?_⟩
    have ni := rare (i+n) (by omega)
    have nj := rare (j+n) (by omega)
    cases e : f (i+n) <;> cases e' : f (j+n) <;> simp_all [isFree,TokenLE,payload]

abbrev Covers := List.SublistForall₂ TokenLE

theorem two_scale_wqo : WellQuasiOrdered Covers := by
  intro f
  have h := Set.partiallyWellOrderedOn_univ_iff.mpr topToken_wqo
  exact (Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ TokenLE h).exists_lt
    (f := f) (by simp)

def accepts : Token → Token → Bool
  | .free,.free => true
  | .active a,.active b => cover a b
  | _,_ => false

theorem accepts_iff (a b : Token) : accepts a b=true ↔ TokenLE a b := by
  cases a <;> cases b <;> simp [accepts,TokenLE,cover_iff]

private def scan : List Token → List Token → Bool
  | _,[] => true
  | [],_::_ => false
  | b::bs,a::as => if accepts a b then scan bs as else scan bs (a::as)

abbrev coverTwo (xs ys : List Token) : Bool := scan ys xs

private theorem covers_tail {a : Token} {xs ys : List Token} (h : Covers (a::xs) ys) :
    Covers xs ys := _root_.trans (List.tail_sublistForall₂_self (a::xs)) h

theorem coverTwo_iff (xs ys : List Token) : coverTwo xs ys=true ↔ Covers xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons a as =>
      constructor
      · intro h; rw [coverTwo,scan] at h; contradiction
      · intro h; cases h
  | cons b bs ih =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons a as =>
      rw [coverTwo,scan]
      by_cases h : accepts a b=true
      · rw [if_pos h,ih]
        constructor
        · exact List.SublistForall₂.cons ((accepts_iff _ _).mp h)
        · intro q
          cases q with
          | cons _ h' => exact h'
          | cons_right h' => exact covers_tail h'
      · rw [if_neg h,ih]
        constructor
        · exact List.SublistForall₂.cons_right
        · intro q
          cases q with
          | cons h' _ => exact (h ((accepts_iff _ _).mpr h')).elim
          | cons_right h' => exact h'

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCoverings

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCoverings.two_scale_wqo
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCoverings.coverTwo_iff
