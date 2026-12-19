import LogicUnity.CrossRepo.RealizeOrbitReturn
import LogicUnity.CrossRepo.RealizeQiProcess

/-!
# Unrestricted image answers on a suitable acted row

The filler points may be anywhere in the target. Only the second
pin needs to be a marked point, in addition to the critical point.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]


local notation "s" => seed (M:=U)
open LogicUnity.TrackA LaverFBridge AppSemanticCompletion
universe w

def Answered (f : Y → Y) (c : Y) (xs : List Y) (l : ℕ) (us : List Y) :=
  Answer (BelowR Fact c) xs l us (us.map f) ∧
  Fact (fList xs us (us.map f) l) (l + us.length)

theorem two_pins {A : EmbeddingAlgebra.{v,w} Y} {a : A.A} {xs us : List Y} {l : ℕ}
    (r : RowActs A a xs l) (inc : xs.Pairwise (· < ·)) (fit : Suitable xs l)
    (el : Elementary (A.act a)) (m : MoverI (A.act a) (A.crit a))
    {k : Y → Y} (b : MoverI k (A.crit a))
    (second : xs[1]? = some (k (A.crit a))) (req : ReqAt xs l us) :
    Answered (A.act a) (A.act a (A.act a (A.crit a))) xs l us := by
  obtain ⟨len,l2⟩ := fit
  let f := A.act a
  let z := A.crit a
  let ps := xs.take l
  have L : ps.length = l := by simp [ps,len];omega
  have pos : 0<l := by omega
  have c : z = xs[0]'(by omega) := r.1.choose_spec
  have d : f z = xs[l]'(by omega) := by
    rw [c]
    have e := r.2 0 (by omega)
    simp only [zero_add] at e
    exact e
  have pref : ∃ vs, ps = z :: k z :: vs := by
    have hd : ps[0]? = some z := by
      rw [List.getElem?_eq_getElem (by omega),c]
      exact congrArg some (List.getElem_take ..)
    have nx : ps[1]? = some (k z) := by
      change (xs.take l)[1]? = _
      rw [List.getElem?_take,if_pos (by omega : 1<l)]
      exact second
    generalize ps = qs at hd nx ⊢
    rcases qs with _|⟨x,_|⟨y,vs⟩⟩
    · simp at hd
    · simp at nx
    simp at hd nx
    exact ⟨vs,by rw [hd,nx]⟩
  have lt (x) (hx : x ∈ ps) : x < f z := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    rw [d]
    exact (List.getElem_take ..).trans_lt
      (List.pairwise_iff_getElem.mp inc i l (by omega) (by omega) (by omega))
  have shape : xs = ps ++ (ps.map f ++ [f (f z)]) := by
    have head : ps.map f = (xs.drop l).dropLast := image_head r len pos
    have tail : f (f z) = xs[2*l]'(by omega) := by
      rw [c]
      exact (image_last r len pos).symm
    rw [head,tail]
    have e : (xs.drop l).dropLast ++ [xs[2*l]'(by omega)] = xs.drop l := by
      rw [List.dropLast_eq_take,List.length_drop,show xs.length-l-1=l by omega]
      have e := List.take_append_drop l (xs.drop l)
      rw [List.drop_drop,←two_mul,drop_two len] at e
      exact e
    rw [e,List.take_append_drop]
  have iA : ps.Pairwise (· < ·) := inc.sublist (List.take_sublist ..)
  have q : ReqAt (ps ++ (ps.map f ++ [f (f z)])) ps.length us := by rw [L,←shape];exact req
  have h := doubleAnswer m b el le_rfl iA lt pref q
  change Answered f (f (f z)) (ps ++ (ps.map f ++ [f (f z)])) ps.length us at h
  rw [L,←shape] at h
  exact h

namespace Representation

variable (D : Representation U Y) (E : EmbeddingAlgebra.{0,w} ℕ)

theorem between {i j : ℕ} (l : i < j) :
    ∃ k, MoverI k (D.into (s i)) ∧ k (D.into (s i)) = D.into (s j) := by
  let g : ℕ → ℕ := fun n => if n < i then n else n+(j-i)
  have m : StrictMono g := by intro a b e;unfold g;split_ifs <;> omega
  have e : g i = j := by simp [g,Nat.add_sub_of_le l.le]
  exact ⟨_,D.mover m (fun _ h => if_pos h) (l.trans_eq e.symm),by rw [D.along,e]⟩

theorem all_answers {a : E.A} {xs us : List Y} {l : ℕ}
    (r : RowActs (D.onAlgebra E) a xs l) (inc : xs.Pairwise (· < ·)) (fit : Suitable xs l)
    (named : ∃ i, xs[1]? = some (D.into (s i))) (req : ReqAt xs l us) :
    let f := D.onMap E a
    Answered f (f (f (D.onCut E a))) xs l us := by
  obtain ⟨i,hi⟩ := named
  have d : D.into (s (E.crit a)) < D.into (s i) := by
    have h := (List.getElem?_eq_some_iff.mp hi)
    obtain ⟨p,l⟩ := h
    exact r.1.choose_spec.trans_lt ((List.pairwise_iff_getElem.mp inc 0 1
      (by omega) p (by decide)).trans_eq l)
  obtain ⟨k,m,e⟩ := D.between ((seed_strictMono U).lt_iff_lt.mp (D.incl.mono.lt_iff_lt.mp d))
  exact two_pins r inc fit (D.el _) (D.movers E a) m (hi.trans (congrArg some e.symm)) req

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.two_pins
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.between
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.all_answers
