import LogicUnity.CrossRepo.ReflectionDiagramCriticalGap
import LogicUnity.CrossRepo.ReflectionDiagramEvenRibbon
import LogicUnity.CrossRepo.ReflectionDiagramSuitableCore
import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! High even excess is not the same diagram case as balanced even.
Its first move lands strictly inside the source cap and already
extracts a canonical suitable odd row. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open Ordinal Order Clipping

/-- An exact overlap with at least one more source point above
its first image. This is the extra pin carried by high excess. -/
structure SpareOverlap (a e d c : Ordinal.{0}) : Prop where
  ae : a < e
  ed : e < d
  map_exists : ∃ f : Map Fact d c true, (∀ x : Point d, x.val < a → (f.fn x).val = x.val) ∧
    (f.fn ⟨a,ae.le.trans ed.le⟩).val = e ∧ (f.fn ⟨d,show d ≤ d from le_rfl⟩).val = c

theorem high_excess_map {xs : List Ordinal.{0}} {l : ℕ} (fact : Fact xs l)
    (size : xs.length = 2*l+2) (high : 2 ≤ l) :
    ∃ a e d c : Ordinal.{0}, SpareOverlap a e d c := by
  have len : 0 < xs.length := by omega
  let c := xs.getLast (List.length_pos_iff.mp len)
  have ends : xs.getLast? = some c := List.getLast?_eq_some_getLast _
  obtain ⟨⟨sorted,lpos,fit⟩,_,a,d,head,cut,dc,f,P⟩ := (fact_iff_candidate ends).mp fact
  have ix : l+1 < xs.length := by omega
  have il : l < xs.length := by omega
  let e : Ordinal.{0} := xs[l]
  have di : xs.length - 1 - l = l+1 := by omega
  rw [di] at cut
  have dv : xs[l+1] = d := (List.getElem?_eq_some_iff.mp cut).2
  have a0 : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have av : xs[0] = a := (List.getElem?_eq_some_iff.mp a0).2
  have ed : e < d := by
    rw [← dv]
    exact List.pairwise_iff_getElem.mp sorted _ _ il ix (Nat.lt_succ_self l)
  have ae : a < e := by
    rw [← av]
    exact List.pairwise_iff_getElem.mp sorted _ _ len il lpos
  have mode : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f P
  rw [mode]
  intro f P
  let f0 : Map Fact d c true := f
  have hit : (f0.fn ⟨a,ae.le.trans ed.le⟩).val = e :=
    P.row 0 _ e a0 (by simpa only [Nat.zero_add] using List.getElem?_eq_getElem il)
  exact ⟨a,e,d,c,⟨ae,ed,f0,P.fixed,hit,P.cap⟩⟩

/-- Clip one point earlier to recover the canonical suitable odd row. -/
theorem high_excess_of_overlap {xs : List Ordinal.{0}} {l : ℕ} (fact : Fact xs l)
    (size : xs.length = 2*l+2) (high : 2 ≤ l) :
    ∃ a e c : Ordinal.{0}, Fact [a,a+1,e,e+1,c] 2 := by
  obtain ⟨a,e,d,c,ae,ed,f,fix,hit,cap⟩ := high_excess_map fact size high
  let t : Point d := ⟨e,ed.le⟩
  let z := (f.fn t).val
  have ez : e < z := hit ▸ (map_lt f ⟨a,ae.le.trans ed.le⟩ t).2 ae
  let g := restrictView f t true
  exact ⟨a,e,z,suitable_five_of_one_overlap ae ez g
    (fun p hp => fix (liftPoint t p) hp) hit rfl⟩

private def outputCast {s t v : Ordinal.{0}} (f : Map Fact s t true) (h : t = v) :
    Map Fact s v true := h ▸ f

private theorem outputCast_val {s t v : Ordinal.{0}} (f : Map Fact s t true) (h : t = v)
    (x : Point s) : ((outputCast f h).fn x).val = (f.fn x).val := by
  subst v
  rfl

/-- One extra readable point past the first image realizes the
canonical six-entry high excess. -/
theorem excess_six_exact {a e d c : Ordinal.{0}} (ae : a < e) (ed : e < d)
    (f : Map Fact d c true) (fix : ∀ x : Point d, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le.trans ed.le⟩).val = e) :
    let z := (f.fn ⟨e,ed.le⟩).val
    Fact [a,a+1,e,e+1,z,z+1] 2 := by
  dsimp only
  have ad : a ≤ d := ae.le.trans ed.le
  have room := critical_image_gap f ad (hit.symm ▸ ae) fix
  have one : (1 : Ordinal) < ω ^ (ω : Ordinal) :=
    one_lt_omega0.trans_le (right_le_opow ω one_lt_omega0)
  have ae' : a+1 < e := ((isNormal_add_right a).strictMono one).trans_le (hit ▸ room)
  have el : e+1 ≤ d := add_one_le_iff.mpr ed
  let t : Point d := ⟨e+1,el⟩
  let z := (f.fn ⟨e,ed.le⟩).val
  have top : (f.fn t).val = z+1 := map_succ f el
  have next : (f.fn ⟨a+1,(ae'.trans ed).le⟩).val = e+1 :=
    (map_succ f (ae'.trans ed).le).trans (congrArg (·+1) hit)
  have ez : e+1 < z := next ▸ (map_lt f ⟨a+1,(ae'.trans ed).le⟩ ⟨e,ed.le⟩).2 ae'
  let points : List Ordinal.{0} := [a,a+1,e,e+1,z,z+1]
  let g := restrictView f t true
  let g' : Map Fact (e+1) (z+1) true := outputCast g top
  have values (x : Point (e+1)) : (g'.fn x).val = (f.fn (liftPoint t x)).val :=
    (outputCast_val g top x).trans (restrictView_apply f t true x)
  have az : a < z := ae.trans ((lt_add_one e).trans ez)
  have ord : points.Pairwise (· < ·) := by
    simp [points,List.pairwise_cons,ae,ae',ez,az,
      ae.trans (lt_add_one e),
      ae'.trans (lt_add_one e),(ae'.trans (lt_add_one e)).trans ez,
      (ae.trans (lt_add_one e)).trans (ez.trans (lt_add_one z)),
      (ae'.trans (lt_add_one e)).trans (ez.trans (lt_add_one z)),
      (lt_add_one e).trans ez,(lt_add_one e).trans (ez.trans (lt_add_one z)),
      ez.trans (lt_add_one z)]
  change Fact points 2
  apply (fact_iff_candidate (show points.getLast? = some (z+1) from rfl)).mpr
  change candidate Fact (z+1) points 2 true
  refine ⟨⟨ord,by decide,by simp [points]⟩,by simp [points],a,e+1,rfl,rfl,
    ez.trans (lt_add_one z),g',⟨fun x hx => (values x).trans (fix _ hx),?_,?_⟩⟩
  · intro i x y hx hy
    change (g'.fn x).val = y
    rw [values]
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    change i+2 < 6 at hi
    have hi' : i < 4 := by omega
    interval_cases i
    · have ex : liftPoint t x = ⟨a,ae.le.trans ed.le⟩ := Subtype.ext
        (Option.some.inj hx.symm)
      have ey : e = y := Option.some.inj hy
      exact (congrArg (fun p => (f.fn p).val) ex).trans (hit.trans ey)
    · have ex : liftPoint t x = ⟨a+1,(ae'.trans ed).le⟩ := Subtype.ext
        (Option.some.inj hx.symm)
      have ey : e+1 = y := Option.some.inj hy
      exact (congrArg (fun p => (f.fn p).val) ex).trans (next.trans ey)
    · have ex : liftPoint t x = ⟨e,ed.le⟩ := Subtype.ext
        (Option.some.inj hx.symm)
      have ey : z = y := Option.some.inj hy
      exact (congrArg (fun p => (f.fn p).val) ex).trans ey
    · have ex : liftPoint t x = t := Subtype.ext
        (Option.some.inj hx.symm)
      have ey : z+1 = y := Option.some.inj hy
      exact (congrArg (fun p => (f.fn p).val) ex).trans (top.trans ey)
  · exact (values _).trans top

/-- Existential form of the six-entry core, forgetting the image of e. -/
theorem excess_six_of_spare {a e d c : Ordinal.{0}} (H : SpareOverlap a e d c) :
    ∃ z, Fact [a,a+1,e,e+1,z,z+1] 2 := by
  obtain ⟨ae,ed,f,fix,hit,_⟩ := H
  exact ⟨_,excess_six_exact ae ed f fix hit⟩

/-- Every even high excess has this same six-point core. -/
theorem high_excess_six_core {xs : List Ordinal.{0}} {l : ℕ} (fact : Fact xs l)
    (size : xs.length = 2*l+2) (high : 2 ≤ l) :
    ∃ a e z : Ordinal.{0}, Fact [a,a+1,e,e+1,z,z+1] 2 := by
  obtain ⟨a,e,d,c,H⟩ := high_excess_map fact size high
  obtain ⟨z,h⟩ := excess_six_of_spare H
  exact ⟨a,e,z,h⟩

/-- Four-entry excess starts in the low language, but its first
image is strictly inside the source cap. There, clipping upgrades
the view to high and again supplies a suitable odd fact. -/
theorem low_excess_implies_spare {a e d c : Ordinal.{0}} (fact : Fact [a,e,d,c] 1) :
    ∃ out, SpareOverlap a e (e+1) out := by
  have cad := (fact_iff_candidate (show ([a,e,d,c] : List Ordinal).getLast? = some c from rfl)).1 fact
  change candidate Fact c [a,e,d,c] 1 false at cad
  obtain ⟨⟨sorted,_,_⟩,_,a',d',head,cut,dc,f,pin⟩ := cad
  have aa : a' = a := Option.some.inj head.symm
  have dd : d' = d := Option.some.inj cut.symm
  subst a'
  subst d'
  have ae : a < e := List.pairwise_iff_getElem.mp sorted 0 1 (by simp) (by simp) (by decide)
  have ed : e < d := List.pairwise_iff_getElem.mp sorted 1 2 (by simp) (by simp) (by decide)
  let f0 : Map Fact d c false := f
  let t : Point d := ⟨e,ed.le⟩
  have atE : (f0.fn t).val = d := pin.row 1 t d rfl rfl
  let g := restrictView_of_room f0 t (Or.inl ed) true
  have hit : (g.fn ⟨a,ae.le⟩).val = e := pin.row 0 ⟨a,ae.le.trans ed.le⟩ e rfl rfl
  have cap : (g.fn ⟨e,show e ≤ e from le_rfl⟩).val = d := atE
  have h := (exact_overlap_iterated_gaps ae (show e < (f0.fn t).val by rwa [atE]) g
    (fun p hp => pin.fixed (liftPoint t p) hp) hit rfl).2.2
  have one : (1 : Ordinal) < ω ^ ((ω : Ordinal)*ω) := by
    simpa only [opow_zero] using
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (mul_pos omega0_pos omega0_pos) :
        (ω : Ordinal)^(0 : Ordinal) < ω ^ ((ω : Ordinal)*ω))
  have ee : e+1 < d := by
    have ed' : e < (f0.fn t).val := atE.symm ▸ ed
    exact ((isNormal_add_right e).strictMono one).trans_le (atE ▸ h e ed')
  let t' : Point d := ⟨e+1,ee.le⟩
  let g' := restrictView_of_room f0 t' (Or.inl ee) true
  exact ⟨(f0.fn t').val,ae,lt_add_one e,g',fun p hp => pin.fixed (liftPoint t' p) hp,
    pin.row 0 ⟨a,ae.le.trans (lt_add_one e).le |>.trans ee.le⟩ e rfl rfl,rfl⟩

theorem low_excess_implies_suitable {a e d c : Ordinal.{0}} (fact : Fact [a,e,d,c] 1) :
    ∃ x, Fact [a,a+1,e,e+1,x] 2 := by
  obtain ⟨_,ae,ed,f,fix,hit,_⟩ := low_excess_implies_spare fact
  let t : Point (e+1) := ⟨e,ed.le⟩
  let x := (f.fn t).val
  have ex : e < x := hit ▸ (map_lt f ⟨a,ae.le.trans ed.le⟩ t).2 ae
  exact ⟨x,suitable_five_of_one_overlap ae ex (restrictView f t true)
    (fun p hp => fix (liftPoint t p) hp) hit rfl⟩

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawMacroLeaves
open LogicUnity.Lanes.AstraA8

def cleanExcessProbe : Pat := base ++
  (List.range' 3 4).map (nodeRow 0) ++ [([3,4,5,6,7,8],2)]

theorem cleanExcessProbe_valid : Valid cleanExcessProbe := by
  refine ⟨List.prefix_append .. |>.trans (List.prefix_append ..),?_⟩
  intro i hi
  have bound : i < 7 := hi
  interval_cases i <;>
    constructor <;>
    simp [cleanExcessProbe,base,List.range'_succ,nodeRow,RawOrderedCopy.Increasing,StepAllowed,fromEnd]

theorem cleanExcessProbe_clean : Clean cleanExcessProbe := by
  intro r hr h
  have cases : r = ([0,1,2],1) ∨ r = ([0,1,2,3],1) ∨
    r = nodeRow 0 3 ∨ r = nodeRow 0 4 ∨ r = nodeRow 0 5 ∨ r = nodeRow 0 6 ∨
    r = ([3,4,5,6,7,8],2) := by
      simpa [cleanExcessProbe,base,List.range'_succ] using hr
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 3 ≤ fromEnd [0,1,2] 2) h)
  · exact False.elim ((by decide : ¬ 3 ≤ fromEnd [0,1,2,3] 2) h)
  · exact Or.inl ⟨3,4,rfl⟩
  · exact Or.inl ⟨4,5,rfl⟩
  · exact Or.inl ⟨5,6,rfl⟩
  · exact Or.inl ⟨6,7,rfl⟩
  · exact Or.inr (Or.inr ⟨by decide,rfl⟩)

theorem cleanExcessProbe_rank : HasRankRaw cleanExcessProbe 5 := by
  let roots := F.rep 5 .nil .nil
  have move : M cleanExcessProbe = some (pat roots) := by decide
  have h := HasRankRaw.trans (by decide : case cleanExcessProbe = .M) move (raw_theorem_O roots)
  have value : roots.o = 5 := by norm_num [roots,F.rep,F.o]
  rwa [value] at h

theorem cleanExcessProbe_ranked : Ranked cleanExcessProbe := ⟨5,cleanExcessProbe_rank⟩

/-- This rank is unconditional. A certificate in the specific full
canonical system, which is stronger, would already solve G35(b). -/
theorem cleanExcessProbe_cert_implies_suitable {θ : ℕ → Ordinal.{0}}
    (cert : CleanRows.Cert EvenRibbon.active cleanExcessProbe θ) :
    ∃ a e c : Ordinal.{0}, Fact [a,a+1,e,e+1,c] 2 := by
  have mem : ([3,4,5,6,7,8],2) ∈ cleanExcessProbe := by decide
  have A := (cert.rows _ mem).1 (show 3 ≤ hd ([3,4,5,6,7,8],2) by decide)
  change Fact [θ 3,θ 4,θ 5,θ 6,θ 7,θ 8] 2 at A
  exact high_excess_of_overlap A rfl (by decide)

/-- Conversely, one spare-point overlap certifies the ranked probe.
The other rows are ordinary roots and demand no active row facts. -/
theorem cleanExcessProbe_cert_of_spare {a e d c : Ordinal.{0}} (H : SpareOverlap a e d c) :
    ∃ θ : ℕ → Ordinal.{0}, CleanRows.Cert EvenRibbon.active cleanExcessProbe θ := by
  obtain ⟨z,row⟩ := excess_six_of_spare H
  have aBig : (2 : Ordinal) < a := by
    obtain ⟨ae,ed,f,fix,hit,_⟩ := H
    let t : Point d := ⟨e,ed.le⟩
    let z' := (f.fn t).val
    have za : e < z' := hit ▸ (map_lt f ⟨a,ae.le.trans ed.le⟩ t).2 ae
    let g := restrictView f t true
    have gap := (exact_overlap_iterated_gaps ae za g (fun p hp => fix (liftPoint t p) hp) hit rfl).1
    have a0 : 0 < a := positive_first_move f (ae.le.trans ed.le) (hit.symm ▸ ae)
    have lower := gap 0 a0
    rw [zero_add] at lower
    have omega_pow : (ω : Ordinal) ≤ ω ^ ((ω : Ordinal)*ω) :=
      (Ordinal.le_mul_left ω omega0_pos).trans (right_le_opow (ω*ω) one_lt_omega0)
    exact ((Ordinal.natCast_lt_omega0 2).trans_le omega_pow).trans_le lower
  let chart : List Ordinal := [0,1,2,a,a+1,e,e+1,z,z+1]
  let θ (i : ℕ) := chart.getD i 0
  have order : chart.Pairwise (· < ·) := by
    change ([0,1,2] ++ [a,a+1,e,e+1,z,z+1] : List Ordinal).Pairwise (· < ·)
    apply List.pairwise_append.mpr
    refine ⟨by simp, (fact_shape row).1.1,?_⟩
    intro x hx y hy
    have ha : a ≤ y := by
      change y ∈ a :: [a+1,e,e+1,z,z+1] at hy
      rcases List.mem_cons.mp hy with rfl | later
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (fact_shape row).1.1).1 y later).le
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (zero_lt_two.trans aBig).trans_le ha
    · exact (one_lt_two.trans aBig).trans_le ha
    · exact aBig.trans_le ha
  refine ⟨θ,⟨?_,?_⟩⟩
  · intro i j ij hi
    have jb : j < chart.length := by change j ≤ 8 at hi; change j < 9; omega
    have ib := ij.trans jb
    change chart.getD i 0 < chart.getD j 0
    rw [List.getD_eq_getElem _ _ ib,List.getD_eq_getElem _ _ jb]
    exact List.pairwise_iff_getElem.mp order _ _ ib jb ij
  · intro r hr
    have cases : r = ([0,1,2],1) ∨ r = ([0,1,2,3],1) ∨
      r = nodeRow 0 3 ∨ r = nodeRow 0 4 ∨ r = nodeRow 0 5 ∨ r = nodeRow 0 6 ∨
      r = ([3,4,5,6,7,8],2) := by
        simpa [cleanExcessProbe,base,List.range'_succ] using hr
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    · simp [hd]
    · simp
    · simp [hd]
    · simp
    · simp [hd,nodeRow]
    · simp [nodeRow]
    · simp [hd,nodeRow]
    · simp [nodeRow]
    · simp [hd,nodeRow]
    · simp [nodeRow]
    · simp [hd,nodeRow]
    · simp [nodeRow]
    · intro _
      exact row
    · simp

/-- An unconditional rank-5 tape has a canonical diagram certificate
exactly when a spare-point overlap exists. -/
theorem cleanExcessProbe_cert_iff_spare :
    (∃ θ : ℕ → Ordinal.{0}, CleanRows.Cert EvenRibbon.active cleanExcessProbe θ) ↔
      ∃ a e d c : Ordinal.{0}, SpareOverlap a e d c := by
  constructor
  · rintro ⟨θ,cert⟩
    have mem : ([3,4,5,6,7,8],2) ∈ cleanExcessProbe := by decide
    have A := (cert.rows _ mem).1 (show 3 ≤ hd ([3,4,5,6,7,8],2) by decide)
    change Fact [θ 3,θ 4,θ 5,θ 6,θ 7,θ 8] 2 at A
    exact high_excess_map A rfl (by decide)
  · rintro ⟨a,e,d,c,H⟩
    exact cleanExcessProbe_cert_of_spare H

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.high_excess_six_core
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cleanExcessProbe_valid
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cleanExcessProbe_clean
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cleanExcessProbe_ranked
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cleanExcessProbe_cert_implies_suitable

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.low_excess_implies_suitable

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cleanExcessProbe_cert_iff_spare
