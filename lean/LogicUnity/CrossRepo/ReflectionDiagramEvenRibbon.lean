import LogicUnity.CrossRepo.ReflectionDiagramDisjointTail
import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! An unconditional common-tail map supports a live Clean tape
with a whole ladder of active balanced even rows, not just an
isolated row. The surrounding roots impose no active fact. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.EvenRibbon

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy Clipping RawMacroLeaves
open LogicUnity.Lanes.AstraA8

def ribbonRow (m i : ℕ) : Row × ℕ :=
  if i ≤ m+3 then nodeRow 0 i
  else (List.range' 3 (i-(m+1)) ++ List.range' (m+3) (i-(m+1)),i-(m+1))

def ribbon (m : ℕ) : Pat := base ++ (List.range' 3 (2*m-1)).map (ribbonRow m)

theorem length_ribbon {m : ℕ} (hm : 3 ≤ m) : (ribbon m).length = 2*m+1 := by
  simp only [ribbon,base,List.length_append,List.length_cons,List.length_nil,
    List.length_range',List.length_map]
  omega

private theorem orderedBlocks {m w : ℕ} (wm : w ≤ m) :
    (List.range' 3 w ++ List.range' (m+3) w).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_lt_range' _,List.pairwise_lt_range' _,?_⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hy
  omega

private theorem ribbonRow_at {m i : ℕ} (lo : 3 ≤ i) (hi : i ≤ 2*m+1) :
    RowAt i (ribbonRow m i) := by
  by_cases h : i ≤ m+3
  · simp only [ribbonRow,if_pos h,nodeRow]
    refine ⟨?_,by simp,rfl,rfl,?_⟩
    · simp [Increasing,List.pairwise_cons]
      omega
    · apply Or.inl
      simp
  · simp only [ribbonRow,if_neg h]
    let w := i-(m+1)
    have w3 : 3 ≤ w := by dsimp [w]; omega
    have wm : w ≤ m := by dsimp [w]; omega
    let L := List.range' 3 w
    let R := List.range' (m+3) w
    have lens : (L++R).length = 2*w := by simp [L,R]; omega
    have lastAt {b : ℕ} (hb : 0 < b) (bw : b ≤ w) :
        fromEnd (L++R) b = m+3+(w-b) := by
      have idx : (L++R).length-b = L.length+(w-b) := by
        rw [lens]
        simp [L]
        omega
      have small : w-b < R.length := by simp [R]; omega
      rw [fromEnd,idx,
        List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      change R.getD (w-b) 0 = _
      rw [List.getD_eq_getElem _ _ small]
      simp [R]
    change RowAt i (L++R,w)
    refine ⟨orderedBlocks wm,by rw [lens]; omega,?_,?_,?_⟩
    · rw [lastAt (by decide) (by omega)]
      dsimp [w]
      omega
    · rw [lastAt (by decide) (by omega)]
      dsimp [w]
      omega
    · change StepAllowed (L++R).length w
      rw [lens]
      exact Or.inr (Or.inr ⟨by omega,by omega,Or.inl rfl⟩)

theorem ribbon_valid {m : ℕ} (hm : 3 ≤ m) : Valid (ribbon m) := by
  refine ⟨List.prefix_append ..,?_⟩
  intro i hi
  by_cases old : i < base.length
  · have baseValid : Valid base := valid_iff_syntax.mpr (by decide)
    simpa only [ribbon,List.getElem_append_left old] using baseValid.rows i old
  · have hb : base.length = 2 := rfl
    have top : i < 2*m+1 := (length_ribbon hm) ▸ hi
    have get : (ribbon m)[i] = ribbonRow m (i+1) := by
      simp only [ribbon,List.getElem_append_right (Nat.le_of_not_gt old),
        List.getElem_map,List.getElem_range',Nat.one_mul,hb]
      congr 1
      omega
    rw [get]
    apply ribbonRow_at <;> omega

theorem ribbon_clean (m : ℕ) : Clean (ribbon m) := by
  intro r hr lo
  rcases List.mem_append.mp hr with old | more
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at old
    rcases old with rfl | rfl <;> contradiction
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp more
    by_cases h : i ≤ m+3
    · exact Or.inl ⟨i,i+1,by simp [ribbonRow,h,nodeRow]⟩
    · have hp : 0 < i-(m+1) := by omega
      right; right
      refine ⟨?_,?_⟩
      · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simp only [ribbonRow,if_neg h,hd,hn,List.range'_succ,List.cons_append]
        change 3 ≤ 3
        decide
      · simp [ribbonRow,h,suitable]
        omega

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

noncomputable def active : CleanRows.Sys Ω := ⟨Fact,reflect_fact⟩

/-- Only the even rows are active. No base or low/root fact is
borrowed from the conditional full-base constructions. -/
theorem cert_of_evenFacts {m : ℕ} {θ : ℕ → Ω}
    (inc : StrictMono θ) (facts : ∀ w, 3 ≤ w → w ≤ m →
      Fact ((List.range' 3 w ++ List.range' (m+3) w).map θ) w) :
    CleanRows.Cert active (ribbon m) θ := by
  refine ⟨fun i j ij _ => inc ij,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with old | more
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at old
    rcases old with rfl | rfl <;> simp [CleanRows.Holds,hd]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp more
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
    have lim : i ≤ 2*m+1 := by omega
    by_cases h : i ≤ m+3
    · simp [CleanRows.Holds,ribbonRow,h,nodeRow,hd]
    · have w3 : 3 ≤ i-(m+1) := by omega
      have wm : i-(m+1) ≤ m := by omega
      simp only [ribbonRow,if_neg h,CleanRows.Holds]
      refine ⟨fun _ => facts _ w3 wm,?_⟩
      intro p j k bad
      have eo : i-(m+1) = 3 := congrArg Prod.snd bad
      have eqHead := congrArg (fun z : Row × ℕ => z.1.head?) bad
      rw [eo] at eqHead
      change (some 3 : Option ℕ) = some 0 at eqHead
      contradiction


omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem rangeMap_at (X : ℕ → Ω) {a n i : ℕ} (h : i < n) :
    ((List.range' a n).map X)[i]? = some (X (a+i)) := by
  rw [List.getElem?_eq_getElem (by simp [h])]
  simp

private def capCast {s t u : Ω} (f : Map Fact s t true) (h : t = u) : Map Fact s u true := h ▸ f

private theorem capCast_val {s t u : Ω} (f : Map Fact s t true) (h : t = u) (x : Point s) :
    ((capCast f h).fn x).val = (f.fn x).val := by cases h; rfl

/-- A single elementary shift of the full disjoint tail supplies every
active even row: shorter rows just use a clipped cap. -/
theorem cert_of_tailMap {m : ℕ} (hm : 3 ≤ m) {X : ℕ → Ω} (inc : StrictMono X)
    (f : Map Fact (X (3+(m-1))) (X (m+3+(m-1))) true)
    (fixed : ∀ x : Point (X (3+(m-1))), x.val < X 3 → (f.fn x).val = x.val)
    (pin : ∀ i < m, ∀ h : X (3+i) ≤ X (3+(m-1)),
      (f.fn ⟨X (3+i),h⟩).val = X (m+3+i)) :
    CleanRows.Cert active (ribbon m) X := by
  apply cert_of_evenFacts inc
  intro w w3 wm
  let j := w-1
  have jlt : j < w := by dsimp [j]; omega
  let t : Point (X (3+(m-1))) := ⟨X (3+j),inc.monotone (by dsimp [j]; omega)⟩
  have ep : (f.fn t).val = X (m+3+j) := pin j (jlt.trans_le wm) t.prop
  let fc := restrictView f t true
  let g := capCast fc ep
  have geq (x : Point (X (3+j))) : (g.fn x).val = (f.fn (liftPoint t x)).val := by
    exact (capCast_val fc ep x).trans (restrictView_apply f t true x)
  let L := (List.range' 3 w).map X
  let R := (List.range' (m+3) w).map X
  have lengths : L.length = R.length := by simp [L,R]
  have wide : 2 ≤ L.length := by simp [L]; omega
  have sorted : (L++R).Pairwise (· < ·) := by
    rw [show L++R = (List.range' 3 w ++ List.range' (m+3) w).map X by simp [L,R]]
    exact List.pairwise_map.mpr ((orderedBlocks wm).imp (fun h => inc h))
  have head : L.head? = some (X 3) := by
    rw [List.head?_eq_getElem?]
    simpa [L] using rangeMap_at (X:=X) (a:=3) (i:=0) (by omega : 0 < w)
  have endL : L.getLast? = some (X (3+j)) := by
    rw [List.getLast?_eq_getElem?]
    simpa only [L,List.length_map,List.length_range',j] using
      rangeMap_at (X:=X) (a:=3) jlt
  have endR : R.getLast? = some (X (m+3+j)) := by
    rw [List.getLast?_eq_getElem?]
    simpa only [R,List.length_map,List.length_range',j] using
      rangeMap_at (X:=X) (a:=m+3) jlt
  have F := even_fact_of_common_tail lengths wide sorted head endL endR
    (inc (by omega : 3+j < m+3+j)) g
    (fun x hx => (geq x).trans (fixed _ hx)) (by
      intro i x y xi yi
      have ilt : i < w := by
        have z := (List.getElem?_eq_some_iff.mp xi).1
        simpa only [L,List.length_map,List.length_range'] using z
      have left : X (3+i) = x.val := Option.some.inj ((rangeMap_at X ilt).symm.trans xi)
      have right : X (m+3+i) = y := Option.some.inj ((rangeMap_at X ilt).symm.trans yi)
      rw [geq]
      have eq : liftPoint t x = ⟨X (3+i),left.symm ▸ (liftPoint t x).prop⟩ :=
        Subtype.ext left.symm
      rw [eq,pin i (ilt.trans_le wm),right]) (by
        rw [geq]
        exact ep)
  simpa only [List.map_append,L,R,List.length_map,List.length_range'] using F

theorem ranked_of_tailMap {m : ℕ} (hm : 3 ≤ m) {X : ℕ → Ω} (inc : StrictMono X)
    (f : Map Fact (X (3+(m-1))) (X (m+3+(m-1))) true)
    (fixed : ∀ x : Point (X (3+(m-1))), x.val < X 3 → (f.fn x).val = x.val)
    (pin : ∀ i < m, ∀ h : X (3+i) ≤ X (3+(m-1)),
      (f.fn ⟨X (3+i),h⟩).val = X (m+3+i)) :
    Ranked (ribbon m) :=
  CleanRows.clean_ranked_of_cert active (ribbon_valid hm) (ribbon_clean m)
    (cert_of_tailMap hm inc f fixed pin)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.EvenRibbon

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.EvenRibbon.ranked_of_tailMap
