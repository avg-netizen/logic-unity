import LogicUnity.CrossRepo.SigmaPlusDiagram

/-! D⁺ supplies both rows of a singleton completion request, exactly as the
full diagram does (`ReflectionDiagramInterpolation`): the even row by the
clipped high map, the odd row by the original map. Hence D⁺ is an
`ImageSys`, with no seed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem get_halves {A B Z : List Ω} (len : A.length = B.length) {i : ℕ}
    (lt : i < A.length) :
    (A ++ B ++ Z)[i]? = A[i]? ∧
      (A ++ B ++ Z)[i+A.length]? = B[i]? := by
  have bt : i < B.length := len ▸ lt
  have notlt : ¬ i + A.length < A.length := by omega
  simp [List.getElem?_append, lt, bt, notlt]

/-- All pairs in a concatenation of equally long halves are accounted
for by the image of the left list; an odd final point uses the cap pin. -/
private theorem pins_halves {e c a : Ω} (f : Map Fact e c true)
    (A B : List Ω) (odd : Bool) (len : A.length = B.length) (Bne : B ≠ [])
    (fix : ∀ (x : Point e), x.val < a → (f.fn x).val = x.val)
    (pair : ∀ (i : ℕ) (x : Point e) y, A[i]? = some x.val → B[i]? = some y → (f.fn x).val = y)
    (first : odd = true → B[0]? = some e)
    (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    Pins f.fn a (A ++ B ++ if odd then [c] else []) A.length := by
  refine ⟨fix,?_,cap⟩
  intro i x y hx hy
  by_cases ilt : i < A.length
  · have h := get_halves (Z := if odd then [c] else []) len ilt
    exact pair i x y (h.1.symm.trans hx) (h.2.symm.trans hy)
  · have iy := (List.getElem?_eq_some_iff.mp hy).1
    cases odd
    · simp only [Bool.false_eq_true, if_false, List.append_nil, List.length_append] at iy
      omega
    · simp [List.length_append] at iy
      have eq : i = A.length := by omega
      subst i
      have ex : x.val = e := by
        have h : (A ++ B ++ [c])[A.length]? = some e := by
          have nz : 0 < B.length := List.length_pos_iff.mpr Bne
          rw [List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
            List.getElem?_append_left nz]
          exact first rfl
        exact Option.some.inj (hx.symm.trans h)
      have ey : y = c := by
        have h : (A ++ B ++ [c])[A.length + A.length]? = some c := by
          have eq : A.length + A.length - A.length = B.length := by omega
          have no : ¬ A.length + A.length < A.length := by omega
          simp [List.append_assoc,List.getElem?_append,no,eq]
        exact Option.some.inj (hy.symm.trans h)
      have ex' : x = ⟨e,le_rfl⟩ := Subtype.ext ex
      rw [ex',ey,cap]

omit [WellFoundedLT Ω] in
private theorem sorted_append {A B : List Ω} (a : A.Pairwise (· < ·)) (b : B.Pairwise (· < ·))
    (lt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (A ++ B).Pairwise (· < ·) := List.pairwise_append.mpr ⟨a,b,lt⟩

/-- Both completion facts are obtained from the pinned elementary
diagram, with no additional reflection or interpolation assumption. -/
theorem singleton : SingleInterp (system (Ω := Ω)) := by
  classical
  intro A B c t len large h gap
  change Fact (A ++ B ++ [c]) A.length at h
  have Bn : B ≠ [] := by
    intro e
    have hz : A.length = 0 := by simpa [e] using len
    omega
  obtain ⟨b,B',rfl⟩ := List.exists_cons_of_ne_nil Bn
  let B : List Ω := b :: B'
  change A.length = B.length at len
  change Fact (A ++ B ++ [c]) A.length at h
  change InGap A (B ++ [c]) t at gap
  have atEnd : (A ++ B ++ [c]).getLast? = some c := by simp
  have high : (A.length != 1) = true := bne_iff_ne.mpr (by omega)
  have hh := (fact_iff_candidate atEnd).1 h
  rw [high] at hh
  obtain ⟨⟨ord,_,_⟩,_,a,e,head,cap,ec,f,pins⟩ := hh
  have cut_idx : (A ++ B ++ [c]).length - 1 - A.length = A.length := by
    simp only [List.length_append,List.length_singleton]
    omega
  rw [cut_idx] at cap
  have eb : e = b := by
    have atB : (A ++ B ++ [c])[A.length]? = some b := by simp [B]
    exact Option.some.inj (cap.symm.trans atB)
  subst e
  let ft : Map Fact b c true := f
  have P : Pins ft.fn a (A ++ B ++ [c]) A.length := pins
  have bc : b < c := ec
  have tb : t < b := gap.2 b (by simp [B])
  let T : Point b := ⟨t,tb.le⟩
  let y : Ω := (ft.fn T).val
  have yc : y < c := by
    have lt := (show (ft.fn T).val < (ft.fn ⟨b,le_rfl⟩).val from ft.mono (show T < (⟨b,le_rfl⟩ : Point b) from tb))
    rwa [P.cap] at lt
  have fixedBefore (x : Point b) (hx : x.val < a) : (ft.fn x).val = x.val := P.fixed x hx
  have oldPair (i : ℕ) (x : Point b) (z : Ω)
      (hx : A[i]? = some x.val) (hz : B[i]? = some z) : (ft.fn x).val = z := by
    have ilt := (List.getElem?_eq_some_iff.mp hx).1
    have pair := get_halves (Z := [c]) len ilt
    exact P.row i x z (pair.1.trans hx) (pair.2.trans hz)
  have By (z : Ω) (hz : z ∈ B) : z < y := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
    have ia : i < A.length := by omega
    let x : Point b := ⟨A[i],((gap.1 _ (List.getElem_mem ia)).trans tb).le⟩
    have image := oldPair i x B[i] (List.getElem?_eq_getElem ia) (List.getElem?_eq_getElem hi)
    have xy : (ft.fn x).val < y := (show (ft.fn x).val < (ft.fn T).val from ft.mono (show x < T from gap.1 _ (List.getElem_mem ia)))
    rwa [image] at xy
  have by' : b < y := By b (by simp [B])
  have targetGap : InGap (A ++ B) [c] y := by
    refine ⟨?_,by simpa using yc⟩
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact (gap.1 z h).trans (tb.trans by')
    · exact By z h
  have An : A ≠ [] := by intro eq; simp [eq] at large
  have aHead : A.head? = some a := by
    simpa only [List.append_assoc,List.head?_append_of_ne_nil _ An] using head
  have hb : B.head? = some b := rfl
  have ht : T.val < b := tb
  let fe := clip ft T y rfl true
  have capEven : (fe.fn ⟨t,le_rfl⟩).val = y := rfl
  have fixedEven (x : Point t) (hx : x.val < a) : (fe.fn x).val = x.val :=
    fixedBefore (lift T x) hx
  have capOdd : (ft.fn ⟨b,le_rfl⟩).val = c := P.cap
  have lenNew : (A ++ [t]).length = (B ++ [y]).length := by simp [len]
  have pairOdd (i : ℕ) (x : Point b) (z : Ω)
      (hx : (A ++ [t])[i]? = some x.val)
      (hz : (B ++ [y])[i]? = some z) : (ft.fn x).val = z := by
    by_cases ilt : i < A.length
    · have blt : i < B.length := len ▸ ilt
      rw [List.getElem?_append_left ilt] at hx
      rw [List.getElem?_append_left blt] at hz
      exact oldPair i x z hx hz
    · have il : i = A.length := by
        have bd := (List.getElem?_eq_some_iff.mp hx).1
        simp only [List.length_append,List.length_singleton] at bd
        omega
      subst i
      have xt : x = T := Subtype.ext (by simpa using hx.symm)
      have zy : z = y := by simpa [len] using hz.symm
      rw [xt,zy]
  have pairEven (i : ℕ) (x : Point t) (z : Ω)
      (hx : (A ++ [t])[i]? = some x.val)
      (hz : (B ++ [y])[i]? = some z) : (fe.fn x).val = z :=
    pairOdd i (lift T x) z hx hz

  obtain ⟨left,right,_⟩ := List.pairwise_append.mp ord
  obtain ⟨oa,ob,_⟩ := List.pairwise_append.mp left
  have inMid : (A ++ [t] ++ B).Pairwise (· < ·) := by
    apply sorted_append (sorted_append oa (by simp) (by simpa using gap.1)) ob
    intro x hx z hz
    have tz := gap.2 z (List.mem_append_left _ hz)
    rcases List.mem_append.mp hx with ha | ht'
    · exact (gap.1 x ha).trans tz
    · obtain rfl := List.mem_singleton.mp ht'
      exact tz
  have inEven : (A ++ [t] ++ B ++ [y]).Pairwise (· < ·) := by
    apply sorted_append inMid (by simp)
    intro x hx z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_append.mp hx with ha | hb'
    · rcases List.mem_append.mp ha with ha' | ht'
      · exact (gap.1 x ha').trans (tb.trans by')
      · obtain rfl := List.mem_singleton.mp ht'
        exact tb.trans by'
    · exact By x hb'
  have inOdd : (A ++ [t] ++ B ++ [y] ++ [c]).Pairwise (· < ·) := by
    apply sorted_append inEven (by simp)
    intro x hx z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_append.mp hx with before | hy
    · rcases List.mem_append.mp before with ha | hb'
      · rcases List.mem_append.mp ha with ha' | ht'
        · exact (gap.1 x ha').trans (tb.trans bc)
        · obtain rfl := List.mem_singleton.mp ht'
          exact tb.trans bc
      · exact (By x hb').trans yc
    · obtain rfl := List.mem_singleton.mp hy
      exact yc
  have firstNew : (A ++ [t] ++ B ++ [y]).head? = some a := by
    simpa only [List.append_assoc,List.head?_append_of_ne_nil _ An] using aHead
  have firstOdd : (A ++ [t] ++ B ++ [y] ++ [c]).head? = some a := by
    simpa only [List.append_assoc,List.head?_append_of_ne_nil _ An] using aHead
  have locEven : (A ++ [t] ++ B ++ [y])[(A ++ [t] ++ B ++ [y]).length - 1 - (A.length+1)]? = some t := by
    have calc_idx : (A ++ [t] ++ B ++ [y]).length - 1 - (A.length+1) = A.length := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [calc_idx]
    simp
  have locOdd : (A ++ [t] ++ B ++ [y] ++ [c])[(A ++ [t] ++ B ++ [y] ++ [c]).length - 1 -
      (A.length+1)]? = some b := by
    have calc_idx : (A ++ [t] ++ B ++ [y] ++ [c]).length - 1 - (A.length+1) = A.length+1 := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [calc_idx]
    simp [B]
  have strength : ((A.length+1) != 1) = true := bne_iff_ne.mpr (by omega)
  have firstRight : (B ++ [y])[0]? = some b := by simp [B]
  have evenLast : (A ++ [t] ++ B ++ [y]).getLast? = some y := by
    rw [List.getLast?_append]
    rfl
  have oddLast : (A ++ [t] ++ B ++ [y] ++ [c]).getLast? = some c := by
    rw [List.getLast?_append]
    rfl
  refine ⟨y,targetGap,?_,?_⟩
  · apply (fact_iff_candidate evenLast).2
    rw [strength]
    refine ⟨⟨inEven,by omega,?_⟩,?_,a,t,firstNew,locEven,tb.trans by',fe,?_⟩
    · simp only [List.length_append,List.length_singleton]
      omega
    · simp only [List.length_append,List.length_singleton]
      omega
    · change Pins fe.fn _ _ _
      simpa [List.append_assoc] using pins_halves fe (A ++ [t]) (B ++ [y]) false lenNew
          (by simp) fixedEven pairEven (by simp) capEven
  · apply (fact_iff_candidate oddLast).2
    rw [strength]
    refine ⟨⟨inOdd,by omega,?_⟩,?_,a,b,firstOdd,locOdd,ec,ft,?_⟩
    · simp only [List.length_append,List.length_singleton]
      omega
    · simp only [List.length_append,List.length_singleton]
      omega
    · simpa [List.append_assoc] using pins_halves ft (A ++ [t]) (B ++ [y]) true lenNew
          (by simp) fixedBefore pairOdd (fun _ => firstRight) capOdd

noncomputable def imageSystem : ImageSys Ω := ImageSys.ofSingleInterp system singleton

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.singleton
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.imageSystem
