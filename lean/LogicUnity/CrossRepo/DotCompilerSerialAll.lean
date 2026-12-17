import LogicUnity.CrossRepo.UnitNotationCompilerPowOmega
import LogicUnity.CrossRepo.RnIndexCalibrationCore
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-! Normalize the right summand before serial addition of original
order-two codes. An isolated finite lead is absorbed by the first proper
row-one source. A wholly diagonal code instead names its length minus one. -/
namespace LogicUnity.CrossRepo.DotCompilerSerialAll

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnCodedMinima RnCanonicalValueLimit
open UnitNotationCompilerPowOmega RnKappaRecursion
open scoped Ordinal

abbrev O := Ordinal.{0}

def leadsFrom (c i : ℕ) :=
  (Finset.range (size c)).filter fun j => i < j ∧ rawRowBit c 1 i j = true

def liveSources (c : ℕ) :=
  (Finset.range (size c)).filter fun i => (leadsFrom c i).Nonempty

theorem mem_sources {c i : ℕ} :
    i ∈ liveSources c ↔ i < size c ∧ ∃ j, i < j ∧ j < size c ∧ rel c 1 i j := by
  simp only [liveSources,Finset.mem_filter,Finset.mem_range,Finset.Nonempty,leadsFrom,
    rawRowBit_spec _ _ _ _ (by decide : (1:ℕ) ≠ 0)]
  constructor
  · rintro ⟨hi,j,hj,hi',hr⟩
    exact ⟨hi,j,hi',hj,hr⟩
  · rintro ⟨hi,j,hi',hj,hr⟩
    exact ⟨hi,j,hj,hi',hr⟩

def trim (c s : ℕ) := encodeMatrix 2 (size c-s) fun k i j => rawRowBit c k (s+i) (s+j)

theorem trim_size (c s : ℕ) : size (trim c s) = size c-s := size_encodeMatrix _ _ _

theorem trim_rel {c s k i j : ℕ} (hk : k ≤ 2) (hi : i < size c-s) (hj : j < size c-s) :
    rel (trim c s) k i j ↔ rel c k (s+i) (s+j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · simp [rel]
  · rw [trim,rel_encodeMatrix _ _ _ hp hk hi hj]
    exact rawRowBit_spec _ _ _ _ hp.ne'

theorem trim_pattern {c s : ℕ} (hc : pattern 2 c) (hs : s < size c) :
    pattern 2 (trim c s) := by
  refine ⟨by rw [trim_size]; omega,?_⟩
  intro k hk x hx y hy z hz
  rw [trim_size] at hx hy hz
  simpa only [trim_rel (show k ≤ 2 by omega) hx hy, trim_rel (show k ≤ 2 by omega) hy hz,
    trim_rel (show k+1 ≤ 2 by omega) hx hy, trim_rel (show k+1 ≤ 2 by omega) hy hz,
    trim_rel (show k+1 ≤ 2 by omega) hx hz, trim_rel (show k+1 ≤ 2 by omega) hx hx] using
    hc.2 k hk (s+x) (by omega) (s+y) (by omega) (s+z) (by omega)

theorem trim_hasZeroEdge {c s : ℕ} (hs : s ∈ liveSources c) : HasZeroEdge (trim c s) := by
  obtain ⟨hs,k,hsk,hks,hr⟩ := mem_sources.1 hs
  have hj : k-s < size c-s := by omega
  have h0 : 0 < size c-s := by omega
  refine ⟨k-s,by omega,by simpa only [trim_size] using hj,?_⟩
  apply (trim_rel (by decide) h0 hj).2
  simpa only [Nat.add_zero, Nat.add_sub_of_le hsk.le] using hr

theorem subRow {c k i j : ℕ} (hc : pattern 2 c) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (hi : i < size c) (hj : j < size c) (h : rel c k i j) : rel c 1 i j := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact h
  · exact (hc.2 1 (by decide) i hi j hj j hj).2.1 h

private abbrev rows := RnWilken313.rows

private theorem value_spec {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← codeValue_eq_canonical RnWilken313.presents_rows hc]
  exact codeValue_valueIs RnWilken313.presents_rows hc

private theorem omega_le_source {a b : O} (hab : a < b) (h : rows 1 a b) : ω ≤ a := by
  by_contra! hh
  have hw : (ω : O) < ε_ 0 := Ordinal.omega0_lt_epsilon 0
  exact hh.not_ge (omega0_le_of_rows1_lt RnWilken313.presents_rows hab (hh.trans hw) h)

theorem trim_value {c s : ℕ} (hc : pattern 2 c) (hs : s ∈ liveSources c)
    (hfirst : ∀ t ∈ liveSources c, s ≤ t) :
    canonicalValue 2 (trim c s) = canonicalValue 2 c := by
  have hsc := (mem_sources.1 hs).1
  let d := trim c s
  have hd := trim_pattern hc hsc
  have hsiz : size d = size c-s := trim_size c s
  let up (x : Fin (size d)) : Fin (size c) := ⟨s+x.val, by have := x.isLt; omega⟩
  obtain ⟨⟨f,hfc,hft⟩,hminF⟩ := value_spec hc
  obtain ⟨⟨g,hgc,hgt⟩,hminG⟩ := value_spec hd
  have restrict : covers rows 2 d (fun x => f (up x)) := by
    refine ⟨fun u v h => hfc.1 (Nat.add_lt_add_left h s), ?_⟩
    intro k hk u v he
    exact hfc.2 k hk (up u) (up v)
      ((trim_rel hk (hsiz ▸ u.isLt) (hsiz ▸ v.isLt)).1 he)
  have htop (n : ℕ) (hn : 0 < n) : IsGreatest (Set.range fun x : Fin n => x.val) (n-1) := by
    refine ⟨⟨⟨n-1,by omega⟩,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    change x.val ≤ n-1
    have := x.isLt
    omega
  let j : Fin (size d) := ⟨size d-1,by have := hd.1; omega⟩
  have rst : IsGreatest (Set.range fun x => f (up x)) (f (up j)) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    have a := (htop (size d) hd.1).2 ⟨x,rfl⟩
    exact restrict.1.monotone a
  have low := (hminG ⟨_,restrict,rst⟩).trans (hft.2 ⟨_,rfl⟩)
  have h0 : 0 < size d := hd.1
  let z : Fin (size d) := ⟨0,h0⟩
  obtain ⟨k,hk,hks,hedge⟩ := trim_hasZeroEdge hs
  have home : ω ≤ g z := omega_le_source (hgc.1 (show z < ⟨k,hks⟩ from hk))
    (hgc.2 1 (by decide) z ⟨k,hks⟩ hedge)
  let paste (x : Fin (size c)) : O :=
    if h : x.val < s then (x.val : O)
    else g ⟨x.val-s,by rw [hsiz]; have := x.isLt; omega⟩
  have mono : StrictMono paste := by
    intro x y h
    have hxy : x.val < y.val := h
    by_cases hy : y.val < s
    · exact (show (x.val : O) < (y.val : O) by exact_mod_cast hxy) |> fun hh =>
        by simpa only [paste,dif_pos hy,dif_pos (hxy.trans hy)] using hh
    · by_cases hx : x.val < s
      · simp only [paste,dif_pos hx,dif_neg hy]
        exact (natCast_lt_omega0 _).trans_le (home.trans (hgc.1.monotone (Nat.zero_le _)))
      · simp only [paste,dif_neg hx,dif_neg hy]
        exact hgc.1 (show x.val-s < y.val-s by omega)
  have hpaste : covers rows 2 c paste := by
    refine ⟨mono,?_⟩
    intro k hk x y e
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact mono.monotone (show x ≤ y from e)
    · have xy : x.val ≤ y.val := pattern_rel_le hc k hk x.isLt y.isLt e
      by_cases hx : x.val < s
      · by_cases heq : x = y
        · subst y
          exact row_reflexive RnWilken313.presents_rows hp hk _
        · have lt : x.val < y.val := lt_of_le_of_ne xy (fun h => heq (Fin.ext h))
          exact (hx.not_ge (hfirst x (mem_sources.2 ⟨x.isLt,y,lt,y.isLt,
            subRow hc hp hk x.isLt y.isLt e⟩))).elim
      · have hy : ¬ y.val < s := by omega
        simp only [paste,dif_neg hx,dif_neg hy]
        apply hgc.2 k hk
        apply (trim_rel (i:=x.val-s) (j:=y.val-s) hk
          (by have := x.isLt; omega) (by have := y.isLt; omega)).2
        rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hx),Nat.add_sub_of_le (Nat.le_of_not_gt hy)]
  let j' : Fin (size c) := up j
  have jt : j'.val = size c-1 := by dsimp [j',up,j]; omega
  have hj' : ¬ j'.val < s := by omega
  have je : paste j' = g j := by
    simp only [paste,dif_neg hj']
    congr 1
    apply Fin.ext
    change s + j.val - s = j.val
    omega
  have gt' : g j = canonicalValue 2 d := by
    apply le_antisymm (hgt.2 ⟨j,rfl⟩)
    obtain ⟨u,hu⟩ := hgt.1
    rw [←hu]
    exact hgc.1.monotone ((htop _ hd.1).2 ⟨u,rfl⟩)
  have topPaste : IsGreatest (Set.range paste) (paste j') := by
    refine ⟨⟨j',rfl⟩,?_⟩
    rintro _ ⟨u,rfl⟩
    exact mono.monotone (show u.val ≤ j'.val by rw [jt]; exact (htop _ hc.1).2 ⟨u,rfl⟩)
  exact le_antisymm low (by rw [←gt',←je]; exact hminF ⟨paste,hpaste,topPaste⟩)

private theorem value_congr {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    (hs : size c = size d)
    (h : ∀ k ≤ 2, ∀ i < size c, ∀ j < size c, rel c k i j ↔ rel d k i j) :
    canonicalValue 2 c = canonicalValue 2 d := by
  have le {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
      (hs : size c = size d)
      (h : ∀ k ≤ 2, ∀ i < size c, ∀ j < size c, rel c k i j → rel d k i j) :
      canonicalValue 2 c ≤ canonicalValue 2 d := by
    obtain ⟨⟨g,hg,ht⟩,_⟩ := value_spec hd
    let inc (i : Fin (size c)) : Fin (size d) := ⟨i.val,hs ▸ i.isLt⟩
    let f := g ∘ inc
    have hf : covers rows 2 c f := by
      refine ⟨fun _ _ h => hg.1 h,?_⟩
      intro k hk i j e
      exact hg.2 k hk (inc i) (inc j) (h k hk i i.isLt j j.isLt e)
    have R : Set.range f = Set.range g := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨inc i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨⟨i.val,hs.symm ▸ i.isLt⟩,rfl⟩
    exact (value_spec hc).2 ⟨f,hf,R.symm ▸ ht⟩
  exact le_antisymm (le hc hd hs (fun k hk i hi j hj => (h k hk i hi j hj).1))
    (le hd hc hs.symm (fun k hk i hi j hj => (h k hk i (hs.symm ▸ hi) j (hs.symm ▸ hj)).2))

theorem diag_value {c : ℕ} (hc : pattern 2 c) (h : ¬ (liveSources c).Nonempty) :
    canonicalValue 2 c = ((size c - 1 : ℕ) : O) := by
  rw [← tailCode_canonicalValue hc.1]
  refine value_congr hc (tailCode_pureR1 hc.1).1 (tailCode_size _).symm ?_
  intro k hk i hi j hj
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · simp [rel]
  rw [tailCode_rel hp hk hi hj]
  constructor
  · intro e
    have hm := pattern_rel_le hc k hk hi hj e
    by_contra he
    have hl := lt_of_le_of_ne hm he
    exact h ⟨i,mem_sources.2 ⟨hi,j,hl,hj,subRow hc hp hk hi hj e⟩⟩
  · rintro rfl
    have kk : k - 1 < 2 := by omega
    have v := (hc.2 (k-1) kk i hi i hi i hi).1
    rwa [Nat.sub_add_cancel hp] at v

def serialAll (c d : ℕ) : ℕ :=
  if h : (liveSources d).Nonempty then
    serialCat c (trim d ((liveSources d).min' h))
  else if size d = 1 then c else serialCat c (tailCode (size d-1))

theorem serialAll_correct {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) :
    pattern 2 (serialAll c d) ∧
    canonicalValue 2 (serialAll c d) = canonicalValue 2 c + canonicalValue 2 d := by
  unfold serialAll
  split
  · next h =>
    let s := (liveSources d).min' h
    have hsm : s ∈ liveSources d := Finset.min'_mem _ h
    have htrim := trim_pattern hd (mem_sources.1 hsm).1
    refine ⟨serialCat_pattern hc htrim,?_⟩
    rw [serialCat_canonicalValue_add hc htrim (trim_hasZeroEdge hsm),
      trim_value hd hsm (fun t ht => Finset.min'_le _ _ ht)]
  · next h =>
    rw [diag_value hd h]
    split
    · next h1 => simpa [h1] using hc
    · next h1 =>
      have hp : 0 < size d-1 := by have := hd.1; omega
      exact ⟨serialCat_pattern hc (tailCode_pureR1 hp).1, serialCat_tailCode_canonicalValue hc hp⟩

noncomputable def asValue (c : ℕ) (hc : pattern 2 c) : canonicalRange 2 :=
  ⟨canonicalValue 2 c,⟨c,hc,rfl⟩⟩

theorem serialAll_index {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) :
    valueIndex (asValue (serialAll c d) (serialAll_correct hc hd).1) =
      valueIndex (asValue c hc) + valueIndex (asValue d hd) :=
  by
    let a := asValue c hc
    let b := asValue d hd
    have e : asValue (serialAll c d) (serialAll_correct hc hd).1 =
        RnCanonicalOrderTypeLaws.addRange a b := Subtype.ext (serialAll_correct hc hd).2
    rw [e]
    exact RnCanonicalOrderTypeLaws.valueIndex_add a b

def appendONote (c : ℕ) (a : NONote) : ℕ := serialAll c (compileONote a.val)

theorem appendONote_pattern {c : ℕ} (hc : pattern 2 c) (a : NONote) :
    pattern 2 (appendONote c a) := (serialAll_correct hc (compileONote_pattern a)).1

/-- The complete compiler below ε₀ can now be used as a uniform
right-suffix operation at *any* canonical prefix index. -/
theorem appendONote_index {c : ℕ} (hc : pattern 2 c) (a : NONote) :
    valueIndex (asValue (appendONote c a) (appendONote_pattern hc a)) =
      valueIndex (asValue c hc) + a.repr := by
  have h := serialAll_index hc (compileONote_pattern a)
  have e : valueIndex (asValue (compileONote a.val) (compileONote_pattern a)) = a.repr :=
    compileONote_valueIndex a
  rw [e] at h
  exact h

#print axioms trim_value
#print axioms diag_value
#print axioms serialAll_correct
#print axioms serialAll_index
#print axioms appendONote_index
end LogicUnity.CrossRepo.DotCompilerSerialAll
