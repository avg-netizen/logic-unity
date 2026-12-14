import LogicUnity.CrossRepo.ReflectionForestHeight
import LogicUnity.CrossRepo.ReflectionRecursiveTriples

/-! Two leaves with an extra terminal top reflect to two whole leaves at a
lower head. Iterating this transfer provides a carrier bound and rules out
uniform prolongation, without assuming any property of the canonical system. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops

open Ordinal Order ReflectionCertificates.ForestHeight ReflectionCertificates.Converse
open LogicUnity.TrackA.Raw

variable {κ : Ordinal.{0}} (S : CleanRows.Sys (Points κ))

/-- The last pair of a two-leaf diagram has n+1 distinct tops. -/
def Leaves (n : ℕ) (a : Points κ) : Prop :=
  ∃ b c : Points κ, a < b ∧ b < c ∧ S.Act [a,b,c] 1 ∧
    ∃ ts, ts.length = n+1 ∧ Stack S a c ts

private theorem reflect_terminal {a b c top q : Points κ}
    (ab : a < b) (bc : b < c) (qa : q < a) (first : S.Act [a,b,c] 1)
    {ts : List (Points κ)} (term : Stack S a c (ts ++ [top])) :
    ∃ x, q < x ∧ x < a ∧ ∃ y, x < y ∧ y < a ∧ S.Act [x,y,a] 1 ∧
      ∃ zs, zs.length = ts.length ∧ Stack S x a zs := by
  classical
  let F : Finset (Points κ) := insert q (insert a (insert b (insert c ts.toFinset)))
  have ct := (term.2 top (by simp)).1
  have before : ∀ t ∈ ts, t < top := fun t ht =>
    (List.pairwise_append.mp term.1).2.2 _ ht _ (by simp)
  obtain ⟨h, hm, fix, pin, preserve⟩ := S.reflect [a,c] top 1
    (term.2 top (by simp)).2 F (by
      intro x hx
      simp only [F, Finset.mem_insert, List.mem_toFinset] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx
      · exact qa.trans (ab.trans (bc.trans ct))
      · exact ab.trans (bc.trans ct)
      · exact bc.trans ct
      · exact ct
      · exact before _ hx)
  have hq := fix q (by simp [F]) (by simp; exact ⟨qa,qa.trans (ab.trans bc)⟩)
  have hc := pin 0 a c rfl rfl (by simp [F])
  have hx : q < h a := by simpa [hq] using hm q (by simp [F]) a (by simp [F]) qa
  have hy := hm a (by simp [F]) b (by simp [F]) ab
  have ys : h b < a := by simpa [hc] using hm b (by simp [F]) c (by simp [F]) bc
  have main := preserve _ _ first (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [F])
  refine ⟨h a,hx,hy.trans ys,h b,hy,ys,by simpa [hc] using main,ts.map h,by simp,?_⟩
  refine ⟨List.pairwise_map.mpr ?_, ?_⟩
  · apply (List.pairwise_append.mp term.1).1.imp_of_mem
    intro x y hx hy xy
    exact hm x (by simp [F,hx]) y (by simp [F,hy]) xy
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hct, act⟩ := term.2 t (by simp [ht])
    have carried := preserve _ _ act (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [F,ht])
    exact ⟨by simpa [hc] using hm c (by simp [F]) t (by simp [F,ht]) hct,
      by simpa [hc] using carried⟩

theorem lower_with_terminal {n : ℕ} {a q : Points κ} (qa : q < a)
    (w : Leaves S (n+1) a) :
    ∃ x, q < x ∧ x < a ∧ Leaves S n x := by
  obtain ⟨b,c,ab,bc,first,ts,len,stack⟩ := w
  have ne : ts ≠ [] := by intro e; simp [e] at len
  let top := ts.getLast ne
  let prev := ts.dropLast
  have e : prev ++ [top] = ts := List.dropLast_concat_getLast ne
  obtain ⟨x,qx,xa,y,xy,ya,act,zs,zl,zs'⟩ :=
    reflect_terminal S ab bc qa first (by rwa [e])
  refine ⟨x,qx,xa,y,a,xy,ya,act,zs,?_,zs'⟩
  simpa [prev, List.length_dropLast, len] using zl

theorem base_gap {a : Points κ} (w : Leaves S 0 a) :
    Gap a.val (ω ^ ((ω : Ordinal) + 1)) := by
  rw [opow_add_one]
  apply gap_mul_omega
  intro q qa
  let Q : Points κ := ⟨q,qa.trans a.prop⟩
  obtain ⟨b,c,ab,bc,first,ts,len,stack⟩ := w
  have ne : ts ≠ [] := by intro e; simp [e] at len
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ts ne
  have single : Stack S a c ([] ++ [t]) := by
    refine ⟨by simp,?_⟩
    intro z hz
    have eq : z = t := by simpa using hz
    subst z
    exact stack.2 t ht
  obtain ⟨x,qx,xa,y,xy,ya,act,_⟩ := reflect_terminal S ab bc (q := Q) qa first single
  exact ⟨x.val,qx,xa,gap_of_cofinal_tops S xy ya (clone_top S ab bc ya first act xy)⟩

/-- Each extra terminal top adds exactly one to the exponent of this
necessary carrier bound. This is not a claim of sharpness. -/
theorem ordinal_gap {n : ℕ} {a : Points κ} (w : Leaves S n a) :
    Gap a.val (ω ^ ((ω : Ordinal) + ((n : Ordinal) + 1))) := by
  induction n generalizing a with
  | zero => simpa using base_gap S w
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, opow_add_one]
    apply gap_mul_omega
    intro q qa
    let Q : Points κ := ⟨q,qa.trans a.prop⟩
    obtain ⟨x,qx,xa,below⟩ := lower_with_terminal S (q := Q) qa w
    exact ⟨x.val,qx,xa,ih below⟩

private theorem not_first_point {a : Points κ} (w : Leaves S 0 a) :
    ∃ x : Points κ, x < a := by
  classical
  obtain ⟨b,c,ab,bc,_,ts,len,stack⟩ := w
  have ne : ts ≠ [] := by intro e; simp [e] at len
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ts ne
  obtain ⟨ct, act⟩ := stack.2 t ht
  obtain ⟨h, hm, _, pin, _⟩ := S.reflect [a,c] t 1 act {a,c} (by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ab.trans (bc.trans ct)
    · exact ct)
  have hc := pin 0 a c rfl rfl (by simp)
  exact ⟨h a, by simpa [hc] using hm a (by simp) c (by simp) (ab.trans bc)⟩

/-- If two leaves are possible, a least such head cannot support any
version of its two-leaf diagram with a duplicated terminal top. -/
theorem exists_isolated_head (has : ∃ a, Leaves S 0 a) :
    ∃ a, Leaves S 0 a ∧ ¬ Leaves S 1 a := by
  obtain ⟨a, ha, least⟩ := wellFounded_lt.has_min {a : Points κ | Leaves S 0 a} has
  refine ⟨a,ha,?_⟩
  intro doubled
  obtain ⟨q,qa⟩ := not_first_point S ha
  obtain ⟨x,_,xa,hx⟩ := lower_with_terminal S qa doubled
  exact least x hx xa

/-- In particular a model cannot certify two leaves if every such start
can prolong its terminal pair at the same head. -/
theorem no_uniform_prolongation
    (prolong : ∀ a, Leaves S 0 a → Leaves S 1 a) :
    ¬ ∃ a, Leaves S 0 a := by
  intro w
  obtain ⟨a,ha,h⟩ := exists_isolated_head S w
  exact h (prolong a ha)

/-- The actual two-leaf tape has the required two consecutive triples. -/
theorem leaves_of_cert {θ : ℕ → Points κ} (cert : CleanRows.Cert S twoLeaf θ) :
    Leaves S 0 (θ 3) := by
  have A : S.Act [θ 3, θ 4, θ 5] 1 :=
    (cert.rows ([0,1,2,3,4,5],3) (by simp [twoLeaf, base])).2 3 4 5 rfl
  have B : S.Act [θ 3, θ 5, θ 6] 1 :=
    (cert.rows ([0,1,2,3,5,6],3) (by simp [twoLeaf, base])).2 3 5 6 rfl
  have m (i j : ℕ) (ij : i < j) (hj : j ≤ 6) :
      θ i < θ j := cert.mono i j ij (by simpa [twoLeaf, base] using hj)
  refine ⟨θ 4, θ 5, m 3 4 (by decide) (by decide), m 4 5 (by decide) (by decide),
    A, [θ 6], rfl, by simp, ?_⟩
  intro z hz
  have e : z = θ 6 := by simpa using hz
  subst z
  exact ⟨m 5 6 (by decide) (by decide), B⟩

theorem no_cert_of_uniform_prolongation
    (prolong : ∀ a, Leaves S 0 a → Leaves S 1 a) (θ : ℕ → Points κ) :
    ¬ CleanRows.Cert S twoLeaf θ :=
  fun c => no_uniform_prolongation S prolong ⟨θ 3, leaves_of_cert S c⟩

/-- In the canonical recursion an isolated terminal top is the immediate
successor of its middle. A later top would force an earlier one by top-down. -/
theorem canonical_terminal_immediate {a b c d : Points κ}
    (iso : ¬ Leaves RecursiveTriples.system 1 a)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (first : RecursiveTriples.T a b c)
    (last : RecursiveTriples.T a c d) : d.val = c.val + 1 := by
  have le : c.val + 1 ≤ d.val := add_one_le_iff.mpr cd
  by_contra ne
  have lt := lt_of_le_of_ne le (Ne.symm ne)
  let t : Points κ := ⟨c.val+1,lt.trans d.prop⟩
  have ct : c < t := by
    change c.val < c.val + 1
    exact lt_add_one c.val
  have td : t < d := lt
  have mid := RecursiveTriples.top_down last ct td
  apply iso
  refine ⟨b,c,ab,bc,(RecursiveTriples.act_triple a b c).2 first,[t,d],rfl,?_⟩
  refine ⟨by simpa using td,?_⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with h | h
  · subst z
    exact ⟨ct,(RecursiveTriples.act_triple a c t).2 mid⟩
  · subst z
    exact ⟨cd,(RecursiveTriples.act_triple a c d).2 last⟩

end LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops.lower_with_terminal
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops.ordinal_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops.exists_isolated_head
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops.no_cert_of_uniform_prolongation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestTerminalTops.canonical_terminal_immediate
