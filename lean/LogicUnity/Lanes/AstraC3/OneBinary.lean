import LogicUnity.Lanes.AstraC3.ExactBinary
import LogicUnity.Lanes.AstraC3.PadCenter
import LogicUnity.Lanes.AstraC3.RankRanges
import LogicUnity.Lanes.AstraC3.Residual

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private def reverseDigit : Sym → Sym
  | .f => .t | .t => .f | .d0 => .d2 | .d2 => .d0 | s => s

private def viewed (I : MatrixInterp 4) (rev : Bool) (s : Sym) :=
  leading I (if rev then reverseDigit s else s)

private theorem view_rel (I : MatrixInterp 4) (rel : ExactLeading I) (rev : Bool) :
    let G := viewed I rev
    RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2) := by
  cases rev
  · exact rel
  · exact ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩

private theorem original_inv (I : MatrixInterp 4) (rev : Bool) {U : Submodule ℝ V4}
    (orig : let G := viewed I rev; allInv (G .f) (G .t) (G .d0) (G .d1) (G .d2) U) :
    let G := leading I; allInv (G .f) (G .t) (G .d0) (G .d1) (G .d2) U := by
  cases rev
  · exact orig
  · obtain ⟨t,f,c,b,a⟩ := orig
    exact ⟨f,t,a,b,c⟩

private theorem using_range (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (rel : ExactLeading I) {U : Submodule ℝ V4}
    (reg : let G := leading I; allInv (G .f) (G .t) (G .d0) (G .d1) (G .d2) U)
    (k h D : ℕ) (allow : List (Fin 3) → Bool) (dim : Module.finrank ℝ U ≤ D+1)
    (inc : ∀ c : List (Fin 3), c.length = h → allow c = true → ∀ v : V4, linearWord I (c.map tritSym) *ᵥ v ∈ U) :
    PadModel I k h D allow := by
  obtain ⟨f,t,a,b,c⟩ := reg
  have eq : (componentDigit I .f).trace = (leading I .f).trace := by
    simp [componentDigit,componentPart,Matrix.trace,Matrix.diag,returns_refl]
  exact model_from_range I _ _ _ _ _ f.1 t.1
    (regular_witness rel U f.1 t.1 a.1 b.1 c.1 f.2 t.2 a.2 (eq ▸ (compressed_f_trace_pos I h00).ne')) dim inc

private theorem view_into (I : MatrixInterp 4) (rev : Bool) (rel : ExactLeading I)
    (hf : (viewed I rev .f).det ≠ 0) (c : List (Fin 3)) (v : V4) :
    linearWord I (c.map tritSym) *ᵥ v ∈ filtration (viewed I rev .d0) c.length := by
  induction c with
  | nil => exact Submodule.mem_top
  | cons i c ih =>
    obtain ⟨_,_,_,_,_,b,cc⟩ := ternary_filtration (view_rel I rel rev) hf c.length
    simp only [List.map_cons,List.length_cons]
    have step (s : Sym) : linearWord I (s :: c.map tritSym) =
        leading I s * linearWord I (c.map tritSym) := by
      rw [show s::c.map tritSym = [s]++c.map tritSym from rfl,linearWord_append]
      simp [linearWord,leading,MatrixInterp.eval]
    rw [step,← Matrix.mulVec_mulVec]
    cases rev <;> fin_cases i
    · exact ⟨_,ih,rfl⟩
    · exact b _ ih
    · exact cc _ ih
    · exact cc _ ih
    · exact b _ ih
    · exact ⟨_,ih,rfl⟩

private theorem trits_three (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (rel : ExactLeading I) (rev : Bool)
    (hf : (viewed I rev .f).det ≠ 0) (a3 : (viewed I rev .d0).rank = 3)
    (b3 : (viewed I rev .d1).rank = 3) (c3 : (viewed I rev .d2).rank = 3) :
    ∀ r, ¬ I.StrictlyOrients r := by
  let G := viewed I rev
  let A := G .d0
  let K := filtration A
  have eq := view_rel I rel rev
  obtain ⟨_,_,t1⟩ := equal_trit_images eq hf a3 b3 c3
  have k1 : K 1 = blockImage A := by change Submodule.map A.mulVecLin ⊤ = _;simp
  have dec (n : ℕ) : K (n+1) ≤ K n := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ternary_filtration eq hf n).2.2.1 _ hv
  have desc : Antitone K := antitone_nat_of_succ_le dec
  have drop (n : ℕ) (hn : K (n+1) ≠ K n) := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (dec n) hn)
  have dim1 : Module.finrank ℝ (K 1) = 3 := k1 ▸ a3
  have nonzero : 0 < Module.finrank ℝ (K 4) := by
    let c : List (Fin 3) := List.replicate 4 0
    let v : V4 := Pi.single 0 1
    let w := linearWord I (c.map tritSym) *ᵥ v
    have mem : w ∈ K 4 := view_into I rev rel hf c v
    have hp : 1 ≤ w 0 := by simpa [w,v,linearWord,Matrix.mulVec,dotProduct,Pi.single_apply] using I.eval_first h00 (c.map tritSym)
    have hn : w ≠ 0 := fun z => by rw [z] at hp;norm_num at hp
    haveI : Nontrivial (K 4) := ⟨⟨⟨w,mem⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  have model (k h D : ℕ) (hp : 1 ≤ h) (st : K (h+1) = K h)
      (bound : Module.finrank ℝ (K h) ≤ D+1) : PadModel I k h D := by
    obtain ⟨f,t,a,b,c,_,_⟩ := ternary_filtration eq hf h
    have into : K h ≤ blockImage A := k1 ▸ desc hp
    have reg := allInv_of_three eq ⟨f,regular_injects hf _⟩ ⟨t,fun v hv => t1.2 v (into hv)⟩ ⟨a,inj_on_stable a st⟩ b c
    apply using_range I h00 rel (original_inv I rev reg) _ _ _ _ bound
    intro c hc _ v
    rw [← hc]
    exact view_into I rev rel hf c v
  by_cases h1 : K 2 = K 1
  · exact no_strict_pad1 I hw h00 (model 3 1 2 (by decide) h1 (by omega))
  have d2 : Module.finrank ℝ (K 2) < Module.finrank ℝ (K 1) := drop 1 h1
  by_cases h2 : K 3 = K 2
  · exact no_strict_pad2 I hw h00 (model 2 2 1 (by decide) h2 (by omega))
  have d3 : Module.finrank ℝ (K 3) < Module.finrank ℝ (K 2) := drop 2 h2
  have h3 : K 4 = K 3 := by
    by_contra hn
    have d4 : Module.finrank ℝ (K 4) < Module.finrank ℝ (K 3) := drop 3 hn
    omega
  exact no_strict_pad3 I hw h00 (model 3 3 0 (by decide) h3 (by omega))

private theorem orientation_contradiction (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (rel : ExactLeading I) (rev : Bool) (hf : (viewed I rev .f).det ≠ 0)
    {r} (hs : I.StrictlyOrients r) : False := by
  let G := viewed I rev
  have eq := view_rel I rel rev
  have b0 : (G .d1).det = 0 := by
    by_contra h
    have hb : (leading I .d1).det ≠ 0 := by cases rev <;> exact h
    have orig : (leading I .f).det ≠ 0 := by
      cases rev
      · exact hf
      · have e := congrArg Matrix.det rel.t1
        rw [Matrix.det_mul,Matrix.det_mul] at e
        exact fun z => (mul_ne_zero (show (leading I .t).det ≠ 0 from hf) hb) (by rw [e,z,mul_zero])
    exact no_strict_of_regular I h00 hw orig hb r hs
  have c0 : (G .d2).det = 0 := (radix_determinants eq hf).1.trans b0
  have rk {s : Sym} (hd : IsDigit s) (z : (G s).det = 0) : (G s).rank = 3 := by
    apply rank_three_of_singular z
    apply strict_rank_ge_three I hw h00 hs
    cases rev <;> cases s <;> first | trivial | exact hd
  have rb := rk (s:=.d1) trivial b0
  have rc := rk (s:=.d2) trivial c0
  by_cases a0 : (G .d0).det = 0
  · exact trits_three I h00 hw rel rev hf (rk trivial a0) rb rc r hs
  · have e := congrArg Matrix.det eq.f1
    rw [Matrix.det_mul,Matrix.det_mul,b0,mul_zero] at e
    have t0 := (mul_eq_zero.mp e.symm).resolve_left a0
    have reg := aligned_trit_image eq hf a0 (rk trivial t0) rb rc
    apply no_strict_center_pad I hw h00 _ r hs
    apply using_range I h00 rel (original_inv I rev reg) _ _ _ _
    · exact rb.le
    · intro c _ hc v
      have hz : c = [1] := beq_iff_eq.mp hc
      subst c
      have middle : G .d1 = leading I .d1 := by cases rev <;> rfl
      change linearWord I [.d1] *ᵥ v ∈ blockImage (G .d1)
      rw [middle]
      exact ⟨v,by simp [linearWord,leading,MatrixInterp.eval]⟩

/-- On exact original leading digits any one regular binary digit suffices. -/
theorem no_strict_of_exact_one_binary (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (rel : ExactLeading I)
    (reg : (leading I .f).det ≠ 0 ∨ (leading I .t).det ≠ 0) : ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  rcases reg with hf | ht
  · exact orientation_contradiction I h00 hw rel false hf hs
  · exact orientation_contradiction I h00 hw rel true ht hs

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_exact_one_binary
