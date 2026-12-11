import LogicUnity.Lanes.AstraC4.TernaryPlaneAction
import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree

/-! A regular two-dimensional quotient gives a three-difference bound. -/

namespace LogicUnity.Lanes.AstraC4
open Module DifferenceSpace

noncomputable section

/-- If the two binaries and ternary zero share the same kernel and each
is regular on the quotient plane, three binary differences kill every word. -/
theorem LinearRadix.three_differences_zero_of_common_kernel
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {F T A B C : Module.End ℝ V} (rel : LinearRadix F T A B C)
    (rf : finrank ℝ F.range = 2) (tk : T.ker = F.ker) (ak : A.ker = F.ker)
    (df : Disjoint F.range F.ker) (dt : Disjoint T.range F.ker) (da : Disjoint A.range F.ker)
    (w : List Bool) (hw : 3 ≤ w.count true) : word F (T - F) w = 0 := by
  let K := F.ker
  have tK_zero (x : V) (hx : x ∈ K) : T x = 0 :=
    LinearMap.mem_ker.mp (by rw [tk]; exact hx)
  have fK : K ≤ K.comap F := by
    intro x hx
    change F x ∈ K
    rw [show F x = 0 from hx]
    exact K.zero_mem
  have tK : K ≤ K.comap T := by
    intro x hx
    change T x ∈ K
    rw [tK_zero x hx]
    exact K.zero_mem
  have aK : K ≤ K.comap A := by
    intro x hx
    have hz : x ∈ A.ker := by rw [ak]; exact hx
    change A x ∈ K
    rw [LinearMap.mem_ker.mp hz]
    exact K.zero_mem
  have bK : K ≤ K.comap B := by
    intro x hx
    change F (B x) = 0
    rw [show F (B x) = A (T x) from LinearMap.congr_fun rel.f1 x,
      tK_zero x hx, map_zero]
  have cK : K ≤ K.comap C := by
    intro x hx
    change F (C x) = 0
    rw [show F (C x) = B (F x) from LinearMap.congr_fun rel.f2 x, LinearMap.mem_ker.mp hx, map_zero]
  let f := K.mapQ K F fK
  let t := K.mapQ K T tK
  let a := K.mapQ K A aK
  let b := K.mapQ K B bK
  let c := K.mapQ K C cK
  have transfer {P Q R S : Module.End ℝ V} (pK : K ≤ K.comap P) (qK : K ≤ K.comap Q)
      (rK : K ≤ K.comap R) (sK : K ≤ K.comap S) (h : P * Q = R * S) :
      K.mapQ K P pK * K.mapQ K Q qK = K.mapQ K R rK * K.mapQ K S sK := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    exact congrArg K.mkQ (LinearMap.congr_fun h x)
  have qrel : LinearRadix f t a b c :=
    ⟨transfer fK aK aK fK rel.f0, transfer fK bK aK tK rel.f1,
      transfer fK cK bK fK rel.f2, transfer tK aK bK tK rel.t0,
      transfer tK bK cK fK rel.t1, transfer tK cK cK tK rel.t2⟩
  have unitQ (M : Module.End ℝ V) (inv : K ≤ K.comap M) (ker : M.ker = K)
      (disj : Disjoint M.range K) : IsUnit (K.mapQ K M inv) := by
    apply (Module.End.isUnit_iff _).mpr
    have inj : Function.Injective (K.mapQ K M inv) := by
      apply LinearMap.ker_eq_bot.mp
      refine eq_bot_iff.mpr ?_
      intro y hy
      obtain ⟨x, rfl⟩ := K.mkQ_surjective y
      have zero : K.mkQ (M x) = 0 := LinearMap.mem_ker.mp hy
      have mem : M x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp zero
      have mx := Submodule.disjoint_def.mp disj (M x) (LinearMap.mem_range_self _ _) mem
      have xKer : x ∈ K := by rw [← ker]; exact LinearMap.mem_ker.mpr mx
      exact (Submodule.mem_bot ℝ).mpr ((Submodule.Quotient.mk_eq_zero K).mpr xKer)
    exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  have dim : finrank ℝ (V ⧸ K) = 2 := F.quotKerEquivRange.finrank_eq.trans rf
  have quotientZero := qrel.two_differences_zero_dim_two dim
    (unitQ F fK rfl df) (unitQ T tK tk dt) (unitQ A aK ak da)
  have enters (x : V) (u : List Bool) (hu : 2 ≤ u.count true) : word F (T-F) u x ∈ K := by
    have q := word_intertwines F (T-F) f (t-f) K.mkQ (fun _ => rfl)
      (fun v => by
        rw [LinearMap.sub_apply, map_sub]
        rfl) u x
    rw [quotientZero u hu, LinearMap.zero_apply] at q
    exact (Submodule.Quotient.mk_eq_zero K).mp q
  have kills (x : V) (hx : x ∈ K) (u : List Bool) (hu : 1 ≤ u.count true) :
      word F (T-F) u x = 0 := by
    have every (v : List Bool) (hv : v ≠ []) : word F (T-F) v x = 0 := by
      induction v with
      | nil => exact (hv rfl).elim
      | cons d v ih =>
        rw [word_cons, Module.End.mul_apply]
        by_cases hn : v = []
        · subst v
          have zF : F x = 0 := hx
          have zT : T x = 0 := tK_zero x hx
          cases d <;> simp [zF, zT]
        · rw [ih hn, map_zero]
    exact every u (by intro he; simp [he] at hu)
  apply LinearMap.ext
  intro x
  exact word_mem_then_zero F (T-F) x K 2 1 (enters x) kills w hw

end
end LogicUnity.Lanes.AstraC4
