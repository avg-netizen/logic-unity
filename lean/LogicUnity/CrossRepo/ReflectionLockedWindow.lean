import LogicUnity.CrossRepo.ReflectionLockedBlockSum
import LogicUnity.CrossRepo.ReflectionLockedSingleton
import LogicUnity.CrossRepo.ReflectionSeparatedWindows

/-! A local window with arbitrary gaps, and an adjacent completion
pair when its active row is suitable. The sole active fact has its
actual step. Suitable and even windows use distinct seam placements. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

open SingleChain
open Separated

def _root_.LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.Window.first (w : Window) : ℕ := w.body.getD 0 0
def _root_.LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.Window.mid (w : Window) : ℕ := w.body.getD w.step 0
def _root_.LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.Window.leftPin (w : Window) : ℕ := w.body.getD (w.step-1) 0
def _root_.LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.Window.oddHigh (w : Window) : Prop :=
  w.points.length = 2*w.step+1 ∧ 2 ≤ w.step

instance (w : Window) : Decidable w.oddHigh := by
  unfold Window.oddHigh
  infer_instance

structure Packable (w : Window) : Prop where
  sorted : w.points.Pairwise (· < ·)
  step_pos : 0 < w.step
  fits : w.step < w.body.length
  arity : w.points.length ≤ 2*w.step+2
  adjacent : w.oddHigh → w.mid = w.leftPin+1

variable {w : Window}

theorem Packable.body_sorted (h : Packable w) : w.body.Pairwise (· < ·) :=
  (List.pairwise_append.mp h.sorted).1

theorem Packable.pin_inc (h : Packable w) {i j : ℕ} (ij : i < j)
    (jfit : j < w.body.length) : w.body.getD i 0 < w.body.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (ij.trans jfit),List.getD_eq_getElem _ _ jfit]
  exact List.pairwise_iff_getElem.mp h.body_sorted _ _ _ _ ij

theorem Packable.first_le_body (h : Packable w) {i : ℕ} (fit : i < w.body.length) :
    w.first ≤ w.body.getD i 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | ip
  · exact le_rfl
  · exact (h.pin_inc ip fit).le

theorem Packable.body_lt_top (h : Packable w) {i : ℕ} (fit : i < w.body.length) :
    w.body.getD i 0 < w.top := by
  rw [List.getD_eq_getElem _ _ fit]
  exact (List.pairwise_append.mp h.sorted).2.2 _ (List.getElem_mem fit) _ (by simp)

theorem Packable.first_lt_mid (h : Packable w) : w.first < w.mid := h.pin_inc h.step_pos h.fits

def stride (w : Window) : ℕ := w.top+1

/-- The first destination pin is one step past the last source
address in the locked case, and has a wide source-side gap in
the even-excess case where it also serves as a source pin. -/
def pivot (w : Window) : ℕ :=
  if w.oddHigh then (w.mid-1-w.first)*stride w+1 else (w.mid-w.first)*stride w

def localNumber (w : Window) (x : ℕ) : ℕ :=
  if x<w.mid then (x-w.first)*stride w else pivot w+(x-w.mid)

theorem localNumber_inc (_h : Packable w) {x y : ℕ} (xw : w.first ≤ x) (xy : x < y) :
    localNumber w x < localNumber w y := by
  have B : 0 < stride w := by simp [stride]
  unfold localNumber
  by_cases yl : y<w.mid
  · rw [if_pos (xy.trans yl),if_pos yl]
    exact Nat.mul_lt_mul_of_pos_right (by omega) B
  · rw [if_neg yl]
    by_cases xl : x<w.mid
    · rw [if_pos xl]
      unfold pivot
      split
      · have k : (x-w.first)*stride w ≤ (w.mid-1-w.first)*stride w :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have k : (x-w.first)*stride w < (w.mid-w.first)*stride w :=
          Nat.mul_lt_mul_of_pos_right (by omega) B
        omega
    · rw [if_neg xl]
      omega

private def lastPin (w : Window) : ℕ := w.body.length-w.step-1
private def inPin (w : Window) (i : ℕ) : ℕ :=
  pivot w+(w.body.getD (i+w.step) 0-w.mid)
private def outPin (w : Window) (i : ℕ) : ℕ := localNumber w (w.body.getD i 0)

private theorem pinFit (h : Packable w) {i : ℕ} (b : i ≤ lastPin w) :
    i+w.step < w.body.length := by have := h.fits; unfold lastPin at b; omega

private theorem inPin_chart (h : Packable w) {i : ℕ} (b : i ≤ lastPin w) :
    localNumber w (w.body.getD (i+w.step) 0) = inPin w i := by
  have le : w.mid ≤ w.body.getD (i+w.step) 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | ip
    · simp [Window.mid]
    · exact (h.pin_inc (by omega) (pinFit h b)).le
  unfold localNumber inPin
  rw [if_neg (not_lt.mpr le)]

private theorem inPin_inc (h : Packable w) {i j : ℕ} (ij : i < j) (jN : j ≤ lastPin w) :
    inPin w i < inPin w j := by
  rw [← inPin_chart h (ij.le.trans jN),← inPin_chart h jN]
  apply localNumber_inc h (h.first_le_body (pinFit h (ij.le.trans jN)))
  exact h.pin_inc (by omega) (pinFit h jN)

private theorem outPin_gap (h : Packable w) {i j : ℕ} (ij : i < j) (jN : j ≤ lastPin w) :
    outPin w i + stride w ≤ outPin w j := by
  have upper : j ≤ w.step := by
    have a := h.arity
    simp only [Window.points,List.length_append,List.length_singleton] at a
    unfold lastPin at jN
    omega
  have ji : j < w.body.length := by have := pinFit h jN; omega
  have ii : i < w.body.length := ij.trans ji
  have ilt : w.body.getD i 0 < w.mid := h.pin_inc (ij.trans_le upper) h.fits
  have low := h.first_le_body ii
  have inc := h.pin_inc ij ji
  have scaled : (w.body.getD i 0-w.first+1)*stride w ≤
      (w.body.getD j 0-w.first)*stride w :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,one_mul] at scaled
  unfold outPin
  rw [localNumber,if_pos ilt,localNumber]
  rcases eq_or_lt_of_le upper with rfl | lt
  · have even : ¬ w.oddHigh := by
      intro o
      have e := o.1
      simp only [Window.points,List.length_append,List.length_singleton] at e
      unfold lastPin at jN
      omega
    simpa [Window.mid,pivot,even] using scaled
  · have e : w.body.getD j 0 < w.mid := h.pin_inc lt h.fits
    rw [if_pos e]
    exact scaled

private def floor (w : Window) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun i => inPin w i ≤ t) (lastPin w)

private theorem floor_le (w : Window) (t : ℕ) : floor w t ≤ lastPin w :=
  Nat.findGreatest_le (P := fun i => inPin w i ≤ t) _

private theorem floor_monotone (w : Window) {x y : ℕ} (le : x ≤ y) :
    floor w x ≤ floor w y :=
  Nat.findGreatest_mono_left (fun _ hx => hx.trans le) _

private theorem inPin_zero (w : Window) : inPin w 0 = pivot w := by
  simp [inPin,Window.mid]

private theorem floor_lower {t : ℕ} (lo : pivot w ≤ t) : inPin w (floor w t) ≤ t :=
  Nat.findGreatest_spec (P := fun i => inPin w i ≤ t) (Nat.zero_le _)
    (by rwa [inPin_zero])

private theorem floor_exact (h : Packable w) {i : ℕ} (b : i ≤ lastPin w) :
    floor w (inPin w i) = i := by
  apply le_antisymm _ (Nat.le_findGreatest (P := fun j => inPin w j ≤ inPin w i) b le_rfl)
  by_contra! bad
  have lo : pivot w ≤ inPin w i := by simp [inPin]
  exact (not_lt_of_ge (floor_lower lo)) (inPin_inc h bad (floor_le _ _))

private def remap (w : Window) (B : ℕ) (x : Carrier) : Carrier :=
  match ofLex x with
  | .inl i => low i
  | .inr t => if t < pivot w then low (B+t)
             else high (outPin w (floor w t)+(t-inPin w (floor w t)))

private theorem remap_pin (h : Packable w) (B : ℕ) {i : ℕ} (b : i ≤ lastPin w) :
    remap w B (high (inPin w i)) = high (outPin w i) := by
  have non : ¬ inPin w i < pivot w := not_lt_of_ge (by simp [inPin])
  simp [remap,non,floor_exact h b]

private theorem remap_inc (h : Packable w) {F : Finset Carrier}
    (B : ℕ) (choose : ∀ j, low j ∈ F → j<B)
    {x y : Carrier} (hx : x∈F) (xy : x<y) (yTop : y<high (localNumber w w.top)) :
    remap w B x < remap w B y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact xy
    | inr j =>
      change low i < remap w B (high j)
      simp only [remap,ofLex_toLex]
      split
      · exact Sum.Lex.inl_lt_inl_iff.mpr ((choose _ hx).trans_le (Nat.le_add_right ..))
      · exact Sum.Lex.inl_lt_inr _ _
  | inr i =>
    cases y with
    | inl j => exact (Sum.Lex.not_inr_lt_inl xy).elim
    | inr j =>
      have ij := Sum.Lex.inr_lt_inr_iff.mp xy
      change remap w B (high i) < remap w B (high j)
      simp only [remap,ofLex_toLex]
      by_cases small : j < pivot w
      · rw [if_pos (ij.trans small),if_pos small]
        exact Sum.Lex.inl_lt_inl_iff.mpr (by omega)
      · rw [if_neg small]
        split
        · exact Sum.Lex.inl_lt_inr _ _
        · apply Sum.Lex.inr_lt_inr_iff.mpr
          let u := floor w i
          let v := floor w j
          rcases eq_or_lt_of_le (floor_monotone w ij.le) with eq | lt
          · rw [show floor w j = floor w i from eq.symm]
            have bound := floor_lower (w := w) (t := i) (by omega : pivot w ≤ i)
            omega
          · have gap : outPin w u+stride w ≤ outPin w v := outPin_gap h lt (floor_le _ _)
            have top := Sum.Lex.inr_lt_inr_iff.mp yTop
            have dtop : w.mid < w.top := h.body_lt_top h.fits
            have eqt : localNumber w w.top = pivot w+(w.top-w.mid) :=
              if_neg (not_lt_of_ge dtop.le)
            have lower : pivot w ≤ inPin w u := by simp [inPin]
            rw [eqt] at top
            have slack : i-inPin w u < stride w := by unfold stride; omega
            change outPin w u+(i-inPin w u) < outPin w v+(j-inPin w v)
            omega

private def lowValue (x : Carrier) : ℕ :=
  match ofLex x with
  | .inl i => i
  | .inr _ => 0

def localChart (w : Window) (x : ℕ) : Carrier := high (localNumber w x)

theorem localChart_inc (h : Packable w) {x y : ℕ} (hx : w.first ≤ x) (lt : x < y) :
    localChart w x < localChart w y :=
  Sum.Lex.inr_lt_inr_iff.mpr (localNumber_inc h hx lt)

noncomputable def localSystem (w : Window) (h : Packable w) :
    LockedSys (Ω := Carrier) where
  toSys := {
    Act := fun xs l => xs = w.points.map (localChart w) ∧ l = w.step
    reflect := by
      classical
      rintro xs top l ⟨eq,sl⟩ F below
      subst l
      have eq' : xs++[top] = w.body.map (localChart w)++[localChart w w.top] := by
        simpa [Window.points] using eq
      have topEq : top=localChart w w.top := by
        have last := congrArg List.getLast? eq'
        simpa using last
      subst top
      obtain rfl : xs=w.body.map (localChart w) := List.append_cancel_right eq'
      let B := F.sup lowValue + 1
      have above (j : ℕ) (jF : low j ∈ F) : j < B :=
        Nat.lt_succ_of_le (Finset.le_sup (f := lowValue) jF)
      refine ⟨remap w B,fun x hx y hy xy => remap_inc h B above hx xy (below y hy),?_,?_,?_⟩
      · intro x _ lt
        have headIn : localChart w w.first ∈ w.body.map (localChart w) := by
          refine List.mem_map.mpr ⟨_,?_ ,rfl⟩
          unfold Window.first
          rw [List.getD_eq_getElem _ _ (by have := h.fits; omega)]
          exact List.getElem_mem _
        have head0 : localChart w w.first = high 0 := by
          simp [localChart,localNumber,h.first_lt_mid]
        have lower := lt _ headIn
        rw [head0] at lower
        cases x with
        | inl _ => rfl
        | inr j => exact (Nat.not_lt_zero _ (Sum.Lex.inr_lt_inr_iff.mp lower)).elim
      · intro i a b ha hb _
        have atIndex {j : ℕ} {x : Carrier}
            (he : (w.body.map (localChart w))[j]? = some x) :
            j < w.body.length ∧ x = localChart w (w.body.getD j 0) := by
          have ij : j < w.body.length := by
            simpa using (List.getElem?_eq_some_iff.mp he).1
          refine ⟨ij,?_⟩
          rw [List.getD_eq_getElem _ _ ij]
          simpa only [List.getElem_map] using (List.getElem?_eq_some_iff.mp he).2.symm
        obtain ⟨_,av⟩ := atIndex ha
        obtain ⟨fit,bv⟩ := atIndex hb
        have enough : i ≤ lastPin w := by unfold lastPin; omega
        rw [av,bv,localChart,inPin_chart h enough]
        exact remap_pin h B enough
      · rintro other k ⟨rfl,rfl⟩ keep
        have topPresent : localChart w w.top ∈ F := keep _ (by simp [Window.points])
        exact (lt_irrefl _ (below _ topPresent)).elim
  }
  locked := by
    rintro xs l ⟨rfl,sl⟩ len l2 lo hi hlo hhi ⟨x,lx,xh⟩
    subst l
    have odd : w.oddHigh := ⟨by simpa using len,l2⟩
    have adj := h.adjacent odd
    have fitL : w.step-1<w.body.length := by have := h.fits; omega
    have fitR := h.fits
    have inL : w.step-1<w.points.length := by simp [Window.points]; omega
    have inR : w.step<w.points.length := by simp [Window.points]; omega
    have eL : localChart w w.leftPin = lo := by
      rw [List.getElem?_map,List.getElem?_eq_getElem inL] at hlo
      rw [Window.leftPin,List.getD_eq_getElem _ _ fitL]
      simpa only [Window.points,List.getElem_append_left fitL,Option.map_some,Option.some.injEq] using hlo
    have eR : localChart w w.mid = hi := by
      rw [List.getElem?_map,List.getElem?_eq_getElem inR] at hhi
      rw [Window.mid,List.getD_eq_getElem _ _ fitR]
      simpa only [Window.points,List.getElem_append_left fitR,Option.map_some,Option.some.injEq] using hhi
    have diff : localNumber w w.mid = localNumber w w.leftPin+1 := by
      rw [show localNumber w w.mid = pivot w by simp [localNumber],localNumber,
        if_pos (by omega : w.leftPin < w.mid)]
      simp [pivot,odd,adj]
    rw [← eL] at lx
    rw [← eR] at xh
    unfold localChart at lx xh
    rw [diff] at xh
    cases x with
    | inl _ => exact Sum.Lex.not_inr_lt_inl lx
    | inr j =>
      have low := Sum.Lex.inr_lt_inr_iff.mp lx
      have high := Sum.Lex.inr_lt_inr_iff.mp xh
      omega

theorem localFact (h : Packable w) :
    (localSystem w h).Act (w.points.map (localChart w)) w.step :=
  ⟨rfl,rfl⟩

theorem localPointer (h : Packable w) (x0 x1 x2 a b c : Carrier)
    (one : (localSystem w h).Act [x0,x1,x2] 1)
    (three : (localSystem w h).Act [x0,x1,x2,a,b,c] 3) :
    (localSystem w h).Act [a,b,c] 1 := by
  obtain ⟨_,e⟩ := one
  obtain ⟨_,f⟩ := three
  omega

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.localSystem
