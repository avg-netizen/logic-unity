import LogicUnity.CrossRepo.ReflectionConverse
import Mathlib.SetTheory.Ordinal.Family

/-! A lower bound on the carrier of any well-ordered two-leaf certificate.
Reflection of a finite stack of tops preserves the whole smaller stack.
Two leaves force arbitrarily long stacks at cofinally many earlier heads. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight

open Ordinal Order
open LogicUnity.TrackA.Raw
open ReflectionCertificates.Converse

variable {κ : Ordinal.{0}}
abbrev Points (κ : Ordinal.{0}) := ↥(Set.Iio κ)
variable (S : CleanRows.Sys (Points κ))

/-- Every interval ending at a, measured from any smaller point, contains length g. -/
def Gap (a g : Ordinal.{0}) : Prop := ∀ b, b < a → b + g ≤ a

theorem gap_mul_omega {a g : Ordinal.{0}}
    (h : ∀ b, b < a → ∃ x, b < x ∧ x < a ∧ Gap x g) : Gap a (g * ω) := by
  intro b ba
  have step (n : ℕ) : b + g * (n : Ordinal) < a := by
    induction n with
    | zero => simpa using ba
    | succ n ih =>
      obtain ⟨x, bx, xa, gx⟩ := h _ ih
      rw [Nat.cast_succ, mul_add_one, ← add_assoc]
      exact (gx _ bx).trans_lt xa
  rw [← iSup_natCast, Ordinal.mul_iSup, Ordinal.add_iSup]
  exact Ordinal.iSup_le (fun n => (step n).le)

theorem fact_gap {a b c : (Points κ)} (ab : a < b) (bc : b < c)
    (f : S.Act [a,b,c] 1) : Gap a.val ω := by
  rw [← one_mul ω]
  apply gap_mul_omega
  intro y ya
  let Y : (Points κ) := ⟨y, ya.trans a.prop⟩
  obtain ⟨x, yx, xa⟩ := fact_head_room S (xs := [a,b]) f (a := a) (b := b) rfl rfl
    ab bc (y := Y) (by simp; exact ⟨ya, ya.trans ab⟩)
  exact ⟨x.val, yx, xa, fun w wx => (add_one_le_iff.mpr wx)⟩

/-- Ordered distinct tops of facts at the same first pair. -/
def Stack (a b : (Points κ)) (ts : List (Points κ)) : Prop :=
  ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, b < t ∧ S.Act [a,b,t] 1

theorem reflect_stack {a b top : (Points κ)} (ab : a < b) {ts : List (Points κ)}
    (s : Stack S a b (ts ++ [top])) {q : (Points κ)} (qa : q < a) :
    ∃ x, q < x ∧ x < a ∧ ∃ zs : List (Points κ), zs.length = ts.length ∧ Stack S x a zs := by
  classical
  let F : Finset (Points κ) := insert q (insert a (insert b ts.toFinset))
  have bt := (s.2 top (by simp)).1
  have hts : ∀ t ∈ ts, t < top := fun t ht =>
    (List.pairwise_append.mp s.1).2.2 t ht top (by simp)
  have f : S.Act ([a,b] ++ [top]) 1 := (s.2 top (by simp)).2
  obtain ⟨h, hm, fix, pin, act⟩ := S.reflect [a,b] top 1 f F (by
    intro x hx
    simp only [F, Finset.mem_insert, List.mem_toFinset] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact qa.trans (ab.trans bt)
    · exact ab.trans bt
    · exact bt
    · exact hts _ hx)
  have pq : h q = q := fix _ (by simp [F]) (by simp; exact ⟨qa, qa.trans ab⟩)
  have pb : h b = a := pin 0 a b rfl rfl (by simp [F])
  have left : q < h a := by simpa [pq] using hm q (by simp [F]) a (by simp [F]) qa
  have right : h a < a := by simpa [pb] using hm a (by simp [F]) b (by simp [F]) ab
  refine ⟨h a, left, right, ts.map h, by simp, List.pairwise_map.mpr ?_, ?_⟩
  · apply (List.pairwise_append.mp s.1).1.imp_of_mem
    intro x y hx hy xy
    exact hm x (by simp [F, hx]) y (by simp [F, hy]) xy
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    obtain ⟨bh, tf⟩ := s.2 t (by simp [ht])
    refine ⟨?_, ?_⟩
    · simpa [pb] using hm b (by simp [F]) t (by simp [F, ht]) bh
    · have im := act _ _ tf (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [F, ht])
      simpa [pb] using im

/-- A stack of n+1 tops forces an interval of length ω^(n+1) below its head. -/
theorem stack_gap {a b : (Points κ)} (ab : a < b) {n : ℕ} (ts : List (Points κ))
    (len : ts.length = n + 1) (s : Stack S a b ts) :
    Gap a.val (ω ^ ((n : Ordinal) + 1)) := by
  induction n generalizing a b ts with
  | zero =>
    have hn : ts ≠ [] := by intro e; simp [e] at len
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ts hn
    simpa using fact_gap S ab (s.2 t ht).1 (s.2 t ht).2
  | succ n ih =>
    have hn : ts ≠ [] := by intro e; simp [e] at len
    let top := ts.getLast hn
    let prev := ts.dropLast
    have e : prev ++ [top] = ts := List.dropLast_concat_getLast hn
    have ls : prev.length = n + 1 := by simp [prev, len]
    rw [Nat.cast_succ, opow_add_one]
    apply gap_mul_omega
    intro q qa
    let Q : (Points κ) := ⟨q, qa.trans a.prop⟩
    have st : Stack S a b (prev ++ [top]) := by rw [e]; exact s
    obtain ⟨x, qx, xa, zs, lz, sz⟩ := reflect_stack S ab st (q := Q) qa
    exact ⟨x.val, qx, xa, ih xa zs (lz.trans ls) sz⟩

/-- If one lower pair has cofinal tops, it has finite stacks of all sizes. -/
theorem stack_of_cofinal {a b c : (Points κ)}
    (cof : ∀ z : (Points κ), z < c → ∃ t, z < t ∧ t < c ∧ S.Act [a,b,t] 1)
    (bc : b < c) (n : ℕ) :
    ∃ ts : List (Points κ), ts.length = n ∧ Stack S a b ts ∧ ∀ t ∈ ts, t < c := by
  induction n with
  | zero => exact ⟨[], rfl, by simp [Stack], by simp⟩
  | succ n ih =>
    obtain ⟨ts, len, ⟨ord, fact⟩, below⟩ := ih
    classical
    let F : Finset (Points κ) := insert b ts.toFinset
    have hF : F.Nonempty := ⟨b, by simp [F]⟩
    let z := F.max' hF
    have zc : z < c := by
      have zm : z ∈ F := Finset.max'_mem F hF
      simp only [F, Finset.mem_insert, List.mem_toFinset] at zm
      rcases zm with e | e
      · simpa [e] using bc
      · exact below _ e
    obtain ⟨t, zt, tc, mat⟩ := cof z zc
    have leZ : ∀ w ∈ F, w ≤ z := fun w hw => Finset.le_max' F _ hw
    refine ⟨ts ++ [t], by simp [len], ⟨List.pairwise_append.mpr ⟨ord, by simp, ?_⟩, ?_⟩, ?_⟩
    · intro w hw v hv
      obtain rfl := List.mem_singleton.mp hv
      exact (leZ w (by simp [F, hw])).trans_lt zt
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact fact _ hw
      · obtain rfl := List.mem_singleton.mp hw
        exact ⟨(leZ b (by simp [F])).trans_lt zt, mat⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact below _ hw
      · obtain rfl := List.mem_singleton.mp hw
        exact tc

theorem gap_of_cofinal_tops {a b c : (Points κ)} (ab : a < b) (bc : b < c)
    (cof : ∀ z : (Points κ), z < c → ∃ t, z < t ∧ t < c ∧ S.Act [a,b,t] 1) :
    Gap a.val (ω ^ (ω : Ordinal)) := by
  intro u ua
  letI : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0, omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0, Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n, en⟩ := lt_omega0.mp i.prop
  obtain ⟨ts, len, s, _⟩ := stack_of_cofinal S cof bc (n+1)
  have h := stack_gap S ab ts len s u ua
  apply le_trans _ h
  gcongr
  · exact omega0_pos
  · rw [en]
    exact le_self_add

/-- The first main fact makes the top of a smaller fact cofinal below its head,
while fixing both smaller endpoints. -/
theorem clone_top {a b c x y : (Points κ)}
    (ab : a < b) (bc : b < c) (ya : y < a)
    (main : S.Act [a,b,c] 1) (small : S.Act [x,y,a] 1) (xy : x < y) :
    ∀ z : (Points κ), z < a → ∃ t, z < t ∧ t < a ∧ S.Act [x,y,t] 1 := by
  classical
  intro z za
  let F : Finset (Points κ) := {x,y,z,a,b}
  obtain ⟨h, hm, fix, pin, preserve⟩ := S.reflect [a,b] c 1 main F (by
    intro w hw
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact xy.trans (ya.trans (ab.trans bc))
    · exact ya.trans (ab.trans bc)
    · exact za.trans (ab.trans bc)
    · exact ab.trans bc
    · exact bc)
  have keep (w : (Points κ)) (wf : w ∈ F) (wa : w < a) : h w = w :=
    fix w wf (by simp; exact ⟨wa, wa.trans ab⟩)
  have hb : h b = a := pin 0 a b rfl rfl (by simp [F])
  refine ⟨h a, ?_, ?_, ?_⟩
  · simpa [keep z (by simp [F]) za] using hm z (by simp [F]) a (by simp [F]) za
  · simpa [hb] using hm a (by simp [F]) b (by simp [F]) ab
  · have him := preserve _ _ small (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> simp [F])
    simpa [keep x (by simp [F]) (xy.trans ya), keep y (by simp [F]) ya] using him

/-- A two-leaf certificate requires the head to have a whole ω^(ω+1) of space
above each lower point. This is a carrier bound, not the raw tree's rank. -/
theorem twoLeaf_gap {θ : ℕ → (Points κ)} (cert : CleanRows.Cert S twoLeaf θ) :
    Gap (θ 3).val (ω ^ ((ω : Ordinal) + 1)) := by
  classical
  have A : S.Act [θ 3, θ 4, θ 5] 1 :=
    (cert.rows ([0,1,2,3,4,5],3) (by simp [twoLeaf, base])).2 3 4 5 rfl
  have B : S.Act [θ 3, θ 5, θ 6] 1 :=
    (cert.rows ([0,1,2,3,5,6],3) (by simp [twoLeaf, base])).2 3 5 6 rfl
  have m (i j : ℕ) (ij : i < j) (hj : j ≤ 6) := cert.mono i j ij (by simpa [twoLeaf, base] using hj)
  have u := m 3 4 (by decide) (by decide)
  have v := m 4 5 (by decide) (by decide)
  have w := m 5 6 (by decide) (by decide)
  rw [opow_add_one]
  apply gap_mul_omega
  intro q qa
  let Q : (Points κ) := ⟨q, qa.trans (θ 3).prop⟩
  let F : Finset (Points κ) := {Q, θ 3, θ 4, θ 5}
  obtain ⟨h, hm, fix, pin, preserve⟩ := S.reflect [θ 3, θ 5] (θ 6) 1 B F (by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact qa.trans (u.trans (v.trans w))
    · exact u.trans (v.trans w)
    · exact v.trans w
    · exact w)
  have Qfix : h Q = Q := fix Q (by simp [F]) (by simp; exact ⟨qa, qa.trans (u.trans v)⟩)
  have tfix : h (θ 5) = θ 3 := pin 0 (θ 3) (θ 5) rfl rfl (by simp [F])
  have left : Q < h (θ 3) := by
    simpa [Qfix] using hm Q (by simp [F]) (θ 3) (by simp [F]) qa
  have mid : h (θ 3) < h (θ 4) := hm _ (by simp [F]) _ (by simp [F]) u
  have right : h (θ 4) < θ 3 := by
    simpa [tfix] using hm _ (by simp [F]) _ (by simp [F]) v
  have sn : S.Act [h (θ 3),h (θ 4),θ 3] 1 := by
    have act := preserve _ _ A (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [F])
    simpa [tfix] using act
  refine ⟨(h (θ 3)).val, left, mid.trans right, gap_of_cofinal_tops S mid right ?_⟩
  exact clone_top S u v right A sn mid

theorem no_twoLeaf_below (small : κ ≤ ω ^ ((ω : Ordinal) + 1))
    (θ : ℕ → (Points κ)) : ¬ CleanRows.Cert S twoLeaf θ := by
  intro c
  have pos : 0 < (θ 3).val :=
    (show (0 : Ordinal) ≤ (θ 0).val from zero_le).trans_lt (c.mono 0 3 (by decide) (by decide))
  have gap := twoLeaf_gap S c 0 pos
  rw [zero_add] at gap
  exact (not_lt_of_ge (small.trans gap)) (θ 3).prop

end LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight.stack_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight.twoLeaf_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight.no_twoLeaf_below
