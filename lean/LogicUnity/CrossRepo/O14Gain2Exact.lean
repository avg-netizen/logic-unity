import LogicUnity.CrossRepo.O14Gain2Send

/-! Exact positive diagonals and K-prime. The initial band is Ω, not
its next epsilon; the Howard step is the first *successor* band. -/
namespace LogicUnity.CrossRepo.O14Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2 O13Gain2
open O12Gain2 (run jump first zeroExact nodeEq)
open O11Gain2 (pre dyCof seqStrict Branch)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open Gain2KPrimeLower (child)
open scoped Ordinal
variable {a x t i : O}

theorem least (h : x < a) (d : Reflect a t) : psi t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ Reflect b t} from ⟨h,d⟩)

private theorem gather {α : Type*} [Nonempty α] {f : α → O} (h : ∀ n, Reflect a (f n))
    (co : ∀ z < t, ∃ n, z < f n) : Reflect a t := by
  rw [Reflect]; refine ⟨(h (Classical.arbitrary α)).e,?_⟩
  intro z l c y u; obtain ⟨n,b⟩ := co z l
  obtain ⟨w,k,m,d⟩ := (h n).sub b c u; exact ⟨w,k,m,d⟩

/-- Successor sends really close at their full lower price. -/
theorem successor (y x : S) (j : O) (l : 1+j ≤ ht y+1) :
    Reflect (ht (run (send .z (.s y)) x)) (band (ω^j)) := by
  have c {w n} (d : Strong w (train .z y n)) :=
    (runRank d).2 (zero_le.trans_lt (grows _ x)) (closed .z y x n)
  induction j using Ordinal.limitRecOn with
  | zero =>
    have h (n : ℕ) : Strong ((fun t => O13Gain2.bill t t)^[n] (band 0)) (train .z y n) := by
      induction n with
      | zero => exact start
      | succ n ih => rw [train,Function.iterate_succ_apply',Function.iterate_succ_apply']; exact boost ih y
    rw [opow_zero,←zero_add (1:O)]
    exact gather (fun n => c (h (2^n))) (fun _ => tower 0)
  | add_one j =>
    rw [←add_assoc] at l
    have k : 1+j ≤ ht y := lt_add_one_iff.mp ((lt_add_one _).trans_le l)
    have d := trainBand y j start (fun h => sendRank j k h)
    rw [opow_add_one,←zero_add (ω^j*ω)]
    exact gather (fun n => c (d (2^n))) (fun _ => dyCof (bandNormal.comp
      ((isNormal_add_right 0).comp (isNormal_mul_right (opow_pos j omega0_pos)))))
  | limit j lj ih =>
    haveI : Nonempty (Set.Iio j) := ⟨⟨0,lj.pos⟩⟩
    apply gather (fun n : Set.Iio j => ih n n.2 ((add_le_add le_rfl n.2.le).trans l))
    intro z hz
    obtain ⟨b,h,m⟩ := pre (bandNormal.comp (isNormal_opow one_lt_omega0)) lj.pos hz
    exact ⟨⟨_,lj.add_one_lt h⟩,m _ (lt_add_one b)⟩

private theorem projectRun {u v : D} {x : S} (h : Branch x u v) : ht (run u x) ≤ ht (run v x) := by
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => unfold run; rw [copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => unfold run; rw [copy.eq_4]; exact ih

/-- At limit heights a supremum may not attain a single common reflecting
witness. The least-point inequality follows by closing below the supremum. -/
theorem sendLower (v x : S) (j : O) (l : 1+j ≤ ht v) :
    psi (band (ω^j)) (ht x) ≤ ht (run (send .z v) x) := by
  induction j using Ordinal.limitRecOn with
  | zero =>
    obtain ⟨y,_,b⟩ := extract (one_le_iff_pos.mp (by simpa using l)) D.z
    exact (least (grows _ x) (successor y x 0 (by simp))).trans (projectRun (b x))
  | add_one j =>
    rw [←add_assoc] at l
    obtain ⟨y,k,b⟩ := extract ((lt_add_one _).trans_le l) D.z
    exact (least (grows _ x) (successor y x (j+1) (by rw [←add_assoc]; exact add_le_add k le_rfl))).trans
      (projectRun (b x))
  | limit j lj ih =>
    let f (b : Set.Iio j) := psi (band (ω^b.val)) (ht x)
    have m {b c : Set.Iio j} (h : b ≤ c) : f b ≤ f c := by
      have r := psiSpec (band (ω^c.val)) (htSmall x)
      exact least r.1 (r.2.2.down (bandNormal.monotone (opow_le_opow_right omega0_pos h)))
    haveI : Nonempty (Set.Iio j) := ⟨⟨0,lj.pos⟩⟩
    have spec (b : Set.Iio j) := psiSpec (band (ω^b.val)) (htSmall x)
    have e : E (⨆ b, f b) := by
      refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le fun b => (spec b).2.2.e.le.trans (Ordinal.le_iSup f b)
    have supp {z} (d : Hull (⨆ b, f b) z) : ∃ b, Hull (f b) z := by
      induction d with
      | old h => obtain ⟨b,k⟩ := Ordinal.lt_iSup_iff.mp h; exact ⟨b,.old k⟩
      | top => exact ⟨⟨0,lj.pos⟩,.top⟩
      | new h => obtain ⟨b,k⟩ := Ordinal.lt_iSup_iff.mp h; exact ⟨b,.new k⟩
      | exp _ r => obtain ⟨b,k⟩ := r; exact ⟨b,.exp k⟩
      | add _ _ r s =>
        obtain ⟨b,k⟩ := r; obtain ⟨c,q⟩ := s
        exact ⟨max b c,.add (k.up (m (le_max_left ..))) (q.up (m (le_max_right ..)))⟩
    apply le_trans _ (Ordinal.iSup_le (f := f) fun b => ih b b.2 ((add_le_add le_rfl b.2.le).trans l))
    apply least ((spec ⟨0,lj.pos⟩).1.trans_le (Ordinal.le_iSup f ⟨0,lj.pos⟩))
    rw [Reflect]; refine ⟨e,?_⟩
    intro z hz d y hy
    obtain ⟨b,u,g⟩ := pre (bandNormal.comp (isNormal_opow one_lt_omega0)) lj.pos hz
    obtain ⟨c,k⟩ := supp d; obtain ⟨a,w⟩ := Ordinal.lt_iSup_iff.mp hy
    let n := max (⟨b+1,lj.add_one_lt u⟩ : Set.Iio j) (max c a)
    have h : b < n.val := (lt_add_one b).trans_le (le_max_left (⟨b+1,lj.add_one_lt u⟩ : Set.Iio j) _)
    obtain ⟨q,qy,qf,r⟩ := (spec n).2.2.sub (g _ h)
      (k.up (m ((le_max_left ..).trans (le_max_right ..))))
      (w.trans_le (m ((le_max_right ..).trans (le_max_right ..))))
    exact ⟨q,qy,qf.trans_le (Ordinal.le_iSup f n),r⟩

theorem howardStep (x : S) : psi (band 1) (ht x) = jump (ht x) := by
  have p := psiSpec (band 1) (htSmall x)
  rw [←zeroExact]
  have h := sendLower (.s .z) x 0 (by simp [ht])
  rw [opow_zero] at h
  refine le_antisymm h ?_
  let f := fun t => O13Gain2.bill t t
  have o : Ω < band 1 := (bandHigh 0).trans_lt (bandNormal.strictMono one_pos)
  have e := bandE 1
  have pulse (n : ℕ) : Paid 0 (f^[n] Ω) ∧ f^[n] Ω < band 1 ∧
      All 0 (f^[n] Ω) (train .z .z n) := by
    induction n with
    | zero => exact ⟨.top,o,origin⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',train,Function.iterate_succ_apply']
      exact ⟨.add ih.1 (.exp ih.1),plus e ih.2.1 (pow e ih.2.1),O13Gain2.self ih.1 ih.2.2⟩
  rw [Φ,head,addNode,send,copy.eq_3,ht]
  apply Ordinal.iSup_le; intro n
  have k : kBill < band 1 := plus e o (pow e (plus e o (pow e (plus e o (pow e o)))))
  have d := pulse (2^n)
  exact runCap d.2.2 p.2.1 (ep p.2.2.e) (p.2.2.down
    (plus e k (pow e (plus e o (pow e d.2.1)))).le) x p.1

theorem howard : psi (band 1) 0 = howardThreshold :=
  (howardStep .z).trans ((zeroExact .z).symm.trans first)

theorem beforeHoward : psi (band 0) 0 < howardThreshold := by
  have h := psiSpec (band 1) (omega_pos 1)
  obtain ⟨b,k,l,r⟩ := h.2.2.sub (bandNormal.strictMono one_pos) (.new h.1) h.1
  exact ((least k r).trans_lt l).trans_eq howard

theorem phiExact (x y : S) (h : 0 < ht y) (k : ht y ≤ ht x) :
    ht (Φ x y) = psi (band (ω^(ω^ht y))) (ht x) := by
  have p := psiSpec (band (ω^(ω^ht y))) (htSmall x)
  have l : ht (addNode .z y) = ω^ht y := by rw [nodeEq,ht,zero_add]
  apply le_antisymm
  · apply sendSafe (addNode .z y) p.2.1 _ _ x p.1
    · rw [l]; exact pow p.2.2.e (pow p.2.2.e (k.trans_lt p.1))
    · rw [l]; exact p.2.2
  · apply sendLower (addNode .z y); rw [l,add_omega0_opow (one_lt_opow.mpr ⟨one_lt_omega0,h.ne'⟩)]

theorem seqExact (n : ℕ) : ht (O10Gain2.seq (n+2)) =
    psi (band (ht (O10Gain2.seq (n+1)))) (ht (O10Gain2.seq (n+1))) := by
  let x := O10Gain2.seq (n+1)
  have e : E (ht x) := phiE ..
  have h := phiExact x x (ep e) le_rfl
  rw [e,e] at h; exact h

theorem secondExact : r (child 2) = psi (band howardThreshold) howardThreshold := by
  rw [childEq 1,seqExact 0,first]

theorem rootReflect : Reflect (r KPRoot) (band Ω) := by
  have e : E (r KPRoot) := by
    rw [rootEq]; refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le; intro n
    have h : E (ht (O10Gain2.seq (n+1))) := phiE ..
    exact ((opow_le_opow_right omega0_pos (seqStrict.monotone (Nat.le_succ n))).trans_eq h).trans
      (Ordinal.le_iSup _ (n+1))
  rw [Reflect]; refine ⟨e,?_⟩
  intro z _ d x l
  obtain ⟨i,b,k⟩ := boundedHull e (sandwich.2.2.1.trans_lt sandwich.2.2.2) d
  have m := max_lt b l; rw [rootEq] at m
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp m
  have w := h.trans (seqStrict (Nat.lt_succ_self n))
  have s := (psiSpec (band (ht (O10Gain2.seq (n+1)))) (htSmall (O10Gain2.seq (n+1)))).2.2
  rw [←seqExact] at s
  refine ⟨_,((le_max_right ..).trans_lt w).trans (seqStrict (Nat.lt_succ_self _)),?_,
    s.down (k.le.trans (bandNormal.monotone ((le_max_left ..).trans w.le)))⟩
  rw [rootEq]; exact (seqStrict (Nat.lt_succ_self _)).trans_le (Ordinal.le_iSup _ (n+3))

theorem rootExact : r KPRoot = psi (band Ω) 0 :=
  le_antisymm sandwich.2.2.1 (least (ep rootReflect.e) rootReflect)

theorem gainLower : psi (band Ω) 0 ≤ BOCutSeries.gain 2 := rootExact ▸ sandwich.2.1

#print axioms least
#print axioms successor
#print axioms sendLower
#print axioms howardStep
#print axioms howard
#print axioms beforeHoward
#print axioms phiExact
#print axioms seqExact
#print axioms secondExact
#print axioms rootReflect
#print axioms rootExact
#print axioms gainLower
end LogicUnity.CrossRepo.O14Gain2
