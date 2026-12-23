import LogicUnity.CrossRepo.RealizeTapePointwiseSlide
import LogicUnity.CrossRepo.RealizeTapeRecognition
import LogicUnity.CrossRepo.RealizeTapePointwise
import LogicUnity.CrossRepo.RawStableCopy

namespace LogicUnity.CrossRepo.DotWitnessReverseThinBarrier

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction
open RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeTapePointwise RealizeFiniteOrbits
open RealizeTapeRecognition
open RealizeRowSolver (witness)

theorem no_short_triple {n m c p : ℕ} (M : m < n) (CB : c < 2^n)
    (BP : 2^n < p) (Bound : p ≤ 2^n+2^m) : ¬ Triple c (2^n) p := by
  intro T
  have S : Slide (2^n) (2^m) := Slide.divides (pow_dvd_pow 2 M.le)
  have R : Returns (2^n+2^m) (2^n) := by simpa using S.returns (returns_pow m) le_rfl
  have T' : Triple c (2^n) (2^n+2^m) := T.raise CB BP Bound
  have R' : Returns (2^n+2^m) c := .step CB T' R
  have L := R'.no_cross (returns_pow n) CB (by have := Nat.two_pow_pos m; omega)
  have H : (2:ℕ)^m < 2^n := Nat.pow_lt_pow_right (by decide) M
  omega

theorem thin_suffix {xs : List ℕ} (L : xs.length = 3 ∨ xs.length = 4)
    (S : xs.Pairwise (· < ·)) (W : (witness xs 1).isSome = true) :
    ∃ c < fromEnd xs 2, Triple c (fromEnd xs 2) (fromEnd xs 1) := by
  rcases L with L | L
  · obtain ⟨c,b,p,rfl⟩ : ∃ c b p, xs = [c,b,p] := by
      rcases xs with _ | ⟨c,_ | ⟨b,_ | ⟨p,t⟩⟩⟩ <;> simp_all
    have CB : c < b := (List.pairwise_cons.mp S).1 b (by simp)
    exact ⟨c,CB,W⟩
  · obtain ⟨c,a,b,p,rfl⟩ : ∃ c a b p, xs = [c,a,b,p] := by
      rcases xs with _ | ⟨c,_ | ⟨a,_ | ⟨b,_ | ⟨p,t⟩⟩⟩⟩ <;> simp_all
    have S' := (List.pairwise_cons.mp S).2
    have AB : a < b := (List.pairwise_cons.mp S').1 b (by simp)
    have BP : b < p := (List.pairwise_cons.mp (List.pairwise_cons.mp S').2).1 p (by simp)
    have CA : c < a := (List.pairwise_cons.mp S).1 a (by simp)
    let N := p+1
    have P : p < N := Nat.lt_succ_self p
    have bounds : ∀ i ∈ [c,a,b,p], i < N := by
      intro i I
      simp at I
      rcases I with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨w,C,F⟩ := (witness_at bounds 1).mp W
    have wc : sigN N w = c := C.2
    have wa : actN N w c = a := F 0 (by change 0+1 < 4; decide)
    have wb : actN N w a = b := F 1 (by change 1+1 < 4; decide)
    have wp : actN N w b = p := F 2 (by change 2+1 < 4; decide)
    have q1 := actN_app N w w c
    have q2 := actN_app N w w a
    rw [wa,wb] at q1
    rw [wb,wp] at q2
    refine ⟨a,AB,(triple_iff (AB.trans (BP.trans P)) (BP.trans P) P).mpr ⟨.dot w w,?_,q1,q2⟩⟩
    rw [sigN_app,wc,wa]

/-- Even a wide predecessor cannot have these last two source
values on one triple from a lower critical point. -/
theorem no_incoming_triple {N n m c a b p : ℕ} {w : LTerm}
    (M : m < n) (CA : c < a) (AB : a < b) (BN : b < N) (PN : p < N)
    (BP : 2^n < p) (Upper : p ≤ 2^n+2^m)
    (B : actN N w a = 2^n) (Q : actN N w b = p) :
    ¬ Triple c a b := by
  intro T
  have V := T.transport (f := w) CA AB BN (Q ▸ PN)
  have AL : actN N w a < N := B.symm ▸ BP.trans PN
  have L := actN_strict_active (a := w) CA ((actN_mono N w CA.le).trans_lt AL)
  rw [B,Q] at V
  rw [B] at L
  exact no_short_triple M L BP Upper V

/-- In any admitted source tape, the first row taking a power of two
to within a strictly smaller dyadic increment cannot be thin. Both
legal stride-one lengths (including the special four-entry row) are
excluded. Thus adding a stride-one padding row does not complete the
dyadic forced-reversal construction. -/
theorem must_be_wide {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i n m : ℕ} (I : i < P.length) (M : m < n)
    (Dyadic : read xs (i+1) = 2^n)
    (Upper : read xs (i+2) ≤ 2^n+2^m) : 1 < (P[i]'I).2 := by
  let r := P[i]'I
  have R : RowAt (i+1) r := X.valid.rows i I
  by_contra! Thin
  have L : r.2 = 1 := by have := R.step_pos; change r.2 ≤ 1 at Thin; omega
  have Sz : r.1.length = 3 ∨ r.1.length = 4 := by
    rcases R.step with h|h|h <;> omega
  let z := r.1.map (read xs)
  have zS : z.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro j k J K Less
    have h := List.pairwise_iff_getElem.mp R.increasing j k J K Less
    exact RealizeTapePointwise.read_lt X.sorted h (by
      have := R.entry_le (List.getElem_mem K)
      rw [X.length]
      omega)
  have zW : (witness z 1).isSome = true := by
    have h := X.rows r (List.getElem_mem I)
    change (witness z r.2).isSome = true at h
    rwa [L] at h
  have a : fromEnd z 2 = read xs (i+1) := by
    unfold z
    rw [fromEnd_map _ _ (by decide) (by have := R.nontrivial; omega),R.own]
  have b : fromEnd z 1 = read xs (i+2) := by
    unfold z
    rw [fromEnd_map _ _ (by decide) (by have := R.nontrivial; omega),R.next]
  obtain ⟨c,C,T⟩ := thin_suffix (xs := z) (by simpa [z] using Sz) zS zW
  rw [a,Dyadic] at C
  rw [a,Dyadic,b] at T
  have L' := RealizeTapePointwise.read_lt X.sorted (show i+1 < i+2 by omega)
    (by rw [X.length]; omega)
  exact no_short_triple M C (Dyadic ▸ L') Upper T

/-- Every consecutive pair after the initial index carries a genuine
triple from some smaller critical point. This propagates through
arbitrarily wide rows: the final two source pins are earlier, and the
third point of a triple may be raised to reach the farther source pin. -/
theorem admitted_neighbors_linked {P : Pat} {xs : List ℕ} (X : Admitted P xs) :
    ∀ j, 0 < j → j+1 < xs.length →
      ∃ c < read xs j, Triple c (read xs j) (read xs (j+1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro J Top
    let k := j-1
    have K : k < P.length := by have := X.length; dsimp [k]; omega
    have Jk : k+1 = j := by dsimp [k]; omega
    let r := P[k]'K
    have R : RowAt j r := Jk ▸ X.valid.rows k K
    let z := r.1.map (read xs)
    let N := read xs (j+1)+1
    have zW : (witness z r.2).isSome = true := X.rows r (List.getElem_mem K)
    have entry (a : ℕ) (M : a ∈ r.1) : a ≤ j+1 := R.entry_le M
    have read_m (a b : ℕ) (E : a ≤ b) (B : b < xs.length) : read xs a ≤ read xs b :=
      E.eq_or_lt.elim (fun e => by rw [e]) (fun e => (RealizeTapePointwise.read_lt X.sorted e B).le)
    have zBound : ∀ a ∈ z, a < N := by
      intro a M
      obtain ⟨i,I,rfl⟩ := List.mem_map.mp M
      exact (read_m _ _ (entry i I) Top).trans_lt (Nat.lt_succ_self _)
    have Slot : fromEnd z 2 = read xs j := by
      unfold z
      rw [fromEnd_map _ _ (by decide) (by have := R.nontrivial; omega),R.own]
    have Next : fromEnd z 1 = read xs (j+1) := by
      unfold z
      rw [fromEnd_map _ _ (by decide) (by have := R.nontrivial; omega),R.next]
    by_cases B : r.2 = 1
    · have Sz : r.1.length = 3 ∨ r.1.length = 4 := by rcases R.step with h|h|h <;> omega
      have SortedZ : z.Pairwise (· < ·) := by
        apply List.pairwise_map.mpr
        apply List.pairwise_iff_getElem.mpr
        intro a b A B L
        exact RealizeTapePointwise.read_lt X.sorted
          (List.pairwise_iff_getElem.mp R.increasing a b A B L)
          ((entry _ (List.getElem_mem B)).trans_lt Top)
      rw [B] at zW
      simpa only [Slot,Next] using thin_suffix (xs := z) (by simpa [z] using Sz) SortedZ zW
    have Width : 2 ≤ r.2 := by have := R.step_pos; omega
    have Sz := R.step_fits
    have Room : r.2+3 ≤ r.1.length := by rcases R.step with h|h|h <;> omega
    let a := r.1.length-r.2-2
    let e := r.1.length-r.2-1
    have A : a < r.1.length := by dsimp [a]; omega
    have E : e < r.1.length := by dsimp [e]; omega
    have F : r.1.length-2 < r.1.length := by omega
    have Ap : 0 < a := by dsimp [a]; omega
    have AE : a < e := by dsimp [a,e]; omega
    have EF : e < r.1.length-2 := by dsimp [e]; omega
    let ca := r.1[a]
    let ce := r.1[e]
    have table := List.pairwise_iff_getElem.mp R.increasing
    have Ca : 0 < ca := (Nat.zero_le _).trans_lt (table 0 a (by omega) A Ap)
    have Ce : ca < ce := table a e A E AE
    have ej : ce < j := by
      have h := table e (r.1.length-2) E F EF
      have q := R.own
      unfold fromEnd at q
      rw [List.getD_eq_getElem _ _ F] at q
      exact h.trans_eq q
    have Cea : ce < xs.length := (ej.trans (Nat.lt_succ_self j)).trans Top
    obtain ⟨c,C,T⟩ := ih ca (Ce.trans ej) Ca ((Nat.succ_le_of_lt Ce).trans_lt Cea)
    have aE := RealizeTapePointwise.read_lt X.sorted Ce Cea
    have T' := T.raise C
      (RealizeTapePointwise.read_lt X.sorted (Nat.lt_succ_self ca) ((Nat.succ_le_of_lt Ce).trans_lt Cea))
      (read_m _ _ (Nat.succ_le_of_lt Ce) Cea)
    obtain ⟨w,_,W⟩ := (witness_at zBound r.2).mp zW
    have WA := W a (by simp [z]; dsimp [a]; omega)
    have WE := W e (by simp [z]; dsimp [e]; omega)
    have ow : (z[a+r.2]'(by simp [z]; dsimp [a]; omega)) = read xs j := by
      have h := Slot
      unfold fromEnd at h
      rw [List.getD_eq_getElem _ _ (by simp [z]; omega)] at h
      convert h using 2 <;> simp [z,a] <;> omega
    have nw : (z[e+r.2]'(by simp [z]; dsimp [e]; omega)) = read xs (j+1) := by
      have h := Next
      unfold fromEnd at h
      rw [List.getD_eq_getElem _ _ (by simp [z]; omega)] at h
      convert h using 2 <;> simp [z,e] <;> omega
    rw [ow] at WA
    rw [nw] at WE
    simp only [z,List.getElem_map] at WA WE
    change actN N w (read xs ca) = read xs j at WA
    change actN N w (read xs ce) = read xs (j+1) at WE
    have ceN : read xs ce < N :=
      (read_m _ _ (by omega) Top).trans_lt (Nat.lt_succ_self _)
    have weN : actN N w (read xs ce) < N := WE.symm ▸ Nat.lt_succ_self _
    have D := T'.transport (f := w) C aE ceN weN
    have U := actN_strict_active (a := w) C
      ((actN_mono N w (C.trans aE).le).trans_lt weN)
    rw [WA,WE] at D
    rw [WA] at U
    exact ⟨_,U,D⟩

/-- The thin-row obstruction is in fact independent of predecessor
width: any admitted chart skips the short interval after a dyadic
coordinate, provided that coordinate is not the initial slot. -/
theorem dyadic_neighbor_barrier {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j n m : ℕ} (J : 0 < j) (Top : j+1 < xs.length) (M : m < n)
    (B : read xs j = 2^n) : 2^n+2^m < read xs (j+1) := by
  obtain ⟨c,C,T⟩ := admitted_neighbors_linked X j J Top
  have Lt := RealizeTapePointwise.read_lt X.sorted (Nat.lt_succ_self j) Top
  rw [B] at C T Lt
  exact lt_of_not_ge (fun U => no_short_triple M C Lt U T)

/-- Every return chain rooted at the current chart entry forces the
uniform next-entry bound, independently of the width that produces it. -/
theorem neighbor_return_bound {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j c : ℕ} (J : 0 < j) (Top : j+1 < xs.length) (R : Returns (read xs j) c) :
    2 * read xs j ≤ c + read xs (j+1) := by
  obtain ⟨a,A,T⟩ := admitted_neighbors_linked X j J Top
  have L := RealizeTapePointwise.read_lt X.sorted (Nat.lt_succ_self j) Top
  let N := read xs (j+1)+1
  have PN : read xs (j+1) < N := Nat.lt_succ_self _
  obtain ⟨w,C,_,W⟩ := (triple_iff (A.trans (L.trans PN)) (L.trans PN) PN).mp T
  exact (R.relative w (C.symm ▸ A) (W.symm ▸ PN)).trans_eq (congrArg (c + ·) W)

theorem aligned_neighbor_bound {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j n : ℕ} (J : 0 < j) (Top : j+1 < xs.length)
    (Pos : 0 < read xs j) (Align : 2^n ∣ read xs j) :
    read xs j + 2^n ≤ read xs (j+1) := by
  let b := read xs j
  let q := (2:ℕ)^n
  have Q : q ≤ b := Nat.le_of_dvd Pos Align
  have S : Slide (b-q) q := Slide.divides (Nat.dvd_sub Align (dvd_refl q))
  have h : Returns (b-q+q) (b-q+0) := S.returns (returns_pow n) le_rfl
  rw [Nat.sub_add_cancel Q,Nat.add_zero] at h
  have V := neighbor_return_bound X J Top h
  change 2*b ≤ (b-q)+read xs (j+1) at V
  change b+q ≤ read xs (j+1)
  omega

theorem aligned_later_bound {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j k n : ℕ} (J : 0 < j) (JK : j < k) (K : k < xs.length)
    (Pos : 0 < read xs j) (Align : 2^n ∣ read xs j) :
    read xs j+2^n ≤ read xs k := by
  have S := aligned_neighbor_bound X J ((Nat.succ_le_of_lt JK).trans_lt K) Pos Align
  rcases (Nat.succ_le_of_lt JK).eq_or_lt with E|E
  · exact E ▸ S
  · exact S.trans (RealizeTapePointwise.read_lt X.sorted E K).le

/-- Independently of the rest of the tape, the next point of a triple
from an odd multiple of q has sharp minimum that point plus q. -/
theorem odd_multiple_attains {b n : ℕ} (Pos : 0 < b)
    (D : 2^n ∣ b) (Exact : ¬ 2^(n+1) ∣ b) :
    Triple (b-2^n) b (b+2^n) := by
  let q := (2:ℕ)^n
  have Q : q ≤ b := Nat.le_of_dvd Pos D
  obtain ⟨k,H⟩ := D
  change b = q*k at H
  have O : ¬ 2 ∣ k := by
    intro T
    obtain ⟨l,rfl⟩ := T
    exact Exact ⟨l,by rw [H,pow_succ,mul_assoc]⟩
  obtain ⟨l,K⟩ : ∃ l, k = 2*l+1 := ⟨k/2,by omega⟩
  have D' : 2^(n+1) ∣ b-q := ⟨l,by
    rw [H,K,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel,pow_succ,mul_assoc]⟩
  have S : Slide (b-q) (2^(n+1)) := Slide.divides D'
  have H' := S.triple (jump_pow n) (Nat.two_pow_pos _) 
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self n)) le_rfl
  change Triple (b-q+0) (b-q+q) (b-q+2^(n+1)) at H'
  rw [Nat.add_zero,Nat.sub_add_cancel Q,pow_succ,Nat.mul_two,←Nat.add_assoc,Nat.sub_add_cancel Q] at H'
  exact H'

#print axioms aligned_later_bound
#print axioms odd_multiple_attains
#print axioms neighbor_return_bound
#print axioms aligned_neighbor_bound
#print axioms admitted_neighbors_linked
#print axioms dyadic_neighbor_barrier
#print axioms no_short_triple
#print axioms thin_suffix
#print axioms no_incoming_triple
#print axioms must_be_wide

end LogicUnity.CrossRepo.DotWitnessReverseThinBarrier
