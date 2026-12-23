import LogicUnity.CrossRepo.DotWitnessReverseWideSeam
import LogicUnity.CrossRepo.DotWitnessReverseThinBarrier

namespace LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction
open RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeTapePointwise RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

def Dense (r : Row × ℕ) : Prop :=
  if r.2=1 then True else
    r.1.getD (r.1.length-r.2-3) 0 + 1 = r.1.getD (r.1.length-r.2-2) 0

def producer (P : Pat) (j : ℕ) := P.getD (j-1) ([],0)

def prevSource (P : Pat) (j : ℕ) : ℕ :=
  let r := producer P j
  r.1.getD (r.1.length-r.2-2) 0

/-- A skipped predecessor either occurs in this producer, or in
the producer of the penultimate source of this wide row. -/
inductive Skipped (P : Pat) : ℕ → Prop where
  | here {j} : ¬ Dense (producer P j) → Skipped P j
  | earlier {j} : (producer P j).2 ≠ 1 → Skipped P (prevSource P j) → Skipped P j

private theorem thin_anchor {xs : List ℕ} (L : xs.length = 3 ∨ xs.length = 4)
    (S : xs.Pairwise (· < ·)) (W : (witness xs 1).isSome = true) :
    ∃ c ∈ xs, c < fromEnd xs 2 ∧ Triple c (fromEnd xs 2) (fromEnd xs 1) := by
  rcases L with L | L
  · obtain ⟨c,b,p,rfl⟩ : ∃ c b p, xs = [c,b,p] := by
      rcases xs with _ | ⟨c,_ | ⟨b,_ | ⟨p,t⟩⟩⟩ <;> simp_all
    have CB : c < b := (List.pairwise_cons.mp S).1 b (by simp)
    exact ⟨c,by simp,CB,W⟩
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
    refine ⟨a,by simp,AB,(triple_iff (AB.trans (BP.trans P)) (BP.trans P) P).mpr ⟨.dot w w,?_,q1,q2⟩⟩
    rw [sigN_app,wc,wa]

theorem anchored_neighbors {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    : ∀ j, 0 < j → j+1 < xs.length → ¬ Skipped P j →
      ∃ c, c≤read xs (j-1) ∧ c<read xs j ∧ Triple c (read xs j) (read xs (j+1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro J Top No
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
      obtain ⟨c,CM,CL,CT⟩ := thin_anchor (xs := z) (by simpa [z] using Sz) SortedZ zW
      obtain ⟨p,PM,PE⟩ := List.mem_map.mp CM
      rw [Slot] at CL
      rw [Slot,Next] at CT
      have PL : p<j := by
        by_contra! Ge
        have Q := read_m j p Ge ((entry p PM).trans_lt Top)
        exact CL.not_ge (PE ▸ Q)
      exact ⟨c,PE ▸ read_m p (j-1) (by omega) (by omega),CL,CT⟩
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
    have Prod : producer P j=r := by
      unfold producer
      change P.getD k ([],0)=r
      rw [List.getD_eq_getElem _ _ K]
    have Prev : prevSource P j=ca := by
      unfold prevSource
      rw [Prod]
      change r.1.getD a 0 = r.1[a]
      rw [List.getD_eq_getElem _ _ A]
    have NoPrev : ¬ Skipped P ca := by
      intro Yes
      apply No
      apply Skipped.earlier
      · rwa [Prod]
      · rwa [Prev]
    obtain ⟨c,CA0,C,T⟩ := ih ca (Ce.trans ej) Ca ((Nat.succ_le_of_lt Ce).trans_lt Cea) NoPrev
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
    have RD : Dense r := by
      by_contra! Zi
      apply No
      apply Skipped.here
      rwa [Prod]
    have DN : r.1[a-1]'(by omega)+1=ca := by
      unfold Dense at RD
      rw [if_neg B] at RD
      have Prev : r.1.length-r.2-3=a-1 := by dsimp [a];omega
      rw [Prev,List.getD_eq_getElem _ _ (by omega),show r.1.length-r.2-2=a by rfl,List.getD_eq_getElem _ _ A] at RD
      exact RD
    have PrevIndex : r.1[a-1]'(by omega)=ca-1 := by omega
    have V := W (a-1) (by simp [z]; dsimp [a]; omega)
    simp only [z,List.getElem_map] at V
    rw [PrevIndex] at V
    let ip := (a-1)+r.2
    have IP : ip<r.1.length := by dsimp [ip,a];omega
    have PrevOwner : r.1[ip]<j := by
      have E0 : ip<r.1.length-2 := by dsimp [ip,a];omega
      have TT := table ip (r.1.length-2) IP F E0
      have E := R.own
      unfold fromEnd at E
      rw [List.getD_eq_getElem _ _ F] at E
      exact TT.trans_eq E
    change actN N w (read xs (ca-1))=read xs (r.1[ip]'IP) at V
    have Lower := (actN_mono N w CA0).trans_eq V
    exact ⟨_,Lower.trans (read_m _ _ (by omega) (by omega)),U,D⟩


theorem contraction_forces_skip {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j : ℕ} (J : 0<j) (Top : j+1<xs.length)
    (Gap : read xs (j-1)+read xs (j+1)<2*read xs j) : Skipped P j := by
  classical
  by_contra! No
  obtain ⟨c,C,L,T⟩ := anchored_neighbors X j J Top No
  have E := RealizeTapeGaps.triple L T
  omega

theorem forced_skipped_ancestry {H : AppDyadicCritical.Leveled} {P : Pat} {xs : List ℕ}
    (X : Admitted P xs) {i b v n : ℕ}
    (I : 0 < i) (L : i+2≤b) (B : b<v) (V : v<xs.length)
    (Start : read xs 0 < 2^n) (Low : 2^n ≤ read xs i) (High : read xs i < 2^(n+1))
    (Short : read xs v ≤ read xs b+read xs i) :
    ∃ j, i<j ∧ j≤b ∧ Skipped P j := by
  obtain ⟨j,J,K,S⟩ := DotWitnessReverseWideSeam.forced_gap_contracts (H:=H) X I L B V Start Low High Short
  exact ⟨j,J,K,contraction_forces_skip X (by omega) (by omega) S⟩

#print axioms contraction_forces_skip
#print axioms forced_skipped_ancestry
#print axioms anchored_neighbors

end LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps
