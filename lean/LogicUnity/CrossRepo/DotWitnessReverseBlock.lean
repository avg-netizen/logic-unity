import LogicUnity.CrossRepo.DotWitnessReverseCarryDescent
import LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier
import LogicUnity.CrossRepo.RealizeCompletionNonrigid

namespace LogicUnity.CrossRepo.DotWitnessReverseBlock

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppRibbonCopy
open AppFiniteCriticalAction AppPartialCopy AppMixedSuffix ReflectionCompletion
open RealizeQiSource RealizeLaverLists RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion
open RawBLPWellFormed RawOrderedCopy RawStableCopy
open DotWitnessReverseCarryOrigins DotWitnessReverseCarryDescent

theorem block_triple_origin (H : Leveled) (w : (initial H).A) {boundary base c a u : ℕ}
    (Return : Returns boundary base) (C : c < a) (A : a < u) (T : Triple c a u)
    (Owner : boundary ≤ (initial H).act w a)
    (Short : (initial H).act w u + base < 2*boundary) :
    boundary ≤ (initial H).act w c := by
  let E := initial H
  obtain ⟨v,Vc,_,Vu⟩ := materialize_triple H C A T
  let h := E.app w v
  by_contra! Bad
  have Hc : E.crit h < boundary := by dsimp [h]; rw [E.crit_app,Vc]; exact Bad
  have Hu : E.act h (E.act w a) = E.act w u := by
    have Q := E.act_app w v a
    rwa [Vu] at Q
  have B := actual_return_bound H h Return Hc
  have S := ((E.act_strictMono h).monotone Owner).trans_eq Hu
  change 2*boundary ≤ base+E.act h boundary at B
  change E.act w u+base < 2*boundary at Short
  omega

/-- No image of an admitted chart can enter a returned block and
keep a second name there, unless its initial name lies in the block.
The proof recursively uses both the final source pair and an
earlier named output of the producing row. -/
theorem block_descent (H : Leveled) {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {boundary base : ℕ} (Return : Returns boundary base) :
    ∀ i, 0 < i → ∀ j, i < j → j < xs.length → ∀ (w : (initial H).A),
      boundary ≤ (initial H).act w (read xs i) →
      (initial H).act w (read xs j)+base < 2*boundary →
      boundary ≤ (initial H).act w (read xs 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro I j IJ J w Own Short
    let E := initial H
    let k := i-1
    have K : k < P.length := by have := X.length; dsimp [k]; omega
    have Ki : k+1 = i := by dsimp [k]; omega
    let r := P[k]'K
    have R : RowAt i r := Ki ▸ X.valid.rows k K
    obtain ⟨v,V⟩ := ((supported_iff H).mp X).2.2.2 r (List.getElem_mem K)
    have S : i+1 ≤ j := Nat.succ_le_of_lt IJ
    have Top : i+1 < xs.length := S.trans_lt J
    have ImageMono : ∀ a b, a ≤ b → b < xs.length → E.act w (read xs a) ≤ E.act w (read xs b) := by
      intro a b L M
      exact (E.act_strictMono w).monotone
        (L.eq_or_lt.elim (fun e => by rw [e]) (fun e => (read_lt X.sorted e M).le))
    have Near : E.act w (read xs (i+1))+base < 2*boundary :=
      (Nat.add_le_add_right (ImageMono _ _ S J) _).trans_lt Short
    have Sz := R.nontrivial
    have Pos := R.step_pos
    have End : r.1.length-2 < r.1.length := by omega
    have Last : r.1.length-1 < r.1.length := by omega
    have EqO : r.1[r.1.length-2] = i := by
      have q := R.own
      unfold fromEnd at q
      rwa [List.getD_eq_getElem _ _ End] at q
    have EqN : r.1[r.1.length-1] = i+1 := by
      have q := R.next
      unfold fromEnd at q
      rwa [List.getD_eq_getElem _ _ Last] at q
    have Tab := List.pairwise_iff_getElem.mp R.increasing
    by_cases B : r.1.length = 3
    · have Step : r.2 = 1 := by rcases R.step with g|g|g <;> omega
      let c := r.1[0]'(by omega)
      have Ci : c < i := (Tab 0 (r.1.length-2) (by omega) End (by omega)).trans_eq EqO
      have LT := read_lt X.sorted Ci (IJ.trans J)
      have LU := read_lt X.sorted (Nat.lt_succ_self i) Top
      have VC : E.crit v = read xs c := by
        obtain ⟨_,q⟩ := V.1
        simpa only [List.getElem_map] using q
      have VA := row_image V 0 (by omega)
      have VU := row_image V 1 (by omega)
      have XA : r.1.getD (0+r.2) 0 = i := by
        rw [Step,Nat.zero_add,show 1 = r.1.length-2 by omega,List.getD_eq_getElem _ _ End,EqO]
      have XU : r.1.getD (1+r.2) 0 = i+1 := by
        rw [Step,show 1+1 = r.1.length-1 by omega,List.getD_eq_getElem _ _ Last,EqN]
      rw [XA,List.getD_eq_getElem _ _ (by omega)] at VA
      have Isrc : r.1.getD 1 0 = i := by
        calc
          _ = r.1.getD (r.1.length-2) 0 := congrArg (fun l => r.1.getD l 0) (by omega)
          _ = i := R.own
      rw [XU,Isrc] at VU
      have T := triple_of_actual H LT LU v VC VA VU
      have D := block_triple_origin H w Return LT LU T Own Near
      by_cases Z : c = 0
      · exact Z ▸ D
      · have Small : E.act w (read xs i)+base < 2*boundary := 
          (Nat.add_le_add_right ((E.act_strictMono w).monotone (read_lt X.sorted IJ J).le) _).trans_lt Short
        exact ih c Ci (Nat.pos_of_ne_zero Z) i Ci (IJ.trans J) w D Small
    · have Room : r.2+3 ≤ r.1.length := by rcases R.step with g|g|g <;> omega
      let a := r.1.length-r.2-2
      let e := r.1.length-r.2-1
      have AP : a < r.1.length := by dsimp [a]; omega
      have EP : e < r.1.length := by dsimp [e]; omega
      have Ax : 0 < a := by dsimp [a]; omega
      have AE : a < e := by dsimp [a,e]; omega
      let ca := r.1[a]
      let ce := r.1[e]
      have A0 : 0 < ca := (Nat.zero_le _).trans_lt (Tab 0 a (by omega) AP Ax)
      have AL : ca < ce := Tab a e AP EP AE
      have OE : e ≤ r.1.length-2 := by dsimp [e]; omega
      have Ce : ce ≤ i := OE.eq_or_lt.elim
        (fun q => by
          have eq : r.1[e] = r.1[r.1.length-2] := by congr 1
          exact (eq.trans EqO).le)
        (fun q => (Tab e (r.1.length-2) EP End q).le.trans_eq EqO)
      have CA : ca < i := AL.trans_le Ce
      have VA := row_image V a (by dsimp [a]; omega)
      have VE := row_image V e (by dsimp [e]; omega)
      have aa : a+r.2 = r.1.length-2 := by dsimp [a]; omega
      have ee : e+r.2 = r.1.length-1 := by dsimp [e]; omega
      rw [aa,List.getD_eq_getElem _ _ AP,List.getD_eq_getElem _ _ End,EqO] at VA
      rw [ee,List.getD_eq_getElem _ _ EP,List.getD_eq_getElem _ _ Last,EqN] at VE
      let q := (ops H).comp w v
      have Qa : boundary ≤ E.act q (read xs ca) := by
        change boundary ≤ E.act ((ops H).comp w v) (read xs ca)
        rw [(ops H).act_comp,VA]
        exact Own
      have Qe : E.act q (read xs ce)+base < 2*boundary := by
        change E.act ((ops H).comp w v) (read xs ce)+base < _
        rw [(ops H).act_comp,VE]
        exact Near
      have Q0 := ih ca CA A0 ce AL (Ce.trans_lt (IJ.trans J)) q Qa Qe
      let c := r.1[0]'(by omega)
      let p := r.1[r.2]'(by omega)
      have l : r.2 < r.1.length := by omega
      have Ph : 0 < p := (Nat.zero_le _).trans_lt (Tab 0 r.2 (by omega) l Pos)
      have pO : p < i :=
        (Tab r.2 (r.1.length-2) l End (by omega)).trans_eq EqO
      have QV := row_image V 0 (by omega)
      rw [Nat.zero_add,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ l] at QV
      change E.act v (read xs c) = read xs p at QV
      have Pb : boundary ≤ E.act w (read xs p) := by
        change boundary ≤ E.act ((ops H).comp w v) (read xs 0) at Q0
        rw [(ops H).act_comp] at Q0
        rw [←QV]
        have cl : c < xs.length := (R.entry_le (List.getElem_mem (by omega : 0 < r.1.length))).trans_lt Top
        have mono : read xs 0 ≤ read xs c := (Nat.eq_zero_or_pos c).elim
          (fun e => by rw [e]) (fun e => (read_lt X.sorted e cl).le)
        exact Q0.trans ((E.act_strictMono w).monotone ((E.act_strictMono v).monotone mono))
      have Small : E.act w (read xs i)+base < 2*boundary :=
        (Nat.add_le_add_right (ImageMono _ _ IJ.le J) _).trans_lt Short
      exact ih p pO Ph i pO (IJ.trans J) w Pb Small

/-- Every returned block above the initial chart label contains at
most one chart point. For a dyadic boundary the block is [B,2B). -/
theorem chart_return_block (H : Leveled) {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i j b c : ℕ} (I : 0 < i) (IJ : i < j) (J : j < xs.length)
    (R : Returns b c) (Z : read xs 0 < b) (B : b ≤ read xs i) :
    2*b ≤ read xs j+c := by
  by_contra! S
  obtain ⟨t,T,_⟩ := jump H (Nat.lt_succ_self (read xs j+1))
  let w := term (initial H) (root H) t
  have Cw : (initial H).crit w = read xs j+1 := T
  have V : ∀ k ≤ j, (initial H).act w (read xs k) = read xs k := by
    intro k K
    apply (initial H).crit_fix w _
    rw [Cw]
    rcases K.eq_or_lt with rfl|K
    · omega
    · exact (read_lt X.sorted K J).trans (Nat.lt_succ_self _)
  have Lo : b ≤ (initial H).act w (read xs i) := (V i IJ.le).symm ▸ B
  have Hi : (initial H).act w (read xs j)+c < 2*b := (V j le_rfl).symm ▸ S
  have K := block_descent H X R i I j IJ J w Lo Hi
  rw [V 0 (Nat.zero_le j)] at K
  exact Z.not_ge K

/-- With the initial entry below the boundary, distinct later labels
consume successive dyadic blocks, not just successive integers. -/
theorem chart_dyadic_steps (H : Leveled) {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i n : ℕ} (I : 0 < i) (Z : read xs 0 < 2^n) (B : 2^n ≤ read xs i) :
    ∀ d, i+d < xs.length → 2^(n+d) ≤ read xs (i+d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using B
  | succ d ih =>
    intro L
    have Prev := ih (show i+d < xs.length by omega)
    have Z' : read xs 0 < 2^(n+d) :=
      Z.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
    have V := chart_return_block H X (show 0 < i+d by omega)
      (show i+d < i+(d+1) by omega) L (returns_pow (n+d)) Z' Prev
    rw [Nat.add_zero] at V
    simpa only [Nat.add_succ,pow_succ,Nat.mul_comm] using V

/-- Every proper completion respects the same shell bound, even when
the original word would otherwise fit the request inside a shell. -/
theorem feasible_return_block {H : Leveled} {P : Pat} {k : ℕ} {xs us : List ℕ}
    (s : Step P k) (X : Admitted P xs) (F : s.Feasible H xs us)
    {b c j : ℕ} (R : Returns b c) (Z : read xs 0 < b) (B : b ≤ read xs (k+1))
    (J : j < (ask P k).length) : 2*b ≤ read us j+c := by
  let z := splice P k xs us
  have A : Admitted (target P k) z := s.lift X F
  have Eq := s.project_splice X.length us
  have q0 := congrArg (fun v => read v 0) Eq
  have qi := congrArg (fun v => read v (k+1)) Eq
  rw [read_project (by omega),show shift P k 0 = 0 by simp [shift,bump]] at q0
  rw [read_project (by have := s.fit; omega),
    show shift P k (k+1)=k+1 by simp [shift,bump]] at qi
  have qr := congrArg (fun v => read v j) (s.replies_splice xs F.len)
  rw [read_replies J] at qr
  have V := chart_return_block H A (show 0 < k+1 by omega)
    (show k+1 < k+2+j by omega) ((s.slot_lt J).trans_eq A.length.symm) R
    (q0.symm ▸ Z) (qi.symm ▸ B)
  change 2*b ≤ read (splice P k xs us) (k+2+j)+c at V
  rwa [qr] at V

#print axioms chart_dyadic_steps
#print axioms feasible_return_block
#print axioms block_triple_origin
#print axioms block_descent
#print axioms chart_return_block

end LogicUnity.CrossRepo.DotWitnessReverseBlock
