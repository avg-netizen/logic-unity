import LogicUnity.CrossRepo.ReflectionCanonicalWaveInduction

/-! Finite names for every boundary of index below omega^omega.
The theorem only assumes an exact initial enumeration of the closed
boundary predicate. It does not assume an arithmetic index symbol
in the first-order language. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames

open Ordinal Order WaveBoundary OrdinalSplitGame
abbrev O := Ordinal.{0}

private theorem multiples_cofinal {step b : O} (p : 0<step) :
    (step ∣ b ∧ ∀ q<b, ∃ y, q<y ∧ y<b ∧ step ∣ y) ↔ step*ω ∣ b := by
  constructor
  · rintro ⟨⟨k,rfl⟩,cof⟩
    have pre : IsSuccPrelimit k := by
      rw [isSuccPrelimit_iff_succ_lt]
      intro q qk
      obtain ⟨y,qy,yk,⟨j,rfl⟩⟩ := cof (step*q) ((isNormal_mul_right p).strictMono qk)
      have lo := (isNormal_mul_right p).strictMono.lt_iff_lt.mp qy
      have hi := (isNormal_mul_right p).strictMono.lt_iff_lt.mp yk
      exact (succ_le_of_lt lo).trans_lt hi
    obtain ⟨g,eq⟩ := isSuccPrelimit_iff_omega0_dvd.mp pre
    exact ⟨g,by rw [eq,mul_assoc]⟩
  · rintro ⟨a,rfl⟩
    rw [mul_assoc]
    refine ⟨⟨ω*a,rfl⟩,?_⟩
    intro q qlt
    have pre : IsSuccPrelimit (ω*a) := isSuccPrelimit_iff_omega0_dvd.mpr ⟨a,rfl⟩
    have qi : q/step<ω*a := (lt_mul_iff_div_lt p.ne').mp qlt
    have j : q/step+1<ω*a := by
      rw [←succ_eq_add_one]
      exact pre.succ_lt qi
    have lt : q<step*(q/step+1) := by
      rw [←succ_eq_add_one]
      exact (div_le p.ne').mp le_rfl
    exact ⟨_,lt,(isNormal_mul_right p).strictMono j,⟨_,rfl⟩⟩

/-- Derived cofinality measured in an arbitrary named closed order. -/
def IndexLevel (B : O → Prop) : ℕ → O → Prop
  | 0, z => B z
  | k+1, z => IndexLevel B k z ∧
      ∀ q < z, B q → ∃ y, q < y ∧ y < z ∧ IndexLevel B k y

theorem ordinary_level (k : ℕ) (z : O) :
    IndexLevel ClosedRoof k z ↔ RoofIndexLevel k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp only [IndexLevel,RoofIndexLevel,ih]

theorem macro_level (k : ℕ) (z : O) :
    IndexLevel MacroClosed k z ↔ MacroIndexLevel k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp only [IndexLevel,MacroIndexLevel,ih]

private theorem level_closed {B : O → Prop} {k : ℕ} {z : O} (h : IndexLevel B k z) : B z := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

/-- Arithmetic content of the finite boundary tests: divisibility
is measured in the induced boundary order, not on ambient points. -/
theorem level_on_index_for {B : O → Prop} {E : O → O} (Einc : StrictMono E) {cap : O}
    (enum : ∀ z≤E cap, B z ↔ ∃ i≤cap, E i=z)
    {i : O} (ic : i≤cap) (k : ℕ) :
    IndexLevel B k (E i) ↔ unit k ∣ i := by
  induction k generalizing i with
  | zero =>
    change B (E i) ↔ unit 0 ∣ i
    rw [enum (E i) (Einc.monotone ic)]
    simp [unit,show ∃ j≤cap, E j=E i from ⟨i,ic,rfl⟩]
  | succ k ih =>
    rw [IndexLevel,ih ic,unit_succ,←multiples_cofinal (unit_pos k)]
    apply and_congr Iff.rfl
    constructor
    · intro h j ji
      have jc := ji.le.trans ic
      have lt := Einc ji
      have cl := (enum (E j) (Einc.monotone jc)).mpr ⟨j,jc,rfl⟩
      obtain ⟨y,lo,hi,hy⟩ := h (E j) lt cl
      obtain ⟨u,uc,rfl⟩ := (enum y (hi.le.trans (Einc.monotone ic))).mp (level_closed hy)
      exact ⟨u,Einc.lt_iff_lt.mp lo,Einc.lt_iff_lt.mp hi,(ih uc).mp hy⟩
    · intro h q qi cq
      obtain ⟨j,jc,rfl⟩ := (enum q (qi.le.trans (Einc.monotone ic))).mp cq
      obtain ⟨u,ju,ui,hu⟩ := h j (Einc.lt_iff_lt.mp qi)
      exact ⟨E u,Einc ju,Einc ui,(ih (ui.le.trans ic)).mpr hu⟩

private theorem dvd_add_multiple {s a b : O} (h : s∣a) : s∣(a+s*b) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+b,(mul_add _ _ _).symm⟩

private theorem next_multiple_gap {s a b : O} (pos : 0<s)
    (ha : s∣a) (hb : s∣b) (lt : a<b) : a+s≤b := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  have pq := (isNormal_mul_right pos).strictMono.lt_iff_lt.mp lt
  simpa only [mul_add,mul_one] using (isNormal_mul_right pos).strictMono.monotone
    (add_one_le_iff.mpr pq)

private theorem step_for {B : O → Prop} {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, B z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      IndexLevel B k y →
      (∀ z, x<z → z<y → ¬ IndexLevel B k z) → P y)
    {i : O} {k : ℕ} (div : unit k∣i) (ic : i+unit k≤cap) (old : P (E i)) :
    P (E (i+unit k)) := by
  refine hop k old (Einc (lt_add_of_pos_right _ (unit_pos k)))
    ((Einc.monotone ic).trans_lt cc) ?_ ?_
  · apply (level_on_index_for Einc enum ic k).mpr
    simpa only [mul_one] using (dvd_add_multiple (b:=1) div)
  · intro z lo hi mark
    obtain ⟨j,jc,rfl⟩ := (enum z (hi.le.trans (Einc.monotone ic))).mp (level_closed mark)
    have dij := (level_on_index_for Einc enum jc k).mp mark
    exact (not_lt_of_ge (next_multiple_gap (unit_pos k) div dij (Einc.lt_iff_lt.mp lo)))
      (Einc.lt_iff_lt.mp hi)

private theorem run_for {B : O → Prop} {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, B z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      IndexLevel B k y →
      (∀ z, x<z → z<y → ¬ IndexLevel B k z) → P y)
    {i : O} {k : ℕ} (div : unit k∣i) (n : ℕ)
    (ic : i+unit k*(n:O)≤cap) (old : P (E i)) :
    P (E (i+unit k*(n:O))) := by
  induction n with
  | zero => simpa using old
  | succ n ih =>
    have eq : i+unit k*((n+1:ℕ):O)=(i+unit k*(n:O))+unit k := by
      rw [Nat.cast_succ,mul_add,mul_one,add_assoc]
    rw [eq] at ic ⊢
    have p := ih ((le_self_add : i+unit k*(n:O)≤_).trans ic)
    exact step_for Einc enum cc hop (dvd_add_multiple div) ic p

private theorem remainder_for {B : O → Prop} {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, B z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      IndexLevel B k y →
      (∀ z, x<z → z<y → ¬ IndexLevel B k z) → P y)
    (k : ℕ) {i r : O} (div : unit k∣i) (short : r<unit k)
    (ic : i+r≤cap) (old : P (E i)) : P (E (i+r)) := by
  induction k generalizing i r with
  | zero =>
    have rz : r=0 := by simpa [unit,Order.lt_one_iff] using short
    simpa [rz] using old
  | succ k ih =>
    have b : unit k ∣ i := by
      obtain ⟨q,hq⟩ := div
      exact ⟨ω*q,by rw [hq,unit_succ,mul_assoc]⟩
    have hk := unit_pos k
    have short' : r<unit k*ω := by simpa only [unit_succ] using short
    obtain ⟨n,eq⟩ := lt_omega0.mp ((lt_mul_iff_div_lt hk.ne').mp short')
    have decomp : i+r=(i+unit k*(n:O))+(r%unit k) := by
      have er := div_add_mod r (unit k)
      rw [eq] at er
      rw [add_assoc,er]
    rw [decomp] at ic ⊢
    have bc : i+unit k*(n:O)≤cap := (le_self_add : i+unit k*(n:O)≤_).trans ic
    exact ih (dvd_add_multiple b) (mod_lt _ hk.ne') ic (run_for Einc enum cc hop b n bc old)

theorem level_on_index {E : O → O} (Einc : StrictMono E) {cap : O}
    (enum : ∀ z≤E cap, ClosedRoof z ↔ ∃ i≤cap, E i=z)
    {i : O} (ic : i≤cap) (k : ℕ) :
    RoofIndexLevel k (E i) ↔ unit k∣i :=
  (ordinary_level k _).symm.trans (level_on_index_for Einc enum ic k)

/-- Every boundary with index below omega^omega has a finite
sequence of first-order next-marker instructions. -/
theorem reachable_of_index {E : O → O} (Ezero : E 0=0) (Einc : StrictMono E)
    {cap c : O} (enum : ∀ z≤E cap, ClosedRoof z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {i : O} (ic : i≤cap) (small : i<ω^(ω:O)) :
    Reachable c (E i) := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at small
  obtain ⟨q,hq⟩ := small
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  have h : i<unit k := by simpa only [unit,eq] using hq
  have root : Reachable c (E 0) := Ezero.symm ▸ Reachable.zero
  have go := remainder_for Einc enum cc (by
    intro k x y p lt yc mark least
    exact Reachable.next k p lt yc ((ordinary_level k y).mp mark)
      (fun q l h m => least q l h ((ordinary_level k q).mpr m))) k (i:=0) (r:=i) (dvd_zero _) h
    (by simpa only [zero_add] using ic) root
  simpa only [zero_add] using go

/-- Finite next-marker runs relative to any chosen starting boundary.
This works for any property closed under the next-marker instruction,
in particular pointwise fixedness of a given elementary cap map. -/
theorem relative_index_run {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, ClosedRoof z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      RoofIndexLevel k y →
      (∀ z, x<z → z<y → ¬ RoofIndexLevel k z) → P y)
    {i r : O} (aligned : ∀ k, unit k∣i) (small : r<ω^(ω:O))
    (ic : i+r≤cap) (start : P (E i)) : P (E (i+r)) := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at small
  obtain ⟨q,hq⟩ := small
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  exact remainder_for Einc enum cc
    (fun k {x y} p lt yc mark least =>
      hop k p lt yc ((ordinary_level k y).mp mark)
        (fun q l h m => least q l h ((ordinary_level k q).mpr m)))
    k (aligned k) (by simpa only [unit,eq] using hq) ic start


/-- Finite names in the *macro* boundary order use exactly the same
arithmetic as ordinary names, but transport different formulas. -/
theorem macro_reachable_of_index {E : O → O} (Ezero : E 0=0) (Einc : StrictMono E)
    {cap c : O} (enum : ∀ z≤E cap, MacroClosed z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {i : O} (ic : i≤cap) (small : i<ω^(ω:O)) :
    MacroReachable c (E i) := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at small
  obtain ⟨q,hq⟩ := small
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  have hi : i<unit k := by simpa only [unit,eq] using hq
  have root : MacroReachable c (E 0) := Ezero.symm ▸ MacroReachable.zero
  have go := remainder_for Einc enum cc (P := MacroReachable c) (by
    intro k x y p lt yc mark least
    exact MacroReachable.next k p lt yc ((macro_level k y).mp mark)
      (fun q l h m => least q l h ((macro_level k q).mpr m))) k
    (i:=0) (r:=i) (dvd_zero _) hi (by simpa only [zero_add] using ic) root
  simpa only [zero_add] using go


theorem macro_relative_index_run {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, MacroClosed z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      MacroIndexLevel k y →
      (∀ z, x<z → z<y → ¬ MacroIndexLevel k z) → P y)
    {i r : O} (aligned : ∀ k, unit k∣i) (small : r<ω^(ω:O))
    (ic : i+r≤cap) (start : P (E i)) : P (E (i+r)) := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at small
  obtain ⟨q,hq⟩ := small
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  exact remainder_for Einc enum cc
    (fun k {x y} p lt yc mark least =>
      hop k p lt yc ((macro_level k y).mp mark)
        (fun q l h m => least q l h ((macro_level k q).mpr m)))
    k (aligned k) (by simpa only [unit,eq] using hq) ic start


theorem relative_index_run_for {B : O → Prop} {E : O → O} (Einc : StrictMono E) {cap c : O}
    (enum : ∀ z≤E cap, B z ↔ ∃ i≤cap, E i=z) (cc : E cap<c)
    {P : O → Prop}
    (hop : ∀ (k : ℕ) {x y}, P x → x<y → y<c →
      IndexLevel B k y →
      (∀ z, x<z → z<y → ¬ IndexLevel B k z) → P y)
    {i r : O} (aligned : ∀ k, unit k∣i) (small : r<ω^(ω:O))
    (ic : i+r≤cap) (start : P (E i)) : P (E (i+r)) := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at small
  obtain ⟨q,hq⟩ := small
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  exact remainder_for Einc enum cc hop k (aligned k) (by simpa only [unit,eq] using hq) ic start

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames.level_on_index
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames.reachable_of_index

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames.relative_index_run

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames.macro_reachable_of_index

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteNames.macro_relative_index_run
