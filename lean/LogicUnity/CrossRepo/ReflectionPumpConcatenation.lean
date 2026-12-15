import LogicUnity.CrossRepo.ReflectionLiteralGameTypes
import LogicUnity.CrossRepo.ReflectionSignedIntervalSums
import LogicUnity.CrossRepo.ReflectionNativeOpenTranslation

/-! At each prescribed depth, a cofinal sequence of aligned cuts
pumps the native open diagram down to one bounded powered chart. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpConcatenation

open Ordinal Order TaggedSumGame VaryingSumGame
open AllFiniteScales PoweredCuts LiteralGameTypes TripleGameTypes SignedIntervalSums NativeOpenTranslation
open FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
open OrdinalSplitGame (unit unit_succ unit_succ_limit)
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

theorem unpointed_transport {X Y X' Y' : Type*} [LT X] [LT Y] [LT X'] [LT Y']
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {T : List X' → ℕ → Prop} {W : List Y' → ℕ → Prop}
    (a : RowIso R T) (b : RowIso S W) {d : ℕ}
    (g : Game R S d Fin.elim0 Fin.elim0) : Game T W d Fin.elim0 Fin.elim0 := by
  apply game_pullback (symmIso a) (symmIso b)
  have e₁ : a.equiv.symm ∘ (Fin.elim0 : Fin 0 → X')=Fin.elim0 := by funext i; exact Fin.elim0 i
  have e₂ : b.equiv.symm ∘ (Fin.elim0 : Fin 0 → Y')=Fin.elim0 := by funext i; exact Fin.elim0 i
  change Game R S _ (a.equiv.symm ∘ Fin.elim0) (b.equiv.symm ∘ Fin.elim0)
  rwa [e₁,e₂]

theorem trans_game {X Y Z : Type*} [LT X] [LT Y] [LT Z]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} {T : List Z → ℕ → Prop}
    {d n : ℕ} {a : Fin n → X} {b : Fin n → Y} {c : Fin n → Z}
    (g : Game R S d a b) (h : Game S T d b c) : Game R T d a c := by
  have ao {d n} {a : Fin n → X} {b : Fin n → Y} {c : Fin n → Z}
      (g : Game R S d a b) (h : Game S T d b c) : Atomic R T a c :=
    ⟨fun i j => (g.atomic.1 i j).trans (h.atomic.1 i j),
      fun i j => (g.atomic.2.1 i j).trans (h.atomic.2.1 i j),
      fun k l ids => (g.atomic.2.2 k l ids).trans (h.atomic.2.2 k l ids)⟩
  induction d generalizing n with
  | zero => exact ao g h
  | succ d ih =>
    refine ⟨ao g h,?_,?_⟩
    · intro x
      obtain ⟨y,gg⟩ := g.2.1 x
      obtain ⟨z,hh⟩ := h.2.1 y
      exact ⟨z,ih gg hh⟩
    · intro z
      obtain ⟨y,hh⟩ := h.2.2 z
      obtain ⟨x,gg⟩ := g.2.2 y
      exact ⟨x,ih gg hh⟩

theorem symm_game {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (g : Game R S d a b) : Game S R d b a := by
  have ao {d n} {a : Fin n → X} {b : Fin n → Y}
      (g : Game R S d a b) : Atomic S R b a :=
    ⟨fun i j => (g.atomic.1 i j).symm,fun i j => (g.atomic.2.1 i j).symm,
      fun k l ids => (g.atomic.2.2 k l ids).symm⟩
  induction d generalizing n with
  | zero => exact ao g
  | succ d ih =>
    refine ⟨ao g,?_,?_⟩
    · intro y; obtain ⟨x,g⟩ := g.2.2 y; exact ⟨x,ih g⟩
    · intro x; obtain ⟨y,g⟩ := g.2.1 x; exact ⟨y,ih g⟩

theorem refl_game {X : Type*} [LT X] (R : List X → ℕ → Prop)
    (d : ℕ) {n : ℕ} (a : Fin n → X) : Game R R d a a := by
  have ao {n} (v : Fin n → X) : Atomic R R v v :=
    ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  induction d generalizing n with
  | zero => exact ao _
  | succ d ih =>
    exact ⟨ao _,fun x => ⟨x,ih _⟩,fun x => ⟨x,ih _⟩⟩

noncomputable def natPartition (c : O) (f : ℕ → O) (zero : f 0=0) (mon : StrictMono f)
    (bound : ∀ i, f i≤c) (cof : ∀ z<c, ∃ i, z<f (i+1))
    (nc : ∀ i {a b}, a<f i → PairAtSomeScale a b → b<f i) : Partition ℕ c where
  lo := f
  hi i := f (i+1)
  upper i := bound _
  separated i j ij := mon.monotone ij
  covers z zc := by
    classical
    refine ⟨Nat.find (cof z zc),?_,Nat.find_spec (cof z zc)⟩
    cases eq : Nat.find (cof z zc) with
    | zero => rw [zero]; exact zero_le
    | succ k =>
      have kn : k < Nat.find (cof z zc) := by rw [eq]; omega
      exact le_of_not_gt (Nat.find_min (cof z zc) kn)
  no_cross := nc

noncomputable def cuts (h : ℕ → ℕ) (m : ℕ) : ℕ → O
  | 0 => 0
  | j+1 => powered (h j) m

theorem cuts_mono {h : ℕ → ℕ} (hh : StrictMono h) (m : ℕ) : StrictMono (cuts h m) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact (width_pos _).trans_le (powered_ge_width _ _)
  | succ n => exact powered_lt (hh (Nat.lt_succ_self _))

noncomputable def cofinalPartition (h : ℕ → ℕ) (hh : StrictMono h) (m : ℕ) :
    Partition ℕ limit := by
  apply natPartition limit (cuts h m) rfl (cuts_mono hh m)
  · intro i
    cases i with
    | zero => exact zero_le
    | succ i => exact (powered_lt_limit _ _).le
  · intro z zc
    obtain ⟨n,hn⟩ := AllFiniteScales.cut_cofinal zc
    rw [UniformScaleExact.finite_cut_formula] at hn
    have ge : ∀ k, k≤h k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact (Nat.succ_le_succ ih).trans (hh (Nat.lt_succ_self _))
    exact ⟨n+1,hn.trans_le ((width_mono (ge (n+1))).trans (powered_ge_width _ _))⟩
  · intro i a b small pair
    cases i with
    | zero => exact ((not_lt_of_ge zero_le) small).elim
    | succ i => exact powered_no_cross small pair

noncomputable def cofinalFiberIso (h : ℕ → ℕ) (hh : StrictMono h) (m i : ℕ) :
    RowIso (OpenRows (powered (h i) m)) (FiberRows (cofinalPartition h hh m) i) := by
  cases i with
  | zero =>
    let e := shiftedChart (d:=0) (u:=powered (h 0) m)
      (fun z zc _ _ last => exact_below_limit (zc.trans (powered_lt_limit _ _)) last)
      (fun z _ zc _ _ last => exact_below_limit
        (zc.trans (by rw [zero_add]; exact powered_lt_limit _ _)) last)
      (fun a b => by simp)
    change RowIso (OpenRows (powered (h 0) m)) (IntervalRows 0 (powered (h 0) m))
    exact Eq.mp (congrArg (fun t => RowIso (OpenRows (powered (h 0) m)) (IntervalRows 0 t)) (zero_add _)) e
  | succ j =>
    have ha := powered_add (m:=m) (hh (Nat.lt_succ_self j))
    have cap : powered (h j) m+powered (h (j+1)) m<limit := by rw [ha]; exact powered_lt_limit _ _
    let e := shiftedChart (d:=powered (h j) m) (u:=powered (h (j+1)) m)
      (fun z zc _ _ last => exact_below_limit (zc.trans (powered_lt_limit _ _)) last)
      (fun z _ zc _ _ last => exact_below_limit
        (zc.trans cap) last)
      (powered_pair _ _)
    change RowIso (OpenRows (powered (h (j+1)) m)) (IntervalRows (powered (h j) m) (powered (h (j+1)) m))
    exact Eq.mp (congrArg (fun z => RowIso (OpenRows (powered (h (j+1)) m))
      (IntervalRows (powered (h j) m) z)) ha) e

/-- A finite multiple of the powered cut is still an aligned limit
at every lower scale. Larger endpoints absorb the whole cut. -/
theorem periodic_alignment {k h : ℕ} (kh : k≤h) (m : ℕ) {i : ℕ} (ip : 0 < i) :
    ∃ r, IsSuccLimit r ∧ powered h m*(i:O)=width k*r := by
  obtain ⟨r,rl,eq⟩ := powered_alignment kh m
  refine ⟨r*(i:O),?_,by rw [eq,mul_assoc]⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ip)
  rw [Nat.cast_succ,mul_add,mul_one]
  exact isSuccLimit_add _ rl

theorem periodic_lt_next (h m i : ℕ) : powered h m*(i:O)<width (h+1) := by
  have p := (width_pos h).trans_le (powered_ge_width h m)
  have lt := (isNormal_mul_right p).strictMono (natCast_lt_omega0 i)
  have cap : powered h m*ω=powered h (m+1) := by
    unfold powered
    rw [mul_assoc,←unit_succ]
  exact (lt.trans_eq cap).trans (powered_before_next _ _)

theorem periodic_pair (h m i : ℕ) (ip : 0 < i) (a b : O) :
    PairAtSomeScale (powered h m*(i:O)+a) (powered h m*(i:O)+b) ↔ PairAtSomeScale a b := by
  let d := powered h m*(i:O)
  have ha {k : ℕ} {q : O} (kh : h<k) (pos : 0<q) : d+width k*q=width k*q :=
    LimitTailShift.width_absorb ((periodic_lt_next h m i).trans_le (width_mono kh)) pos
  have coord {k : ℕ} (kh : k≤h) : ∃ j, d=grid k j := by
    obtain ⟨r,rl,eq⟩ := periodic_alignment kh m ip
    exact ⟨r,by rw [grid,two_absorb rl,←eq]⟩
  constructor
  · rintro ⟨k,j,hx,hz⟩
    rcases lt_or_ge h k with big|small
    · have lo : d+low k j=low k j := ha big (zero_le.trans_lt (lt_add_one _))
      have hi : d+high k j=high k j := ha big
        (zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ)<2 by decide))))
      exact ⟨k,j,(isNormal_add_right d).strictMono.injective (hx.trans lo.symm),
        (isNormal_add_right d).strictMono.injective (hz.trans hi.symm)⟩
    · obtain ⟨s,eq⟩ := coord small
      change d+a=low k j at hx; change d+b=high k j at hz
      rw [eq] at hx hz
      obtain ⟨q,lo,hi⟩ := (translated_pair_iff le_rfl s (le_self_add : grid k s ≤ grid k s+a)).mp
        ⟨j,hx,hz⟩
      exact ⟨k,q,(isNormal_add_right _).strictMono.injective lo,
        (isNormal_add_right _).strictMono.injective hi⟩
  · rintro ⟨k,j,rfl,rfl⟩
    rcases lt_or_ge h k with big|small
    · exact ⟨k,j,ha big (zero_le.trans_lt (lt_add_one _)),
        ha big (zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ)<2 by decide))))⟩
    · obtain ⟨s,eq⟩ := coord small
      change PairAtSomeScale (d+low k j) (d+high k j)
      rw [eq]
      exact ⟨k,s+j,low_translate _ _ _,high_translate _ _ _⟩

theorem periodic_no_cross (h m i : ℕ) (ip : 0 < i) {a b : O}
    (sa : a<powered h m*(i:O)) (pair : PairAtSomeScale a b) : b<powered h m*(i:O) := by
  obtain ⟨k,j,rfl,rfl⟩ := pair
  have kh : k≤h := by
    by_contra! big
    have top : width k≤low k j := by
      simpa only [low,mul_one] using (isNormal_mul_right (width_pos k)).strictMono.monotone
        (show (1:O)≤2*j+1 from le_add_self)
    exact (not_lt_of_ge ((periodic_lt_next h m i).le.trans ((width_mono big).trans top))) sa
  obtain ⟨r,rl,eq⟩ := periodic_alignment kh m ip
  rw [eq,low] at sa
  have lt := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp sa
  have q := rl.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num] at q
  rw [high,eq]
  exact (isNormal_mul_right (width_pos k)).strictMono q

theorem periodic_cap (h m : ℕ) : powered h m*ω=powered h (m+1) := by
  unfold powered
  rw [mul_assoc,←unit_succ]

noncomputable def periodicPartition (h m : ℕ) : Partition ℕ (powered h m*ω) := by
  have p := (width_pos h).trans_le (powered_ge_width h m)
  apply natPartition _ (fun i => powered h m*(i:O)) (by rw [Nat.cast_zero,mul_zero])
    ((isNormal_mul_right p).strictMono.comp (fun a b ab => by exact_mod_cast ab))
  · intro i
    exact (isNormal_mul_right p).strictMono.monotone (natCast_lt_omega0 i).le
  · intro z zl
    obtain ⟨q,ql,zq⟩ := ((isNormal_mul_right p).lt_iff_exists_lt isSuccLimit_omega0).mp zl
    obtain ⟨i,hi⟩ := lt_omega0.mp ql
    refine ⟨i,zq.trans ?_⟩
    apply (isNormal_mul_right p).strictMono
    rw [hi,Nat.cast_succ]
    exact lt_add_one _
  · intro i a b al pair
    by_cases ip : 0 < i
    · exact periodic_no_cross _ _ _ ip al pair
    · have eq : i=0 := by omega
      subst i
      simp at al

noncomputable def periodicFiberIso (h m i : ℕ) :
    RowIso (OpenRows (powered h m)) (FiberRows (periodicPartition h m) i) := by
  let d : O := powered h m*(i:O)
  have eq : d+powered h m=powered h m*((i+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add,mul_one]
  have shift : ∀ a b, PairAtSomeScale (d+a) (d+b) ↔ PairAtSomeScale a b := by
    by_cases ip : 0 < i
    · exact periodic_pair _ _ _ ip
    · have e : i=0 := by omega
      simp [d,e]
  have cap : d+powered h m<limit := by
    rw [eq]
    exact (periodic_lt_next h m (i+1)).trans (width_lt_limit (h+1))
  let e := shiftedChart (d:=d) (u:=powered h m)
    (fun z zc _ _ last => exact_below_limit (zc.trans (powered_lt_limit _ _)) last)
    (fun z _ zc _ _ last => exact_below_limit (zc.trans cap) last)
    shift
  change RowIso (OpenRows (powered h m)) (IntervalRows d (powered h m*((i+1:ℕ):O)))
  exact Eq.mp (congrArg (fun z => RowIso (OpenRows (powered h m)) (IntervalRows d z)) eq) e


theorem pump_to_chart (d : ℕ) :
    ∃ h : ℕ, Game (OpenRows limit) (OpenRows (powered h (d+2))) d Fin.elim0 Fin.elim0 := by
  let m := d+2
  obtain ⟨h,hh,col⟩ := cofinal_colour (m:=m) (d:=d)
  let a := cofinalPartition h hh m
  let b := periodicPartition (h 0) m
  have games (i : ℕ) : Game (FiberRows a i) (FiberRows b i) d Fin.elim0 Fin.elim0 :=
    unpointed_transport (cofinalFiberIso h hh m i) (periodicFiberIso (h 0) m i)
      (game_of_colour (open_rows_determined (powered_lt_limit _ _).le)
        (open_rows_determined (powered_lt_limit _ _).le) (col i))
  have g := unpointed_transport
    (partitionIso a (fun _ zc _ _ last => exact_below_limit zc last))
    (partitionIso b (fun _ zc _ _ last => exact_below_limit
      (zc.trans (periodic_cap (h 0) m ▸ powered_lt_limit (h 0) (m+1))) last))
    (unpointed games)
  have pw : Game (OpenRows (powered (h 0) m)) (OpenRows (powered (h 0) m*ω))
      d Fin.elim0 Fin.elim0 := by
    have gg := powered_game (h 0) d omega0_pos
      (by rw [←unit_succ]; exact unit_succ_limit (d+3))
      (by rw [←unit_succ]; exact (power_lt_rho _).le)
    change Game (OpenRows (width (h 0)*unit (d+3)))
      (OpenRows ((width (h 0)*unit (d+3))*ω)) d Fin.elim0 Fin.elim0
    rwa [mul_assoc]
  exact ⟨h 0,trans_game g (symm_game pw)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpConcatenation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpConcatenation.pump_to_chart
