import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbNorm
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitWf

/-!
# Iterates of a small level

J : L_d[W] → L_δ[V] is elementary with J κ' = κ, V and W are normal at δ and d. `code_iff`: "y is the graph of a function on κⁿ" is one formula. `itD_iff`, `lg_iff`: **that a bounded statement on finitely many functions
holds for almost all tuples is one formula on the graphs**, the same for all levels.

`exists_into`: so there is, for each linear order I, a map Φ of the iterate of (L_d[W], ∈, W) along I into the iterate of (L_δ[V], ∈, V) along I that keeps the truth of the bounded formulas. `wf_down`: **if the
iterate of (L_δ[V], ∈, V) along I is well-founded, so is that of (L_d[W], ∈, W).**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Formulas -/

theorem UF.fin {n : ℕ} : ∀ {k : ℕ} {Q : Fin k → LvR.{u} n}, (∀ i, UF n (Q i)) → UF n fun V δ x => ∀ i, Q i V δ x
  | 0, _, _ => UF.false.not.congr fun _ _ _ _ => ⟨fun _ => id, fun _ i => i.elim0⟩
  | _+1, _, h => ((h 0).and (UF.fin fun i => h i.succ)).congr fun _ _ _ _ => Fin.forall_fin_succ

/-- "The set of the z with Q(x, z) is large." -/
def Qa {m : ℕ} (Q : LvR.{u} (m+1)) : LvR.{u} m := fun V δ x => ∃ Y : Lev V δ, Y.1 ∈ V ∧ ∀ z : Lev V δ, z.1 ∈ Y.1 → Q V δ (Fin.snoc x z)

/-- n times. -/
def Qan {m : ℕ} : ∀ n : ℕ, LvR.{u} (m+n) → LvR.{u} m
  | 0, Q => Q
  | n+1, Q => Qan n (Qa (m := m+n) Q)

theorem UF.qa {m : ℕ} {Q : LvR.{u} (m+1)} (h : UF (m+1) Q) : UF m (Qa Q) := by
  refine UF.ex (Q := fun V δ x (Y : Lev V δ) => Y.1 ∈ V ∧ ∀ z : Lev V δ, z.1 ∈ Y.1 → Q V δ (Fin.snoc x z)) ((UF.big _).and ?_)
  refine UF.all (Q := fun V δ (x : Fin (m+1) → Lev V δ) (z : Lev V δ) => z.1 ∈ (x (Fin.last m)).1 → Q V δ (Fin.snoc (Fin.init x) z)) ((UF.mem (Fin.last (m+1)) (Fin.last m).castSucc).imp ?_)
  refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (m+1)) : Fin (m+1) → Fin (m+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.init]

theorem UF.qan {m : ℕ} : ∀ {n : ℕ} {Q : LvR.{u} (m+n)}, UF (m+n) Q → UF m (Qan n Q)
  | 0, _, h => h
  | n+1, Q, h => UF.qan (m := m) (n := n) (Q := Qa (m := m+n) Q) (UF.qa (m := m+n) h)

/-- "y is the graph of a function on kⁿ", y and k the two variables. -/
def FnQ (n : ℕ) : LvR.{u} 2 := fun V δ x => (∀ s : Fin n → Lev V δ, (∀ i, (s i).1 ∈ (x 1).1) → ∃ u a : Lev V δ, u.1 = ztup (fun i => (s i).1) ∧ ZFSet.pair u.1 a.1 ∈ (x 0).1 ∧
    ∀ a' : Lev V δ, ZFSet.pair u.1 a'.1 ∈ (x 0).1 → a'.1 = a.1) ∧
  ∀ z : Lev V δ, z.1 ∈ (x 0).1 → ∃ s : Fin n → Lev V δ, (∀ i, (s i).1 ∈ (x 1).1) ∧ ∃ u a : Lev V δ, u.1 = ztup (fun i => (s i).1) ∧ z.1 = ZFSet.pair u.1 a.1

theorem uf_fnQ (n : ℕ) : UF.{u} 2 (FnQ n) := by
  refine UF.and ?_ ?_
  · refine (UF.allN (n := 2) n (Q := fun V δ x => (∀ i : Fin n, (x (Fin.natAdd 2 i)).1 ∈ (x (Fin.castAdd n 1)).1) → ∃ u a : Lev V δ, u.1 = ztup (fun i : Fin n => (x (Fin.natAdd 2 i)).1) ∧
      ZFSet.pair u.1 a.1 ∈ (x (Fin.castAdd n 0)).1 ∧ ∀ a' : Lev V δ, ZFSet.pair u.1 a'.1 ∈ (x (Fin.castAdd n 0)).1 → a'.1 = a.1) ((UF.fin fun i => UF.mem _ _).imp ?_)).congr fun V δ _ x => ?_
    · refine UF.ex (Q := fun V δ x (u : Lev V δ) => ∃ a : Lev V δ, u.1 = ztup (fun i : Fin n => (x (Fin.natAdd 2 i)).1) ∧
        ZFSet.pair u.1 a.1 ∈ (x (Fin.castAdd n 0)).1 ∧ ∀ a' : Lev V δ, ZFSet.pair u.1 a'.1 ∈ (x (Fin.castAdd n 0)).1 → a'.1 = a.1) ?_
      refine UF.ex (Q := fun V δ (x : Fin (2+n+1) → Lev V δ) (a : Lev V δ) => (x (Fin.last _)).1 = ztup (fun i : Fin n => (x (Fin.natAdd 2 i).castSucc).1) ∧
        ZFSet.pair (x (Fin.last _)).1 a.1 ∈ (x (Fin.castAdd n 0).castSucc).1 ∧ ∀ a' : Lev V δ, ZFSet.pair (x (Fin.last _)).1 a'.1 ∈ (x (Fin.castAdd n 0).castSucc).1 → a'.1 = a.1) ?_
      refine (UF.tup (Fin.last _).castSucc fun i : Fin n => (Fin.natAdd 2 i).castSucc.castSucc).and ((UF.at (Fin.castAdd n 0).castSucc.castSucc (Fin.last _).castSucc (Fin.last _)).and ?_)
      exact UF.all (Q := fun V δ (x : Fin (2+n+1+1) → Lev V δ) (a' : Lev V δ) => ZFSet.pair (x (Fin.last _).castSucc).1 a'.1 ∈ (x (Fin.castAdd n 0).castSucc.castSucc).1 → a'.1 = (x (Fin.last _)).1)
        ((UF.at (Fin.castAdd n 0).castSucc.castSucc.castSucc (Fin.last _).castSucc.castSucc (Fin.last _)).imp (UF.eq (Fin.last _) (Fin.last _).castSucc))
    · simp only [Fin.append_right, Fin.append_left]
  · refine UF.all (Q := fun V δ x (z : Lev V δ) => z.1 ∈ (x 0).1 → ∃ s : Fin n → Lev V δ, (∀ i, (s i).1 ∈ (x 1).1) ∧ ∃ u a : Lev V δ, u.1 = ztup (fun i => (s i).1) ∧ z.1 = ZFSet.pair u.1 a.1)
      ((UF.mem (Fin.last 2) (0 : Fin 2).castSucc).imp ?_)
    refine (UF.exN (n := 3) n (Q := fun V δ x => (∀ i : Fin n, (x (Fin.natAdd 3 i)).1 ∈ (x (Fin.castAdd n (1 : Fin 2).castSucc)).1) ∧ ∃ u a : Lev V δ, u.1 = ztup (fun i : Fin n => (x (Fin.natAdd 3 i)).1) ∧
      (x (Fin.castAdd n (Fin.last 2))).1 = ZFSet.pair u.1 a.1) ((UF.fin fun i => UF.mem _ _).and ?_)).congr fun V δ _ x => ?_
    · refine UF.ex (Q := fun V δ x (u : Lev V δ) => ∃ a : Lev V δ, u.1 = ztup (fun i : Fin n => (x (Fin.natAdd 3 i)).1) ∧ (x (Fin.castAdd n (Fin.last 2))).1 = ZFSet.pair u.1 a.1) ?_
      refine UF.ex (Q := fun V δ (x : Fin (3+n+1) → Lev V δ) (a : Lev V δ) => (x (Fin.last _)).1 = ztup (fun i : Fin n => (x (Fin.natAdd 3 i).castSucc).1) ∧
        (x (Fin.castAdd n (Fin.last 2)).castSucc).1 = ZFSet.pair (x (Fin.last _)).1 a.1) ?_
      exact (UF.tup (Fin.last _).castSucc fun i : Fin n => (Fin.natAdd 3 i).castSucc.castSucc).and (UF.pair _ (Fin.last _).castSucc (Fin.last _))
    · simp only [Fin.append_right, Fin.append_left]; rfl

/-- "T holds for the values of the functions x_i, i < k, at the tuples with the indices ρ i." -/
def ValQ {k N : ℕ} {n : Fin k → ℕ} (ρ : ∀ i, Fin (n i) → Fin N) (T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop) : LvR.{u} (k+N) := fun V δ x =>
  ∃ w : Fin k → Lev V δ, (∀ i, ∃ u : Lev V δ, u.1 = ztup (fun j => (x (Fin.natAdd k (ρ i j))).1) ∧ ZFSet.pair u.1 (w i).1 ∈ (x (Fin.castAdd N i)).1) ∧ T (ZV V) fun i => (w i).1

theorem uf_valQ {k N : ℕ} {n : Fin k → ℕ} (ρ : ∀ i, Fin (n i) → Fin N) {T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (hT : Bd k T) : UF (k+N) (ValQ ρ T) := by
  refine (UF.exN (n := k+N) k (Q := fun V δ x => (∀ i, ∃ u : Lev V δ, u.1 = ztup (fun j => (x (Fin.castAdd k (Fin.natAdd k (ρ i j)))).1) ∧ ZFSet.pair u.1 (x (Fin.natAdd (k+N) i)).1 ∈ (x (Fin.castAdd k (Fin.castAdd N i))).1) ∧
    T (ZV V) fun i => (x (Fin.natAdd (k+N) i)).1) (UF.and (UF.fin fun i => ?_) ?_)).congr fun V δ _ x => ?_
  · exact UF.ex (Q := fun V δ x (u : Lev V δ) => u.1 = ztup (fun j => (x (Fin.castAdd k (Fin.natAdd k (ρ i j)))).1) ∧ ZFSet.pair u.1 (x (Fin.natAdd (k+N) i)).1 ∈ (x (Fin.castAdd k (Fin.castAdd N i))).1)
      ((UF.tup (Fin.last _) fun j => (Fin.castAdd k (Fin.natAdd k (ρ i j))).castSucc).and (UF.at _ (Fin.last _) _))
  · exact (UF.bd hT).rename _
  · simp only [ValQ, Fin.append_right, Fin.append_left]

/-! ### Largeness -/

section Iterated
variable {Ω : Type u} [LinearOrder Ω]

/-- Iterated largeness of a set of n-tuples. -/
def itD (M : Measured Ω) : ∀ n : ℕ, Set (Fin n → Ω) → Prop
  | 0, R => Fin.elim0 ∈ R
  | n+1, R => itD M n {s | {x | sn s x ∈ R} ∈ M.D}

theorem ae_itD (M : Measured Ω) {I : Type u} [LinearOrder I] : ∀ {n : ℕ} {R : Set (Fin n → Ω)}, R ∈ M.rel n → ∀ {b : Fin n → I}, StrictMono b → (M.ae {s : I → Ω | s ∘ b ∈ R} ↔ itD M n R)
  | 0, R, _, b, _ => by
    have e (s : I → Ω) : s ∘ b = Fin.elim0 := Subsingleton.elim _ _
    simp only [e, itD]
    exact ⟨fun h => by obtain ⟨s, hs⟩ := M.ae_ne h; exact hs, fun h => ae_of_forall _ fun _ => h⟩
  | n+1, R, hR, b, hb => by
    have h1 := ae_itD M (I := I) (M.amen hR) (b := b ∘ Fin.castSucc) (hb.comp Fin.strictMono_castSucc)
    refine Iff.trans ?_ h1
    have := M.ae_last (I := I) hR (a := b ∘ Fin.castSucc) (i := b (Fin.last n)) fun k => hb (Fin.castSucc_lt_last k)
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) this
    ext s
    rw [mem_setOf_eq, mem_setOf_eq]
    exact iff_of_eq (congrArg (· ∈ R) (sn_comp s b).symm)

end Iterated

section One
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- The structure of the functions in L_δ[V]. -/
noncomputable abbrev inn : Measured (Iio c) := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2

/-- A point of κ as an element of the level. -/
noncomputable def zp (V : Set ZFSet.{u}) (x : Iio c) : Lev V (typeLT A) := ⟨(place x.1).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ _)⟩

/-- κ as an element of the level. -/
noncomputable def zk (V : Set ZFSet.{u}) (c : A) : Lev V (typeLT A) := ⟨(place c).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ _)⟩

theorem mem_zk {z : ZFSet.{u}} : z ∈ (zk V c).1 ↔ ∃ x : Iio c, z = (zp V x).1 := mem_kap

/-- Largeness in terms of V. -/
theorem d_iff {P : Set (Iio c)} {Q : Lev V (typeLT A) → Prop} (e : ∀ x : Iio c, x ∈ P ↔ Q (zp V x)) :
    P ∈ (inn hE H).D ↔ ∃ Y : Lev V (typeLT A), Y.1 ∈ V ∧ ∀ z : Lev V (typeLT A), z.1 ∈ Y.1 → Q z := by
  constructor
  · rintro ⟨Y, h1, h2, h3⟩
    refine ⟨⟨_, (numb_lev H.sub hE Y).mp h2⟩, h3, fun z hz => ?_⟩
    obtain ⟨x, hx, k⟩ := mem_oim.mp hz
    have : z = zp V x := Subtype.ext k
    rw [this]; exact (e x).mp (h1 hx)
  · rintro ⟨⟨Y, hY⟩, h1, h2⟩
    have k := of_sub (H.sub Y h1)
    refine ⟨{x | (place x.1).toZFSet ∈ Y}, fun x hx => (e x).mpr (h2 _ hx), (numb_lev H.sub hE _).mpr (by rwa [k]), ?_⟩
    change os _ _ ∈ V
    rwa [k]

/-- **Iterated largeness is one formula.** -/
theorem itD_iff {m : ℕ} : ∀ {n : ℕ} {R : Set (Fin n → Iio c)} {Q : LvR.{u} (m+n)} {p : Fin m → Lev V (typeLT A)}, (∀ s, s ∈ R ↔ Q V (typeLT A) (Fin.append p fun i => zp V (s i))) →
    (itD (inn hE H) n R ↔ Qan n Q V (typeLT A) p)
  | 0, R, Q, p, e => by
    have k : (Fin.append p fun i : Fin 0 => zp V ((Fin.elim0 : Fin 0 → Iio c) i)) = p := by
      rw [Subsingleton.elim (fun i : Fin 0 => zp V ((Fin.elim0 : Fin 0 → Iio c) i)) Fin.elim0, Fin.append_elim0]; rfl
    exact (e Fin.elim0).trans (iff_of_eq (congrArg (Q V (typeLT A)) k))
  | n+1, R, Q, p, e => by
    refine itD_iff (m := m) (n := n) (Q := Qa (m := m+n) Q) fun s => ?_
    refine d_iff hE H (Q := fun z => Q V (typeLT A) (Fin.snoc (Fin.append p fun i => zp V (s i)) z : Fin (m+n+1) → _)) fun x => (e _).trans (iff_of_eq (congrArg _ ?_))
    rw [← append_last]
    refine congrArg (Fin.append p) (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- y is the graph of f. -/
def IsCode {n : ℕ} (y : Lev V (typeLT A)) (f : (Fin n → Iio c) → ZFSet.{u}) : Prop := ∀ z, z ∈ y.1 ↔ ∃ s, z = ZFSet.pair (otup (pl c s)) (f s)

theorem IsCode.sfun {n : ℕ} {y : Lev V (typeLT A)} {f : (Fin n → Iio c) → ZFSet.{u}} (h : IsCode y f) : SFun V f := ⟨y.1, y.2, h⟩

theorem IsCode.at {n : ℕ} {y : Lev V (typeLT A)} {f : (Fin n → Iio c) → ZFSet.{u}} (h : IsCode y f) (s : Fin n → Iio c) (a : ZFSet.{u}) :
    ZFSet.pair (ztup fun i => (zp V (s i)).1) a ∈ y.1 ↔ a = f s := by
  rw [h]
  constructor
  · rintro ⟨s', e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
    have : pl c s = pl c s' := otup_inj e1
    rw [e2, pl_inj this]
  · rintro rfl; exact ⟨s, rfl⟩

theorem IsCode.val {n : ℕ} {y : Lev V (typeLT A)} {f : (Fin n → Iio c) → ZFSet.{u}} (h : IsCode y f) (s : Fin n → Iio c) : f s ∈ Lev V (typeLT A) :=
  right_mem (lev_transitive _) (lev_transitive _ _ y.2 _ ((h.at s _).mpr rfl))

include hE in
theorem tup_lev (c : A) {n : ℕ} (s : Fin n → Lev V (typeLT A)) : ztup (fun i => (s i).1) ∈ Lev V (typeLT A) := ztup_mem (hE.closed (pos_type c)).limit fun i => (s i).2

include hE in
/-- **The graphs of functions are given by one formula.** -/
theorem code_iff {n : ℕ} (y : Lev V (typeLT A)) : FnQ n V (typeLT A) ![y, zk V c] ↔ ∃ f : (Fin n → Iio c) → ZFSet.{u}, IsCode y f := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u a h3 h4 h5 using fun s : Fin n → Iio c => h1 (fun i => zp V (s i)) fun i => mem_zk.mpr ⟨s i, rfl⟩
    refine ⟨fun s => (a s).1, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨s, hs, u', a', e1, e2⟩ := h2 ⟨z, lev_transitive _ _ y.2 _ hz⟩ hz
      choose t ht using fun i => mem_zk.mp (hs i)
      have e2 : z = ZFSet.pair u'.1 a'.1 := e2
      have eu : u'.1 = (u t).1 := by rw [e1, h3]; exact congrArg ztup (funext ht)
      refine ⟨t, ?_⟩
      have := h5 t a' (by rw [← eu, ← e2]; exact hz)
      rw [e2, this, eu, h3]; rfl
    · rintro ⟨s, rfl⟩
      have := h4 s
      rw [h3] at this; exact this
  · rintro ⟨f, hf⟩
    refine ⟨fun s hs => ?_, fun z hz => ?_⟩
    · choose t ht using fun i => mem_zk.mp (hs i)
      have e : (fun i => (s i).1) = fun i => (zp V (t i)).1 := funext ht
      refine ⟨⟨_, tup_lev hE c s⟩, ⟨f t, hf.val t⟩, rfl, ?_, fun a' ha' => ?_⟩
      · change ZFSet.pair (ztup _) _ ∈ y.1
        rw [e]; exact (hf.at t _).mpr rfl
      · replace ha' : ZFSet.pair (ztup fun i => (s i).1) a'.1 ∈ y.1 := ha'
        rw [e] at ha'; exact (hf.at t _).mp ha'
    · obtain ⟨t, e⟩ := (hf _).mp hz
      exact ⟨fun i => zp V (t i), fun i => mem_zk.mpr ⟨t i, rfl⟩, ⟨_, tup_lev hE c _⟩, ⟨f t, hf.val t⟩, rfl, e⟩

include hE in
theorem val_iff {k N : ℕ} {n : Fin k → ℕ} (ρ : ∀ i, Fin (n i) → Fin N) (T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop) {y : Fin k → Lev V (typeLT A)} {f : ∀ i, (Fin (n i) → Iio c) → ZFSet.{u}}
    (hf : ∀ i, IsCode (y i) (f i)) (s : Fin N → Iio c) : ValQ ρ T V (typeLT A) (Fin.append y fun i => zp V (s i)) ↔ T (ZV V) fun i => f i (s ∘ ρ i) := by
  simp only [ValQ, Fin.append_right, Fin.append_left]
  constructor
  · rintro ⟨w, h1, h2⟩
    have : (fun i => (w i).1) = fun i => f i (s ∘ ρ i) := funext fun i => by
      obtain ⟨u, e, k⟩ := h1 i
      rw [e] at k; exact ((hf i).at (s ∘ ρ i) _).mp k
    exact this ▸ h2
  · intro h
    exact ⟨fun i => ⟨_, (hf i).val (s ∘ ρ i)⟩, fun i => ⟨⟨_, tup_lev hE c _⟩, rfl, ((hf i).at (s ∘ ρ i) _).mpr rfl⟩, h⟩

/-- **A bounded statement on functions, for almost all points, is one formula on the graphs.** -/
theorem lg_iff {I : Type u} [LinearOrder I] {k N : ℕ} {n : Fin k → ℕ} (ρ : ∀ i, Fin (n i) → Fin N) {T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (hT : Bd k T) {y : Fin k → Lev V (typeLT A)}
    {f : ∀ i, (Fin (n i) → Iio c) → ZFSet.{u}} (hf : ∀ i, IsCode (y i) (f i)) {b : Fin N → I} (hb : StrictMono b) :
    Lg hE H I {s | T (ZV V) fun i => f i (s ∘ b ∘ ρ i)} ↔ Qan N (ValQ ρ T) V (typeLT A) y := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  obtain ⟨φ, e⟩ := hT
  obtain rfl : T = fun S x => φ.Sat S x := funext fun S => funext fun x => propext (e S x)
  refine (ae_itD (inn hE H) (R := {t | φ.Sat (ZV V) fun i => f i (t ∘ ρ i)}) ?_ hb).trans (itD_iff hE H fun s => (val_iff hE ρ (fun S x => φ.Sat S x) hf s).symm)
  exact sfun_rel hV hE (fun i => (hf i).sfun.reindex hV hE m (ρ i)) (Q := φ.Sat (ZV V)) fun b => φ.dl b

end One

/-! ### The map between the iterates -/

/-- Finitely many tuples from I are parts of one increasing tuple. -/
theorem increasing_common {I : Type u} [LinearOrder I] {k : ℕ} {n : Fin k → ℕ} (a : ∀ i, Fin (n i) → I) : ∃ (N : ℕ) (b : Fin N → I) (ρ : ∀ i, Fin (n i) → Fin N), StrictMono b ∧ ∀ i, a i = b ∘ ρ i := by
  classical
  let S : Finset I := Finset.univ.biUnion fun i => Finset.univ.image (a i)
  have hS (i) (j) : a i j ∈ range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  choose ρ hρ using hS
  exact ⟨S.card, S.orderEmbOfFin rfl, ρ, (S.orderEmbOfFin rfl).strictMono, fun i => funext fun j => (hρ i j).symm⟩

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {A' : Type u} [LinearOrder A'] [WellFoundedLT A'] {c' : A'} {W : Set ZFSet.{u}} (hE' : Ample (typeLT A')) (H' : NormalAt W (place c') (typeLT A'))
variable {J : Lev W (typeLT A') → Lev V (typeLT A)} (h : EMap W (typeLT A') V (typeLT A) J) (hk : J (zk W c') = zk V c)
include h hk hE hE'

/-- Graphs go to graphs. -/
theorem EMap.code {n : ℕ} {y : Lev W (typeLT A')} {f : (Fin n → Iio c') → ZFSet.{u}} (hf : IsCode y f) : ∃ g : (Fin n → Iio c) → ZFSet.{u}, IsCode (J y) g := by
  refine (code_iff hE (J y)).mp ?_
  have := (h.uf (hE'.closed (pos_type c')).limit (hE.closed (pos_type c)).limit (uf_fnQ n) _).mp ((code_iff hE' y).mpr ⟨f, hf⟩)
  have e : (fun i => J (![y, zk W c'] i)) = ![J y, zk V c] := funext (Fin.forall_fin_two.mpr ⟨rfl, hk⟩)
  rwa [e] at this

variable (I : Type u) [LinearOrder I]

/-- **The map of the iterates.** It keeps the truth of the bounded formulas. -/
theorem exists_into : ∃ Φ : SIter hE' H' I → SIter hE H I, (∀ (k : ℕ) (φ : Fm k) (p : Fin k → SIter hE' H' I), φ.Sat (siterS hE' H' I) p ↔ φ.Sat (siterS hE H I) fun i => Φ (p i)) ∧
    (∀ x : Lev W (typeLT A'), Φ (SIter.cst hE' H' I x) = SIter.cst hE H I (J x)) ∧ ∀ i, Φ (SIter.pt hE' H' i) = SIter.pt hE H i := by
  -- each function has an image
  have ex (F : SName c' W I) : ∃ (n : ℕ) (a : Fin n → I) (y : Lev W (typeLT A')) (f : (Fin n → Iio c') → ZFSet.{u}) (g : (Fin n → Iio c) → ZFSet.{u}), IsCode y f ∧ IsCode (J y) g ∧ F.1 = fun s => f (s ∘ a) := by
    obtain ⟨n, f, a, ⟨y, hy, k⟩, e⟩ := F.2
    obtain ⟨g, hg⟩ := h.code hE hE' hk (y := ⟨y, hy⟩) k
    exact ⟨n, a, ⟨y, hy⟩, f, g, k, hg, e⟩
  -- any two images agree on bounded formulas
  have key {k : ℕ} {T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (hT : Bd k T) {n : Fin k → ℕ} (a : ∀ i, Fin (n i) → I) {y : Fin k → Lev W (typeLT A')} {f : ∀ i, (Fin (n i) → Iio c') → ZFSet.{u}}
      {g : ∀ i, (Fin (n i) → Iio c) → ZFSet.{u}} (hf : ∀ i, IsCode (y i) (f i)) (hg : ∀ i, IsCode (J (y i)) (g i)) :
      Lg hE' H' I {s | T (ZV W) fun i => f i (s ∘ a i)} ↔ Lg hE H I {s | T (ZV V) fun i => g i (s ∘ a i)} := by
    obtain ⟨N, b, ρ, hb, e⟩ := increasing_common a
    simp only [e]
    refine (lg_iff hE' H' ρ hT hf hb).trans (Iff.trans ?_ (lg_iff hE H ρ hT hg hb).symm)
    exact h.uf (hE'.closed (pos_type c')).limit (hE.closed (pos_type c)).limit (UF.qan (uf_valQ ρ hT)) y
  choose n a y f g hf hg eF using ex
  let G (F : SName c' W I) : SName c V I := ⟨fun s => g F (s ∘ a F), n F, g F, a F, (hg F).sfun, rfl⟩
  have keyG {k : ℕ} {T : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (hT : Bd k T) (F : Fin k → SName c' W I) :
      Lg hE' H' I {s | T (ZV W) fun i => (F i).1 s} ↔ Lg hE H I {s | T (ZV V) fun i => (G (F i)).1 s} := by
    have := key hT (fun i => a (F i)) (fun i => hf (F i)) (fun i => hg (F i))
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) this
    ext s
    exact iff_of_eq (congrArg _ (funext fun i => congrFun (eF (F i)) s))
  let Φ : SIter hE' H' I → SIter hE H I := Quotient.lift (fun F => SIter.cl hE H (G F)) fun F F' e =>
    (cl_eq hE H).mpr ((keyG (T := fun S x => x 0 = x 1) (Bd.eq ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) ![F, F']).mp e)
  -- the image does not depend on the choice
  have val (F : SName c' W I) {n' : ℕ} (a' : Fin n' → I) {y' : Lev W (typeLT A')} {f' : (Fin n' → Iio c') → ZFSet.{u}} {g' : (Fin n' → Iio c) → ZFSet.{u}} (h1 : IsCode y' f') (h2 : IsCode (J y') g')
      (e : F.1 = fun s => f' (s ∘ a')) (F' : SName c V I) (e' : F'.1 = fun s => g' (s ∘ a')) : Φ (SIter.cl hE' H' F) = SIter.cl hE H F' := by
    refine (cl_eq hE H).mpr ?_
    have := (key (T := fun S x => x 0 = x 1) (k := 2) (Bd.eq ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) (n := fun i => if i = 0 then n F else n')
      (fun i => if hi : i = 0 then fun j => a F (Fin.cast (by simp [hi]) j) else fun j => a' (Fin.cast (by simp [hi]) j)) (y := ![y F, y']) (f := fun i => if hi : i = 0 then fun s => f F fun j => s (Fin.cast (by simp [hi]) j) else fun s => f' fun j => s (Fin.cast (by simp [hi]) j))
      (g := fun i => if hi : i = 0 then fun s => g F fun j => s (Fin.cast (by simp [hi]) j) else fun s => g' fun j => s (Fin.cast (by simp [hi]) j))
      (Fin.forall_fin_two.mpr ⟨hf F, h1⟩) (Fin.forall_fin_two.mpr ⟨hg F, h2⟩)).mp (ae_of_forall _ fun s => (congrFun (eF F) s).symm.trans (congrFun e s))
    refine AE.mono this fun s hs => ?_
    exact (show g F (s ∘ a F) = g' (s ∘ a') from hs).trans (congrFun e' s).symm
  refine ⟨Φ, fun k φ p => ?_, fun x => ?_, fun i => ?_⟩
  · choose F hF using fun i => exists_cl hE' H' (p i)
    obtain rfl : (fun i => SIter.cl hE' H' (F i)) = p := funext hF
    exact (los hE' H' φ F).trans ((keyG (T := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩ F).trans (los hE H φ fun i => G (F i)).symm)
  · -- constants
    obtain ⟨y0, m0, k0⟩ := sfun_const₀ (c := c') hE' x.2
    obtain ⟨g0, k1⟩ := h.code hE hE' hk (y := ⟨y0, m0⟩) k0
    have e : g0 Fin.elim0 = (J x).1 := by
      have h1 : UF.{u} 2 fun V δ v => ∃ u : Lev V δ, u.1 = ∅ ∧ ZFSet.pair u.1 (v 1).1 ∈ (v 0).1 :=
        UF.ex (Q := fun V δ v (u : Lev V δ) => u.1 = ∅ ∧ ZFSet.pair u.1 (v 1).1 ∈ (v 0).1) ((UF.empty (Fin.last 2)).and (UF.at (0 : Fin 3) (Fin.last 2) 1))
      obtain ⟨u, e1, e2⟩ := (h.uf (hE'.closed (pos_type c')).limit (hE.closed (pos_type c)).limit h1 ![⟨y0, m0⟩, x]).mp ⟨⟨_, tup_lev hE' c' (Fin.elim0 : Fin 0 → _)⟩, rfl,
        (IsCode.at (y := ⟨y0, m0⟩) k0 (Fin.elim0 : Fin 0 → Iio c') _).mpr rfl⟩
      rw [e1] at e2
      exact ((k1.at (Fin.elim0 : Fin 0 → Iio c) _).mp e2).symm
    refine val _ (y' := ⟨y0, m0⟩) (f' := fun _ => x.1) Fin.elim0 k0 k1 rfl _ (funext fun s => ?_)
    exact e.symm.trans (congrArg g0 (Subsingleton.elim _ _))
  · -- the points
    obtain ⟨y0, m0, k0⟩ := sfun_coord ((normalAt_iff hE').mp H').1 hE' ((normalAt_iff hE').mp H').2 (0 : Fin 1)
    obtain ⟨g0, k1⟩ := h.code hE hE' hk (y := ⟨y0, m0⟩) k0
    have e (t : Fin 1 → Iio c) : g0 t = (place (t 0).1).toZFSet := by
      have h1 : UF.{u} 2 fun V δ v => ∀ x : Lev V δ, x.1 ∈ (v 1).1 → ZFSet.pair x.1 x.1 ∈ (v 0).1 :=
        UF.all (Q := fun V δ v (x : Lev V δ) => x.1 ∈ (v 1).1 → ZFSet.pair x.1 x.1 ∈ (v 0).1) ((UF.mem (Fin.last 2) (1 : Fin 3)).imp (UF.at (0 : Fin 3) (Fin.last 2) (Fin.last 2)))
      have h2 := (h.uf (hE'.closed (pos_type c')).limit (hE.closed (pos_type c)).limit h1 ![⟨y0, m0⟩, zk W c']).mp fun x hx => by
        obtain ⟨t, e⟩ := mem_zk.mp hx
        rw [e]
        exact (IsCode.at (y := ⟨y0, m0⟩) k0 (fun _ : Fin 1 => t) _).mpr rfl
      have h3 := h2 (zp V (t 0)) (by change _ ∈ (J (zk W c')).1; rw [hk]; exact mem_zk.mpr ⟨_, rfl⟩)
      have h4 := (k1.at (fun _ : Fin 1 => t 0) _).mp h3
      have : t = fun _ => t 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [this]; exact h4.symm
    exact val _ (y' := ⟨y0, m0⟩) (f' := fun s => (place (s 0).1).toZFSet) (fun _ => i) k0 k1 rfl _ (funext fun s => (e (s ∘ fun _ => i)).symm)

/-- **Well-foundedness goes down.** -/
theorem wf_down (wf : WellFounded (SIter.mem hE H I)) : WellFounded (SIter.mem hE' H' I) := by
  obtain ⟨Φ, h1, -⟩ := exists_into hE H hE' H' h hk I
  exact Subrelation.wf (fun {p q} k => (h1 2 (.mem 0 1) ![p, q]).mp k) (InvImage.wf Φ wf)

end Two

end LogicUnity.CrossRepo.MainCoitPart
