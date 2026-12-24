import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisRank

/-!
# The definable part over a set of parameters, from the truth relation

`uf_evv`: a program is one formula in all levels. `ChG N s₀ Y`: each member of Y comes from s₀ by adding elements of N at the end. `sp_iff`: **an element of L_d[V] is definable from k, p and finitely many members of N iff for some program c, some Y ∈ L_d[V]
with `ChG N s₀ Y`, s₀ = ((∅, k), p), and some s ∈ Y it is the only x such that c is true at (s, x).** So the definable part is defined with bounded quantifiers from the truth relation of L_d[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff)
open Sam (Sp dfS_sub)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

theorem pair_ne {a b : ZFSet.{u}} : ZFSet.pair a b ≠ ∅ := fun e => by
  have : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
  rw [e] at this; exact ZFSet.notMem_empty _ this

theorem vt_snoc' {X : Set ZFSet.{u}} {n : ℕ} (v : Fin n → X) (x : X) : vt (fun i => ((Fin.snoc v x : Fin (n+1) → X) i).1) = ZFSet.pair (vt fun i => (v i).1) x.1 := by
  rw [← Tru.vt_snoc]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- **A program is one formula in all levels.** -/
theorem uf_evv : ∀ (p : Pg) (n : ℕ), UF.{u} n fun V δ w => ev V (lz V δ) p (vt fun i => (w i).1)
  | .bot, _ => UF.false
  | .eq, 0 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, e⟩ => pair_ne (Eq.symm e)
  | .eq, 1 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, e⟩ => pair_ne (pair_iff.mp e).1.symm
  | .eq, n+2 => (UF.eq (Fin.last n)↟ (Fin.last (n+1))).congr fun V δ _ w => by
    constructor
    · rintro ⟨y, a, e⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      exact (pair_iff.mp e1).2.trans e2.symm
    · intro e; exact ⟨_, _, pair_iff.mpr ⟨pair_iff.mpr ⟨rfl, e⟩, rfl⟩⟩
  | .mem, 0 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, _, e, _⟩ => pair_ne (Eq.symm e)
  | .mem, 1 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, _, e, _⟩ => pair_ne (pair_iff.mp e).1.symm
  | .mem, n+2 => (UF.mem (Fin.last n)↟ (Fin.last (n+1))).congr fun V δ _ w => by
    constructor
    · rintro ⟨y, a, b, e, h⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      have e3 := (pair_iff.mp e1).2
      rw [← e2, ← e3] at h; exact h
    · intro e; exact ⟨_, _, _, pair_iff.mpr ⟨pair_iff.mpr ⟨rfl, rfl⟩, rfl⟩, e⟩
  | .big, 0 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, e, _⟩ => pair_ne (Eq.symm e)
  | .big, n+1 => (UF.big (Fin.last n)).congr fun V δ _ w => by
    constructor
    · rintro ⟨y, a, e, h⟩
      have e2 := (pair_iff.mp e).2
      rw [← e2] at h; exact h
    · intro e; exact ⟨_, _, rfl, e⟩
  | .skip p, 0 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, _, e, _⟩ => pair_ne (Eq.symm e)
  | .skip p, 1 => UF.false.congr fun V δ _ w => iff_false_intro fun ⟨_, _, _, e, _⟩ => pair_ne (pair_iff.mp e).1.symm
  | .skip p, n+2 => ((uf_evv p (n+1)).rename (Fin.snoc (fun i : Fin n => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun V δ _ w => by
    have e0 : vt (fun i => ((w ∘ (Fin.snoc (fun i : Fin n => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))) i).1) = ZFSet.pair (vt fun i : Fin n => (w i↟↟).1) (w (Fin.last _)).1 := by
      rw [← vt_snoc' (fun i : Fin n => w i↟↟)]
      refine congrArg _ (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [e0]
    constructor
    · rintro ⟨y, a, b, e, h⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      have e3 := (pair_iff.mp e1).1
      rw [← e2, ← e3] at h; exact h
    · intro e; exact ⟨_, _, _, pair_iff.mpr ⟨pair_iff.mpr ⟨rfl, rfl⟩, rfl⟩, e⟩
  | .imp p q, n => (uf_evv p n).imp (uf_evv q n)
  | .all p, n => (UF.all (Q := fun V δ (w : Fin n → Lev V δ) (a : Lev V δ) => ev V (lz V δ) p (ZFSet.pair (vt fun i => (w i).1) a.1)) ((uf_evv p (n+1)).congr fun V δ _ w => by
      rw [← vt_snoc', Fin.snoc_init_self])).congr fun V δ _ w =>
    ⟨fun h a => h a.1 ((mem_lz V δ).mpr a.2), fun h a ha => h ⟨a, (mem_lz V δ).mp ha⟩⟩

/-! ### Stacks -/

/-- Each member of Y is s₀, or a member of Y with one more entry from N. -/
def ChG (N : Set ZFSet.{u}) (s0 Y : ZFSet.{u}) : Prop := ∀ s ∈ Y, s = s0 ∨ ∃ s' ∈ Y, ∃ a ∈ N, s = ZFSet.pair s' a

section Part
variable {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d)
include hd

theorem ins_mem {Y s : ZFSet.{u}} (hY : Y ∈ Lev V d) (hs : s ∈ Lev V d) : ∃ Y' ∈ Lev V d, ∀ z, z ∈ Y' ↔ z ∈ Y ∨ z = s := by
  have gen : ∀ x ∈ Lev V d, ∃ b < d, x ∈ Lev V b := fun x hx => by
    rw [lev_limit hd] at hx
    simpa only [mem_iUnion, mem_Iio, exists_prop] using hx
  obtain ⟨b1, l1, m1⟩ := gen Y hY
  obtain ⟨b2, l2, m2⟩ := gen s hs
  have n1 : Y ∈ Lev V (max b1 b2) := lev_mono (le_max_left _ _) m1
  have n2 : s ∈ Lev V (max b1 b2) := lev_mono (le_max_right _ _) m2
  obtain ⟨y, hy, e⟩ := Dl.cut (V := V) (a := max b1 b2) (Q := fun z => z ∈ Y ∨ z = s) ((Dl.memc n1 0).or (Dl.eqc n2 0))
  refine ⟨y, lev_mono (hd.succ_lt (max_lt l1 l2)).le hy, fun z => (e z).trans (and_iff_right_of_imp ?_)⟩
  rintro (h | rfl)
  · exact lev_transitive (V := V) _ _ n1 _ h
  · exact n2

variable (k p : Lev V d) {N : Set ZFSet.{u}}

/-- k, p and then a. -/
def ap {m : ℕ} (a : Fin m → Lev V d) : Fin (2+m) → Lev V d := Fin.append ![k, p] a

omit hd in
theorem ap_snoc {m : ℕ} (a : Fin (m+1) → Lev V d) : ap k p a = (Fin.snoc (ap k p (Fin.init a)) (a (Fin.last m)) : Fin (2+m+1) → Lev V d) := by
  rw [ap, ap, ← append_last, Fin.snoc_init_self]

omit hd in
theorem vt_ap {m : ℕ} (a : Fin (m+1) → Lev V d) : (vt fun i => (ap k p a i).1) = ZFSet.pair (vt fun i => (ap k p (Fin.init a) i).1) (a (Fin.last m)).1 :=
  (congrArg (fun w : Fin (2+m+1) → Lev V d => vt fun i => (w i).1) (ap_snoc k p a)).trans (vt_snoc' (ap k p (Fin.init a)) _)

theorem stack_mem : ∀ {m : ℕ} (a : Fin m → Lev V d), (∀ i, (a i).1 ∈ N) → ∃ Y ∈ Lev V d, (vt fun i => (ap k p a i).1) ∈ Y ∧ ChG N (vt ![k.1, p.1]) Y
  | 0, a, _ => by
    have e0 : (vt fun i => (ap k p a i).1) = vt ![k.1, p.1] := congrArg _ (funext fun i => by
      have : ap k p a = ![k, p] := by rw [ap, Subsingleton.elim a Fin.elim0, Fin.append_elim0]; rfl
      rw [this]; fin_cases i <;> rfl)
    obtain ⟨Y, hY, e⟩ := ins_mem hd (V := V) (Y := ∅) (s := vt ![k.1, p.1]) (by simpa using (ord_mem (V := V) d 0).mpr hd.bot_lt) (Tru.vt_lev hd _ fun i => by fin_cases i; exacts [k.2, p.2])
    refine ⟨Y, hY, (e _).mpr (.inr e0), fun s hs => .inl (((e s).mp hs).resolve_left (ZFSet.notMem_empty _))⟩
  | m+1, a, h => by
    obtain ⟨Y, hY, m1, c⟩ := stack_mem (Fin.init a) fun i => h i↟
    have e0 : (vt fun i => (ap k p a i).1) = ZFSet.pair (vt fun i => (ap k p (Fin.init a) i).1) (a (Fin.last m)).1 := vt_ap k p a
    obtain ⟨Y', hY', e⟩ := ins_mem hd hY (s := vt fun i => (ap k p a i).1) (Tru.vt_lev hd (n := 2+(m+1)) _ fun i => (ap k p a i).2)
    refine ⟨Y', hY', (e _).mpr (.inr rfl), fun s hs => ?_⟩
    rcases (e s).mp hs with h1 | rfl
    · refine (c s h1).imp id ?_
      rintro ⟨s', h2, a, h3, h4⟩; exact ⟨s', (e _).mpr (.inl h2), a, h3, h4⟩
    · exact .inr ⟨_, (e _).mpr (.inl m1), _, h _, e0⟩

omit hd in
theorem of_stack (NL : N ⊆ Lev V d) {Y : ZFSet.{u}} (c : ChG N (vt ![k.1, p.1]) Y) : ∀ s ∈ Y, ∃ (m : ℕ) (a : Fin m → Lev V d), (∀ i, (a i).1 ∈ N) ∧ s = vt fun i => (ap k p a i).1 := by
  have key : ∀ o : Ordinal.{u}, ∀ s ∈ Y, s.rank = o → ∃ (m : ℕ) (a : Fin m → Lev V d), (∀ i, (a i).1 ∈ N) ∧ s = vt fun i => (ap k p a i).1 := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
    rintro s hs rfl
    rcases c s hs with rfl | ⟨s', h1, a, h2, rfl⟩
    · refine ⟨0, Fin.elim0, fun i => i.elim0, congrArg _ (funext fun i => ?_)⟩
      have : ap k p (Fin.elim0 : Fin 0 → Lev V d) = ![k, p] := by rw [ap, Fin.append_elim0]; rfl
      rw [this]; fin_cases i <;> rfl
    · obtain ⟨m, b, h3, h4⟩ := ih _ Tru.rk_pair.1 s' h1 rfl
      refine ⟨m+1, Fin.snoc b ⟨a, NL h2⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using h2
        · simpa using h3 i
      · refine Eq.trans ?_ (vt_ap k p _).symm
        rw [Fin.init_snoc, Fin.snoc_last, h4]
  exact fun s hs => key _ s hs rfl

/-- **The definable part, with bounded quantifiers.** -/
theorem sp_iff (NL : N ⊆ Lev V d) (ne : N.Nonempty) {x : ZFSet.{u}} (hx : x ∈ Lev V d) : x ∈ Sp {y : Lev V d | y = k ∨ y = p ∨ y.1 ∈ N} ↔
    ∃ c : Pg, ∃ Y ∈ Lev V d, ∃ s ∈ Y, ChG N (vt ![k.1, p.1]) Y ∧ ∀ x' ∈ Lev V d, ev V (lz V d) c (ZFSet.pair s x') ↔ x' = x := by
  constructor
  · rintro ⟨m, q, hq, h⟩
    obtain ⟨n0, hn⟩ := ne
    have ch (i : Fin m) : ∃ (r : Fin (2+m)) (a : Lev V d), a.1 ∈ N ∧ ∀ a' : Fin m → Lev V d, a' i = a → q i = ap k p a' r := by
      rcases hq i with e | e | e
      · exact ⟨Fin.castAdd m 0, ⟨n0, NL hn⟩, hn, fun a' _ => by rw [ap, Fin.append_left]; exact e⟩
      · exact ⟨Fin.castAdd m 1, ⟨n0, NL hn⟩, hn, fun a' _ => by rw [ap, Fin.append_left]; exact e⟩
      · exact ⟨Fin.natAdd 2 i, q i, e, fun a' h => by rw [ap, Fin.append_right, h]⟩
    choose r a ha hr using ch
    obtain ⟨_, φ, hφ⟩ := dfS_sub hd (q := ap k p a) r (fun i => hr i a rfl) h
    obtain ⟨c, hc⟩ := Tru.exists_pg _ φ
    obtain ⟨Y, hY, m1, cY⟩ := stack_mem hd k p a ha
    refine ⟨c, Y, hY, _, m1, cY, fun x' hx' => ?_⟩
    rw [← vt_snoc' (ap k p a) ⟨x', hx'⟩]
    exact (hc V (Lev V d) (lz V d) (fun z => mem_lz V d) _).trans ((hφ ⟨x', hx'⟩).trans Subtype.ext_iff)
  · rintro ⟨c, Y, hY, s, hs, cY, h⟩
    obtain ⟨m, a, ha, rfl⟩ := of_stack k p NL cY s hs
    obtain ⟨φ, hφ⟩ := uf_evv.{u} c (2+m+1)
    refine ⟨2+m, ap k p a, fun i => ?_, hx, φ, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [ap, Fin.append_left]; fin_cases i
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · rw [ap, Fin.append_right]; exact .inr (.inr (ha i))
    · refine (hφ V d hd _).symm.trans ?_
      refine (iff_of_eq (congrArg (ev V (lz V d) c) (vt_snoc' (ap k p a) z))).trans ?_
      exact (h z.1 z.2).trans ⟨fun e => Subtype.ext e, fun e => congrArg (fun y : Lev V d => y.1) e⟩

end Part

end Dis
end LogicUnity.CrossRepo.MainCoitPart
