import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemEnum
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapSmall

/-!
# One formula that recognises the levels

V is a family of subsets of κ. `Nms N t d o g G`: t, d, o are ordinals that are good for the names, g is the hierarchy of sets of ordinals below t, and G is
the function from names a < d to sets. `exists_nmF`: this is given by one formula in all transitive sets that have a certificate for t. (The function G is found
by its values: membership between values is given by the hierarchy, and each element of a value is a value.)

`exists_levF`: **a bounded formula Θ(y, d, κ, w), the same for all κ, V, δ**, such that
- if Θ(y, d, κ, w), then w is transitive, d is an ordinal and an element of w, y ∈ L_d[V] and all elements of L_d[V] are elements of w;
- for each ample δ > κ there are arbitrarily large d < δ with one w ∈ L_δ[V] for all y ∈ L_d[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg
local postfix:max "↟" => Fin.castSucc

/-! ### The predicate of a class of sets of ordinals, in terms of V -/

/-- The parts below κ of the sets of ordinals in X are in X. -/
def Cut' (κ : Ordinal.{u}) (X : Set ZFSet.{u}) : Prop := ∀ x ∈ X, (∀ w ∈ x, w.IsOrdinal) → ∃ s ∈ X, ∀ w, w ∈ s ↔ w ∈ x ∧ w ∈ κ.toZFSet

theorem lev_cut' (V : Set ZFSet.{u}) (κ σ : Ordinal.{u}) : Cut' κ (Lev V σ) := fun x hx o => by
  exact lev_part hx fun w hw => ⟨_, (o w hw).toZFSet_rank_eq⟩

theorem exists_cls : ∀ (n : ℕ) (φ : F n) (m : ℕ) (ρ : Fin n → Fin m) (k : Fin m), ∃ ψ : F m, ∀ (V : Set ZFSet.{u}) (κ : Ordinal.{u}) (X : Set ZFSet.{u}), Trans' X →
    Cut' κ X → ∀ w : Fin m → X, (w k).1 = κ.toZFSet → (In' V X ψ w ↔ In' (cls (low κ V)) X φ (w ∘ ρ)) := by
  refine Rel.formula_ind (fun n m ρ k => ⟨bot', fun V κ X _ _ w _ => Iff.rfl⟩) (fun n i j m ρ k => ⟨eq' (ρ i) (ρ j), fun V κ X _ _ w _ => Iff.rfl⟩)
    (fun n i j m ρ k => ⟨mem' (ρ i) (ρ j), fun V κ X _ _ w _ => Iff.rfl⟩) (fun n i m ρ k => ?_) (fun n φ ψ a b m ρ k => ?_) fun n φ a m ρ k => ?_
  · refine ⟨and' (all' fun z => imp' (mem' z (ρ i)↟) (ordF z)) (ex' fun s => and' (big' s) (all' fun z => iff' (mem' z s↟) (and' (mem' z (ρ i)↟↟) (mem' z k↟↟)))),
      fun V κ X t cu w hk => ?_⟩
    have e1 : In' V X (and' (all' fun z => imp' (mem' z (ρ i)↟) (ordF z)) (ex' fun s => and' (big' s) (all' fun z => iff' (mem' z s↟)
        (and' (mem' z (ρ i)↟↟) (mem' z k↟↟))))) w ↔ (∀ z : X, z.1 ∈ (w (ρ i)).1 → z.1.IsOrdinal) ∧ ∃ s : X, s.1 ∈ V ∧ ∀ z : X, z.1 ∈ s.1 ↔ z.1 ∈ (w (ρ i)).1 ∧ z.1 ∈ κ.toZFSet := by
      simp only [in_and, in_all, in_imp, in_mem, in_ex, tr_ordF t, Fin.snoc_last, Fin.snoc_castSucc]
      refine and_congr_right fun _ => exists_congr fun s => and_congr ?_ (forall_congr' fun z => ?_)
      · exact iff_of_eq (congrArg (fun z : X => z.1 ∈ V) (Fin.snoc_last (α := fun _ => X) _ _))
      · refine (tr_iff _ _ _ _ _).trans (iff_congr ?_ ((in_and _ _ _).trans ?_))
        · exact (in_mem _ _ _).trans (by simp only [Fin.snoc_last, Fin.snoc_castSucc])
        · refine and_congr ((in_mem _ _ _).trans ?_) ((in_mem _ _ _).trans ?_) <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, hk]
    refine e1.trans ?_
    change _ ↔ (w (ρ i)).1 ∈ cls (low κ V)
    obtain ⟨x, hx⟩ := w (ρ i)
    constructor
    · rintro ⟨h1, ⟨s, hs⟩, h2, h3⟩
      have o (z) (hz : z ∈ x) : ∃ a : Ordinal.{u}, a.toZFSet = z := ⟨_, (h1 ⟨z, t _ hx _ hz⟩ hz).toZFSet_rank_eq⟩
      have := os_part (κ := κ) o (y := s) fun z => ⟨fun h => (h3 ⟨z, t _ hs _ h⟩).mp h, fun h => (h3 ⟨z, t _ hx _ h.1⟩).mpr h⟩
      exact ⟨show os κ _ ∈ V by rw [this]; exact h2, o⟩
    · rintro ⟨h1, o⟩
      have o' (z) (hz : z ∈ x) : z.IsOrdinal := by obtain ⟨a, rfl⟩ := o z hz; exact ZFSet.isOrdinal_toZFSet a
      obtain ⟨s, hs, k⟩ := cu x hx o'
      have := os_part (κ := κ) o k
      have h1 : os κ _ ∈ V := h1
      rw [this] at h1
      exact ⟨fun z hz => o' _ hz, ⟨s, hs⟩, h1, fun z => k z⟩
  · obtain ⟨α, hα⟩ := a m ρ k
    obtain ⟨β, hβ⟩ := b m ρ k
    exact ⟨imp' α β, fun V κ X t cu w hk => imp_congr (hα V κ X t cu w hk) (hβ V κ X t cu w hk)⟩
  · obtain ⟨α, hα⟩ := a (m+1) (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1)) k↟
    refine ⟨all' fun _ => α, fun V κ X t cu w hk => (tr_all _ _ _ _).trans (Iff.trans (forall_congr' fun y => ?_) (tr_all _ _ _ _).symm)⟩
    refine (hα V κ X t cu _ (by rw [Fin.snoc_castSucc]; exact hk)).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### The function from names to sets -/

/-- t, d, o are good, g is the hierarchy below t, and G is the function from names to sets. -/
def Nms (N : Set (Set Ordinal.{u})) (t d o g G : ZFSet.{u}) : Prop := ∃ T D O : Ordinal.{u}, LimC T ∧ D < T ∧ Ready N T D O ∧ t = T.toZFSet ∧ d = D.toZFSet ∧
  o = O.toZFSet ∧ g = graph pairRule N T ∧ ∀ z, z ∈ G ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D O a)

/-- The function is found by its values. -/
theorem names_unique {N : Set (Set Ordinal.{u})} {D O : Ordinal.{u}} {G : ZFSet.{u}} (h1 : ∀ a < D, ∃ z, ZFSet.pair a.toZFSet z ∈ G)
    (h2 : ∀ p ∈ G, ∃ a < D, ∃ z, p = ZFSet.pair a.toZFSet z)
    (h4 : ∀ a < D, ∀ z, ZFSet.pair a.toZFSet z ∈ G → ∀ y ∈ z, ∃ b < D, ZFSet.pair b.toZFSet y ∈ G)
    (h5 : ∀ a < D, ∀ b < D, ∀ z y, ZFSet.pair a.toZFSet z ∈ G → ZFSet.pair b.toZFSet y ∈ G → (y ∈ z ↔ Bin N D O 0 b a)) :
    ∀ z, z ∈ G ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D O a) := by
  have key : ∀ x : ZFSet.{u}, ∀ a < D, nam N D O a = x → ∀ z, ZFSet.pair a.toZFSet z ∈ G → z = x := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      rintro a ha rfl z hz
      ext y
      constructor
      · intro hy
        obtain ⟨b, hb, kb⟩ := h4 a ha z hz y hy
        have m : nam N D O b ∈ nam N D O a := (h5 a ha b hb z y hz kb).mp hy
        rw [ih _ m b hb rfl y kb]; exact m
      · intro hy
        obtain ⟨b, hb, -, -, rfl⟩ := mem_nam.mp hy
        obtain ⟨y', hy'⟩ := h1 b hb
        have := ih _ hy b hb rfl y' hy'
        subst this
        exact (h5 a ha b hb z _ hz hy').mpr hy
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha, y, rfl⟩ := h2 z hz
    exact ⟨a, ha, by rw [key _ a ha rfl y hz]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy⟩ := h1 a ha
    rwa [← key _ a ha rfl y hy]

/-- G is a function on d; its values are sets of values; membership between values is given by β. -/
noncomputable def valF {n : ℕ} (β : F 6) (t d o g G : Fin n) : F n :=
  and' (all' fun a => imp' (mem' a d↟) (ex' fun z => atF G↟↟ a↟ z)) (and' (all' fun p => imp' (mem' p G↟) (ex' fun a => and' (mem' a d↟↟) (ex' fun z => pairF p↟↟ a↟ z)))
    (and' (all' fun a => imp' (mem' a d↟) (all' fun z => imp' (atF G↟↟ a↟ z) (all' fun y => imp' (mem' y z↟) (ex' fun b => and' (mem' b d↟↟↟↟) (atF G↟↟↟↟ b y↟)))))
      (all' fun a => imp' (mem' a d↟) (all' fun b => imp' (mem' b d↟↟) (all' fun z => all' fun y => imp' (atF G↟↟↟↟ a↟↟↟ z↟) (imp' (atF G↟↟↟↟ b↟↟ y)
        (iff' (mem' y z↟) (Rel.sub.{u+1} β ![t↟↟↟↟, g↟↟↟↟, d↟↟↟↟, o↟↟↟↟, b↟↟, a↟↟↟]))))))))

theorem tr_valF {V X : Set ZFSet.{u}} (t' : Trans' X) {n : ℕ} (β : F 6) (t d o g G : Fin n) (v : Fin n → X) : In' V X (valF.{u} β t d o g G) v ↔
    (∀ a : X, a.1 ∈ (v d).1 → ∃ z : X, ZFSet.pair a.1 z.1 ∈ (v G).1) ∧ (∀ p : X, p.1 ∈ (v G).1 → ∃ a : X, a.1 ∈ (v d).1 ∧ ∃ z : X, p.1 = ZFSet.pair a.1 z.1) ∧
    (∀ a : X, a.1 ∈ (v d).1 → ∀ z : X, ZFSet.pair a.1 z.1 ∈ (v G).1 → ∀ y : X, y.1 ∈ z.1 → ∃ b : X, b.1 ∈ (v d).1 ∧ ZFSet.pair b.1 y.1 ∈ (v G).1) ∧
    ∀ a : X, a.1 ∈ (v d).1 → ∀ b : X, b.1 ∈ (v d).1 → ∀ z y : X, ZFSet.pair a.1 z.1 ∈ (v G).1 → ZFSet.pair b.1 y.1 ∈ (v G).1 →
      (y.1 ∈ z.1 ↔ In' V X β ![v t, v g, v d, v o, b, a]) := by
  have key {m : ℕ} (ρ : Fin 6 → Fin m) (w : Fin m → X) : In' V X (Rel.sub.{u+1} β ρ) w ↔ In' V X β ![w (ρ 0), w (ρ 1), w (ρ 2), w (ρ 3), w (ρ 4), w (ρ 5)] :=
    (in_sub _ _ _).trans (iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl)))
  have iff'' {m : ℕ} (φ ψ : F m) (w : Fin m → X) : In' V X (iff' φ ψ) w ↔ (In' V X φ w ↔ In' V X ψ w) := tr_iff _ _ _ _ _
  simp only [valF, in_and, in_all, in_imp, in_mem, in_ex, iff'', tr_atF t', tr_pairF t', key, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val]

/-- **One formula in all transitive sets.** -/
theorem exists_nmF : ∃ χ : F 5, ∀ (N : Set (Set Ordinal.{u})) (X : Set ZFSet.{u}), Trans' X → ∀ v : Fin 5 → X,
    In' (cls N) X χ v ↔ LcX X (v 0).1 ∧ Nms N (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 := by
  obtain ⟨χr, hr⟩ := uni_ready.{u}
  obtain ⟨χb, hb⟩ := uni_bin.{u} 0
  obtain ⟨ψr, kr⟩ := exists_translation.{u} pairRule 2 χr 5 ![1, 2] 3 0
  obtain ⟨ψb, kb⟩ := exists_translation.{u} pairRule 4 χb 6 ![2, 3, 4, 5] 1 0
  refine ⟨and' (lcF 0) (and' (mem' 1 0) (and' (mem' 2 0) (and' (appF.{u} pairRule 3 0) (and' ψr (valF.{u} ψb 0 1 2 3 4))))), fun N X t v => ?_⟩
  rw [in_and, tr_lcF t]
  refine and_congr_right fun hT => ?_
  obtain ⟨T, eT, lT⟩ := hT.limC t (v 0).2
  simp only [in_and, in_mem]
  rw [tr_appF t 3 0 v eT, tr_valF t]
  -- the formula for "good"
  have R (D O : Ordinal.{u}) (hD : D < T) (hO : O < T) (e1 : (v 1).1 = D.toZFSet) (e2 : (v 2).1 = O.toZFSet) (eg : (v 3).1 = graph pairRule N T) :
      In' (cls N) X ψr v ↔ Ready N T D O :=
    (kr N t v T eT (by rw [eg]; exact graph_right _ _ _) ![⟨D, hD⟩, ⟨O, hO⟩] (Fin.forall_fin_two.mpr ⟨e1, e2⟩)).trans
      (hr ⟨(N, T), lT⟩ ![⟨D, hD⟩, ⟨O, hO⟩]).symm
  -- the formula for membership of values
  have B (D O : Ordinal.{u}) (hD : D < T) (hO : O < T) (e1 : (v 1).1 = D.toZFSet) (e2 : (v 2).1 = O.toZFSet) (eg : (v 3).1 = graph pairRule N T) (rd : Ready N T D O)
      (a b : Ordinal.{u}) (ha : a < D) (hb' : b < D) (a' b' : X) (ea : a'.1 = a.toZFSet) (eb : b'.1 = b.toZFSet) :
      In' (cls N) X ψb ![v 0, v 3, v 1, v 2, b', a'] ↔ Bin N D O 0 b a :=
    ((kb N t ![v 0, v 3, v 1, v 2, b', a'] T eT (by change Right _ _ (v 3).1 _; rw [eg]; exact graph_right _ _ _) ![⟨D, hD⟩, ⟨O, hO⟩, ⟨b, hb'.trans hD⟩, ⟨a, ha.trans hD⟩]
      (Fin.forall_fin_succ.mpr ⟨e1, Fin.forall_fin_succ.mpr ⟨e2, Fin.forall_fin_two.mpr ⟨eb, ea⟩⟩⟩)).trans
      (hb ⟨(N, T), lT⟩ ![⟨D, hD⟩, ⟨O, hO⟩, ⟨b, hb'.trans hD⟩, ⟨a, ha.trans hD⟩]).symm).trans (rd.bin 0 hb' ha)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [eT] at h1 h2
    obtain ⟨D, hD, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨O, hO, e2⟩ := Ordinal.mem_toZFSet_iff.mp h2
    have rd := (R D O hD hO e1.symm e2.symm h3).mp h4
    have up (a : Ordinal.{u}) (ha : a < D) : a.toZFSet ∈ X := t _ (v 1).2 _ (e1 ▸ zmem.mpr ha)
    have mm (a : Ordinal.{u}) (ha : a < D) : a.toZFSet ∈ (v 1).1 := e1 ▸ zmem.mpr ha
    have pr1 {a z : ZFSet.{u}} (h : ZFSet.pair a z ∈ (v 4).1) : z ∈ X := right_mem t (t _ (v 4).2 _ h)
    refine ⟨T, D, O, lT, hD, rd, eT, e1.symm, e2.symm, h3, names_unique (fun a ha => ?_) (fun p hp => ?_) (fun a ha z hz y hy => ?_) fun a ha b hb z y hz hy => ?_⟩
    · obtain ⟨z, hz⟩ := h5 ⟨_, up a ha⟩ (mm a ha); exact ⟨z, hz⟩
    · obtain ⟨a, ha, z, e⟩ := h6 ⟨p, t _ (v 4).2 _ hp⟩ hp
      rw [← e1] at ha
      obtain ⟨a', ha', ea⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact ⟨a', ha', z, by rw [ea]; exact e⟩
    · obtain ⟨b, hb, k⟩ := h7 ⟨_, up a ha⟩ (mm a ha) ⟨z, pr1 hz⟩ hz ⟨y, t _ (pr1 hz) _ hy⟩ hy
      rw [← e1] at hb
      obtain ⟨b', hb', eb⟩ := Ordinal.mem_toZFSet_iff.mp hb
      exact ⟨b', hb', by rw [eb]; exact k⟩
    · exact (h8 ⟨_, up a ha⟩ (mm a ha) ⟨_, up b hb⟩ (mm b hb) ⟨z, pr1 hz⟩ ⟨y, pr1 hy⟩ hz hy).trans (B D O hD hO e1.symm e2.symm h3 rd a b ha hb _ _ rfl rfl)
  · rintro ⟨T', D, O, -, hD, rd, eT', e1, e2, eg, kG⟩
    obtain rfl : T = T' := Ordinal.toZFSet_injective (eT.symm.trans eT')
    have hO : O < T := rd.1.2.trans hD
    have od (a : X) (ha : a.1 ∈ (v 1).1) : ∃ a' < D, a.1 = a'.toZFSet := by
      rw [e1] at ha; obtain ⟨a', h, e⟩ := Ordinal.mem_toZFSet_iff.mp ha; exact ⟨a', h, e.symm⟩
    have val {a : Ordinal.{u}} {z : ZFSet.{u}} (h : ZFSet.pair a.toZFSet z ∈ (v 4).1) : z = nam N D O a := by
      obtain ⟨a', -, e⟩ := (kG _).mp h
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective e
      rw [h2, Ordinal.toZFSet_injective h1]
    have pr1 {a z : ZFSet.{u}} (h : ZFSet.pair a z ∈ (v 4).1) : z ∈ X := right_mem t (t _ (v 4).2 _ h)
    refine ⟨by rw [eT, e1]; exact zmem.mpr hD, by rw [eT, e2]; exact zmem.mpr hO, eg, (R D O hD hO e1 e2 eg).mpr rd, fun a ha => ?_, fun p hp => ?_, fun a ha z hz y hy => ?_,
      fun a ha b hb z y hz hy => ?_⟩
    · obtain ⟨a', ha', ea⟩ := od a ha
      have := (kG _).mpr ⟨a', ha', rfl⟩
      exact ⟨⟨_, pr1 this⟩, by rw [ea]; exact this⟩
    · obtain ⟨a, ha, e⟩ := (kG _).mp hp
      have hp' := hp
      rw [e] at hp'
      have ma : a.toZFSet ∈ (v 1).1 := e1 ▸ zmem.mpr ha
      exact ⟨⟨_, t _ (v 1).2 _ ma⟩, ma, ⟨_, pr1 hp'⟩, e⟩
    · obtain ⟨a', ha', ea⟩ := od a ha
      rw [ea] at hz
      rw [val hz] at hy
      obtain ⟨b, hb, -, -, e⟩ := mem_nam.mp hy
      have mb : b.toZFSet ∈ (v 1).1 := e1 ▸ zmem.mpr hb
      exact ⟨⟨_, t _ (v 1).2 _ mb⟩, mb, (kG _).mpr ⟨b, hb, by rw [e]⟩⟩
    · obtain ⟨a', ha', ea⟩ := od a ha
      obtain ⟨b', hb', eb⟩ := od b hb
      rw [B D O hD hO e1 e2 eg rd a' b' ha' hb' a b ea eb]
      rw [ea] at hz; rw [eb] at hy
      rw [val hz, val hy]; exact Iff.rfl

/-! ### The recognising formula -/

/-- X has the parts below κ. -/
def cutF {n : ℕ} (k : Fin n) : F n :=
  all' fun x => imp' (all' fun z => imp' (mem' z x↟) (ordF z)) (ex' fun s => all' fun z => iff' (mem' z s↟) (and' (mem' z x↟↟) (mem' z k↟↟↟)))

theorem tr_cutF {V X : Set ZFSet.{u}} (t : Trans' X) {n : ℕ} (k : Fin n) (v : Fin n → X) {κ : Ordinal.{u}} (hk : (v k).1 = κ.toZFSet) :
    In' V X (cutF k) v ↔ Cut' κ X := by
  have iff'' {m : ℕ} (φ ψ : F m) (w : Fin m → X) : In' V X (iff' φ ψ) w ↔ (In' V X φ w ↔ In' V X ψ w) := tr_iff _ _ _ _ _
  simp only [cutF, Cut', in_and, in_all, in_imp, in_mem, in_ex, iff'', tr_ordF t, Fin.snoc_last, Fin.snoc_castSucc, hk]
  constructor
  · intro h x hx o
    obtain ⟨s, k⟩ := h ⟨x, hx⟩ fun z hz => o _ hz
    exact ⟨s.1, s.2, fun w => ⟨fun h => (k ⟨w, t _ s.2 _ h⟩).mp h, fun h => (k ⟨w, t _ hx _ h.1⟩).mpr h⟩⟩
  · intro h x o
    obtain ⟨s, hs, k⟩ := h x.1 x.2 fun w hw => o ⟨w, t _ x.2 _ hw⟩ hw
    exact ⟨⟨s, hs⟩, fun z => k z.1⟩

/-- **A bounded formula that recognises levels.** Variables: y, d, κ, w. -/
theorem exists_levF : ∃ Θ : Fm 4, ∀ (V : Set ZFSet.{u}) (κ : Ordinal.{u}), (∀ x ∈ V, x ⊆ κ.toZFSet) →
    (∀ y d w : ZFSet.{u}, Θ.Sat (ZV V) ![y, d, κ.toZFSet, w] → Trans' {z | z ∈ w} ∧ ∃ D T : Ordinal.{u}, d = D.toZFSet ∧ Closed D ∧ D < T ∧ T.toZFSet ∈ w ∧
      y ∈ Lev V D ∧ ∀ z ∈ Lev V D, z ∈ w) ∧
    ∀ δ, Ample δ → κ < δ → ∀ b < δ, ∃ D, b < D ∧ D < δ ∧ ∃ w ∈ Lev V δ, ∀ y ∈ Lev V D, Θ.Sat (ZV V) ![y, D.toZFSet, κ.toZFSet, w] := by
  obtain ⟨χ, hχ⟩ := exists_nmF.{u}
  obtain ⟨χ', hχ'⟩ := exists_cls.{u} 5 χ 6 Fin.castSucc (Fin.last 5)
  let ξ : F 3 := and' (cutF 2) (ex' fun t => ex' fun o => ex' fun g => ex' fun G => and' (Rel.sub.{u+1} χ' ![t↟↟↟, 1, o↟↟, g↟, G, 2]) (ex' fun a => and' (mem' a 1) (atF G↟ a 0)))
  have hξ (V : Set ZFSet.{u}) (κ : Ordinal.{u}) (X : Set ZFSet.{u}) (t : Trans' X) (y d k : X) (hk : k.1 = κ.toZFSet) : In' V X ξ ![y, d, k] ↔ Cut' κ X ∧
      ∃ T o g G : X, (LcX X T.1 ∧ Nms (low κ V) T.1 d.1 o.1 g.1 G.1) ∧ ∃ a : X, a.1 ∈ d.1 ∧ ZFSet.pair a.1 y.1 ∈ G.1 := by
    refine (in_and _ _ _).trans ((and_congr (tr_cutF t 2 _ hk) Iff.rfl).trans (and_congr_right fun cu => ?_))
    have c1 (T o g G : X) : In' V X χ' ![T, d, o, g, G, k] ↔ LcX X T.1 ∧ Nms (low κ V) T.1 d.1 o.1 g.1 G.1 :=
      (hχ' V κ X t cu ![T, d, o, g, G, k] hk).trans ((hχ (low κ V) X t _).trans Iff.rfl)
    refine (in_ex _ _).trans (exists_congr fun T => (in_ex _ _).trans (exists_congr fun o => (in_ex _ _).trans (exists_congr fun g => (in_ex _ _).trans (exists_congr fun G => ?_))))
    refine (in_and _ _ _).trans (and_congr ?_ ((in_ex _ _).trans (exists_congr fun a => (in_and _ _ _).trans (and_congr Iff.rfl (tr_atF t _ _ _ _)))))
    refine (in_sub _ _ _).trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_))) (c1 T o g G))
    fin_cases i <;> rfl
  obtain ⟨ψ, hψ⟩ := exists_rel.{u} 3 ξ 4 ![0, 1, 2] 3
  have hQ : Bd.{u+1} 4 fun S x => (∀ y, S.E y (x 3) → ∀ z, S.E z y → S.E z (x 3)) ∧ S.E (x 0) (x 3) ∧ S.E (x 1) (x 3) ∧ S.E (x 2) (x 3) ∧ ψ.Sat S x :=
    Bd.and (Bd.all ⟨3, fun _ _ => rfl⟩ (Bd.all ⟨Fin.last 4, fun _ _ => rfl⟩ (Bd.mem ⟨Fin.last 5, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩)))
      (Bd.and (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) (Bd.and (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩)
        (Bd.and (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) ⟨ψ, fun _ _ => Iff.rfl⟩)))
  obtain ⟨Θ, hΘ⟩ := hQ
  have sat (V : Set ZFSet.{u}) (κ : Ordinal.{u}) (y d w : ZFSet.{u}) : Θ.Sat (ZV V) ![y, d, κ.toZFSet, w] ↔ Trans' {z | z ∈ w} ∧ y ∈ w ∧ d ∈ w ∧ κ.toZFSet ∈ w ∧
      Cut' κ {z | z ∈ w} ∧ ∃ T o g G, (T ∈ w ∧ o ∈ w ∧ g ∈ w ∧ G ∈ w) ∧ (LcX {z | z ∈ w} T ∧ Nms (low κ V) T d o g G) ∧ ∃ a, a ∈ d ∧ ZFSet.pair a y ∈ G := by
    refine (hΘ (ZV V) ![y, d, κ.toZFSet, w]).symm.trans ?_
    refine and_congr_right fun t => and_congr_right fun hy => and_congr_right fun hd => and_congr_right fun hk => ?_
    have t : Trans' {z | z ∈ w} := t
    refine (hψ V {z | z ∈ w} ![y, d, κ.toZFSet, w] ![⟨y, hy⟩, ⟨d, hd⟩, ⟨_, hk⟩] (fun z => Iff.rfl) (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)).trans ?_
    refine (hξ V κ _ t ⟨y, hy⟩ ⟨d, hd⟩ ⟨_, hk⟩ rfl).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨T, o, g, G, h, a, h1, h2⟩; exact ⟨T.1, o.1, g.1, G.1, ⟨T.2, o.2, g.2, G.2⟩, h, a.1, h1, h2⟩
    · rintro ⟨T, o, g, G, ⟨k1, k2, k3, k4⟩, h, a, h1, h2⟩
      exact ⟨⟨T, k1⟩, ⟨o, k2⟩, ⟨g, k3⟩, ⟨G, k4⟩, h, ⟨a, t _ hd _ h1⟩, h1, h2⟩
  refine ⟨Θ, fun V κ hV => ⟨fun y d w h => ?_, fun δ hδ hκ b hb => ?_⟩⟩
  · obtain ⟨t, -, -, -, -, T, o, g, G, ⟨hT, -, -, hG⟩, ⟨-, T', D, O, l1, l2, rd, rfl, rfl, rfl, -, kG⟩, a, ha, m⟩ := (sat V κ y d w).mp h
    refine ⟨t, D, T', rfl, rd.closed, l2, hT, ?_, fun z hz => ?_⟩
    · obtain ⟨a', ha', e⟩ := (kG _).mp m
      rw [(ZFSet.pair_injective e).2, ← lev_low hV]; exact rd.into ha'
    · rw [← lev_low hV] at hz
      obtain ⟨a', ha', rfl⟩ := rd.onto hz
      exact right_mem t (t _ hG _ ((kG _).mpr ⟨a', ha', rfl⟩))
  · obtain ⟨D, O, T, h1, h2, h3, h4, rd⟩ := exists_ready (N := low κ V) hδ (max_lt hb hκ)
    obtain ⟨G, hG, kG⟩ := nam_graph hδ h4 h3 h2 rd
    have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt hκ)).limit
    have hg := graph_mem pairRule (low κ V) T
    rw [h4.1.omega_mul, lev_low hV] at hg
    have hg : graph pairRule (low κ V) T ∈ Lev V δ := lev_mono (by
      have := L.succ_lt (L.succ_lt h3)
      rw [show Order.succ (Order.succ T) = T + 2 by rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] ] at this
      exact this.le) hg
    rw [lev_low hV] at hG
    obtain ⟨a1, l1, m1⟩ := lev_lt L hg
    obtain ⟨a2, l2, m2⟩ := lev_lt L hG
    obtain ⟨σ, s1, s2, cσ⟩ := hδ.lt_closed (max_lt h3 (max_lt l1 l2))
    have Tσ : T < σ := (le_max_left _ _).trans_lt s1
    have gσ := lev_mono (V := V) (((le_max_left _ _).trans (le_max_right _ _)).trans s1.le) m1
    have Gσ := lev_mono (V := V) (((le_max_right _ _).trans (le_max_right _ _)).trans s1.le) m2
    obtain ⟨w, hw, kw⟩ := MainCoitPart.lev_set V σ
    have ew : {z | z ∈ w} = Lev V σ := Set.ext kw
    refine ⟨D, (le_max_left _ _).trans_lt h1, h2.trans h3, w, lev_mono (Order.succ_le_of_lt s2) hw, fun y hy => (sat V κ y _ w).mpr ?_⟩
    rw [ew]
    simp only [kw]
    have hy' : y ∈ Lev (cls (low κ V)) D := by rw [lev_low hV]; exact hy
    obtain ⟨a, ha, rfl⟩ := rd.onto hy'
    refine ⟨lev_transitive σ, lev_mono (h2.trans Tσ).le hy, (ord_mem _ _).mpr (h2.trans Tσ), (ord_mem _ _).mpr ((le_max_right _ _).trans_lt (h1.trans (h2.trans Tσ))),
      lev_cut' V κ σ, T.toZFSet, O.toZFSet, _, G, ⟨(ord_mem _ _).mpr Tσ, (ord_mem _ _).mpr (rd.1.2.trans (h2.trans Tσ)), gσ, Gσ⟩,
      ⟨lcX_lev hV cσ.limit h4 Tσ, T, D, O, h4, h2, rd, rfl, rfl, rfl, rfl, kG⟩, a.toZFSet, zmem.mpr ha, (kG _).mpr ⟨a, ha, rfl⟩⟩

end Stg
end LogicUnity.CrossRepo.MainCoitPart
