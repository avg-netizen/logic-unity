import LogicUnity.CrossRepo.CompletionLos
import LogicUnity.CrossRepo.SubtleOmegaMain
import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-! Consequences of Łoś's theorem for the image system with completion.

* `fact_konst`: the constant map `Ω → IterUlt M` preserves and reflects facts.
* `fact_shift`: every shift map of the iterated ultrapower preserves and reflects facts.
* `konst_answer`, `shift_answer`: both maps carry answers to completion requests to answers,
  and reflect them.
* `seed_fact`, `seed_imageCert`: every increasing list of seeds is a fact, so the seeds are a
  certificate of every valid pattern in the image system of the ultrapower, completion
  included. -/

namespace LogicUnity.CrossRepo.CompletionLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.JointPins (cls prodMem_all_mem)

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "Fct" => SubtleOmega.Fact

/-! ### Maps that keep order and facts carry answers -/

section Transfer

variable {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
  (j : α → β) (lt : ∀ a b, j a < j b ↔ a < b) (fact : ∀ zs l, Fct (zs.map j) l ↔ Fct zs l)

include lt fact

theorem below_map (c : α) (ys : List α) (m : ℕ) :
    BelowR Fct (j c) (ys.map j) m ↔ BelowR Fct c ys m := by
  unfold BelowR
  rw [fact, List.getLast?_map]
  refine and_congr Iff.rfl ?_
  cases hl : ys.getLast? with
  | none => simp
  | some d =>
    constructor
    · intro h d' e
      cases e
      exact (lt d c).mp (h (j d) rfl)
    · intro h d' e
      cases e
      exact (lt d c).mpr (h d rfl)

theorem answer_map (c : α) (xs us ys : List α) (l : ℕ) :
    Answer (BelowR Fct (j c)) (xs.map j) l (us.map j) (ys.map j) ↔
      Answer (BelowR Fct c) xs l us ys := by
  rw [answer_iff, answer_iff]
  have kp : Keeps (xs ++ ys) j := fun p _ q _ => (lt p q).symm
  refine and_congr (kp.place (fun x hx => List.mem_append_left _ hx)
    (fun x hx => List.mem_append_right _ hx) l) ?_
  simp only [List.length_map, kList_map]
  exact forall₂_congr fun k _ => below_map j lt fact c _ _

/-- **Answers to completion requests are carried along, and reflected.** -/
theorem complete_map (c : α) (xs us ys : List α) (l : ℕ) :
    (Answer (BelowR Fct (j c)) (xs.map j) l (us.map j) (ys.map j) ∧
      Fct (fList (xs.map j) (us.map j) (ys.map j) l) (l + us.length)) ↔
    (Answer (BelowR Fct c) xs l us ys ∧ Fct (fList xs us ys l) (l + us.length)) := by
  rw [answer_map j lt fact, fList_map, fact]

end Transfer

/-! ### The constant map -/

/-- The constant map into the iterated ultrapower. -/
def konst (M : NormalMeasure Ω) (a : Ω) : IterUlt M := cls M 0 fun _ => a

theorem val_konst (a : Ω) : AE M {s | val (konst M a) s = a} :=
  (val_cls (M := M) (N := 0) fun _ => a).mono fun _ hs => hs

theorem konst_lt (a b : Ω) : konst M a < konst M b ↔ a < b := by
  rw [lt_iff_ae]
  constructor
  · intro h
    obtain ⟨s, ⟨l, ea⟩, eb⟩ := ((h.inter (val_konst a)).inter (val_konst b)).nonempty
    have l' : val (konst M a) s < val (konst M b) s := l
    rw [show val (konst M a) s = a from ea, show val (konst M b) s = b from eb] at l'
    exact l'
  · intro h
    refine ((val_konst (M := M) a).inter (val_konst b)).mono ?_
    rintro s ⟨ea, eb⟩
    change val (konst M a) s < val (konst M b) s
    rw [show val (konst M a) s = a from ea, show val (konst M b) s = b from eb]
    exact h

/-- **The constant map preserves and reflects facts of the image system.** -/
theorem fact_konst (zs : List Ω) (l : ℕ) : Fct (zs.map (konst M)) l ↔ Fct zs l := by
  have e : AE M {s | (zs.map (konst M)).map (val · s) = zs} := by
    refine (AE.list zs (fun a => {s | val (konst M a) s = a}) fun a _ => val_konst a).mono ?_
    intro s hs
    change (zs.map (konst M)).map (val · s) = zs
    rw [List.map_map]
    conv_rhs => rw [← List.map_id zs]
    exact List.map_congr_left hs
  rw [los']
  constructor
  · intro h
    obtain ⟨s, f, es⟩ := (h.inter e).nonempty
    have f' : Fct ((zs.map (konst M)).map (val · s)) l := f
    rw [show (zs.map (konst M)).map (val · s) = zs from es] at f'
    exact f'
  · intro f
    refine e.mono fun s es => ?_
    change Fct ((zs.map (konst M)).map (val · s)) l
    rw [show (zs.map (konst M)).map (val · s) = zs from es]
    exact f

theorem konst_answer (c : Ω) (xs us ys : List Ω) (l : ℕ) :
    (Answer (BelowR Fct (konst M c)) (xs.map (konst M)) l (us.map (konst M)) (ys.map (konst M)) ∧
      Fct (fList (xs.map (konst M)) (us.map (konst M)) (ys.map (konst M)) l) (l + us.length)) ↔
    (Answer (BelowR Fct c) xs l us ys ∧ Fct (fList xs us ys l) (l + us.length)) :=
  complete_map (konst M) konst_lt fact_konst c xs us ys l

/-! ### The shift maps -/

theorem ae_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) {T : Set (ℕ → Ω)} (h : AE M T) :
    AE M {s | s ∘ φ ∈ T} := by
  obtain ⟨N, hN⟩ := h
  let g : Fin N → Fin (φ N) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun a b ab => hφ ab
  refine ⟨φ N, prodMem_mono M ?_ ((prodMem_preimage_strictMono M hg).mpr hN)⟩
  intro xs hx s a
  exact hx (s ∘ φ) fun i => a (g i)

theorem val_shift {φ : ℕ → ℕ} (hφ : StrictMono φ) (p : IterUlt M) :
    AE M {s | val (shift M φ hφ p) s = val p (s ∘ φ)} := by
  have e : shift M φ hφ p = cls M (φ (rep p).arity)
      (fun xs => (rep p).fn fun k : Fin (rep p).arity => xs ⟨φ k.1, hφ k.2⟩) := by
    conv_lhs => rw [← rep_spec p]
    rfl
  rw [e]
  exact (val_cls _).mono fun _ hs => hs

/-- **Every shift map preserves and reflects facts of the image system.** -/
theorem fact_shift {φ : ℕ → ℕ} (hφ : StrictMono φ) (zs : List (IterUlt M)) (l : ℕ) :
    Fct (zs.map (shift M φ hφ)) l ↔ Fct zs l := by
  have Ts : Supp (ar zs) {s | Fct (zs.map (val · s)) l} := by
    intro s s' a hs
    change Fct (zs.map (val · s')) l
    rw [← map_supp (le_refl (ar zs)) a]
    exact hs
  have e : AE M {s | (zs.map (shift M φ hφ)).map (val · s) = zs.map (val · (s ∘ φ))} := by
    refine (AE.list zs (fun p => {s | val (shift M φ hφ p) s = val p (s ∘ φ)})
      fun p _ => val_shift hφ p).mono ?_
    intro s hs
    change (zs.map (shift M φ hφ)).map (val · s) = zs.map (val · (s ∘ φ))
    rw [List.map_map]
    exact List.map_congr_left hs
  rw [los', los']
  constructor
  · intro h
    refine ae_of_not Ts fun hbad => ?_
    obtain ⟨s, ⟨f, es⟩, nb⟩ := ((h.inter e).inter (ae_comp hφ hbad)).nonempty
    have f' : Fct ((zs.map (shift M φ hφ)).map (val · s)) l := f
    rw [show (zs.map (shift M φ hφ)).map (val · s) = zs.map (val · (s ∘ φ)) from es] at f'
    exact nb f'
  · intro h
    refine ((ae_comp hφ h).inter e).mono ?_
    rintro s ⟨f, es⟩
    change Fct ((zs.map (shift M φ hφ)).map (val · s)) l
    rw [show (zs.map (shift M φ hφ)).map (val · s) = zs.map (val · (s ∘ φ)) from es]
    exact f

theorem shift_answer {φ : ℕ → ℕ} (hφ : StrictMono φ) (c : IterUlt M)
    (xs us ys : List (IterUlt M)) (l : ℕ) :
    (Answer (BelowR Fct (shift M φ hφ c)) (xs.map (shift M φ hφ)) l (us.map (shift M φ hφ))
        (ys.map (shift M φ hφ)) ∧
      Fct (fList (xs.map (shift M φ hφ)) (us.map (shift M φ hφ)) (ys.map (shift M φ hφ)) l)
        (l + us.length)) ↔
    (Answer (BelowR Fct c) xs l us ys ∧ Fct (fList xs us ys l) (l + us.length)) :=
  complete_map (shift M φ hφ) (fun a b => shift_lt_iff M φ hφ a b) (fact_shift hφ) c xs us ys l

/-! ### The seeds -/

theorem val_seed (i : ℕ) : AE M {s | val (seed (M := M) i) s = s i} :=
  (val_cls (M := M) (N := i + 1) fun xs => xs (Fin.last i)).mono fun _ hs => hs

/-- A measure-one set all of whose increasing sequences are charts for `A`. -/
theorem chartSet (M : NormalMeasure Ω) (A : List Ω → Set (List Ω × ℕ)) :
    ∃ G ∈ M.U, ∀ X : ℕ → Ω, StrictMono X → (∀ k, X k ∈ G) → ChartFor A X := by
  classical
  choose R RU hom using fun (q : ℕ × ℕ × List Ω) =>
    M.rowbottom q.1 (fun s => (q.2.2, q.2.1) ∈ A s)
  let L : ℕ × ℕ → Set Ω := fun nm =>
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ R (nm.1, nm.2, p)}
  have LU : ∀ nm, L nm ∈ M.U := fun nm => M.diag_list _ fun p => RU _
  let G : Set Ω := ⋂ k, L (Nat.unpair k)
  have GU : G ∈ M.U := M.countable _ fun k => LU _
  refine ⟨G, GU, fun X Xs XG => ?_⟩
  have XL : ∀ k n m, X k ∈ L (n, m) := by
    intro k n m
    have := Set.mem_iInter.mp (XG k) (Nat.pair n m)
    rwa [Nat.unpair_pair] at this
  refine ⟨Xs, fun I J pI pJ IJ i₀ hd p m lo mem => ?_⟩
  have len := IJ.length_eq
  have i0le : ∀ i ∈ I, i₀ ≤ i := by
    intro i hi
    cases I with
    | nil => simp at hi
    | cons a I' =>
      simp at hd; subst hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons pI hi).le
  have j0le : ∀ j ∈ J, i₀ ≤ j := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have h1 := List.forall₂_iff_get.mp IJ
    have := h1.2 k (by omega) hk
    simp only [List.get_eq_getElem] at this
    exact (i0le _ (List.getElem_mem _)).trans this
  have inR : ∀ (K : List ℕ), (∀ i ∈ K, i₀ ≤ i) → ∀ x ∈ K.map X, x ∈ R (I.length, m, p) := by
    intro K hK x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact XL i _ _ p fun y hy => lt_of_lt_of_le (lo y hy) (Xs.monotone (hK i hi))
  have := hom (I.length, m, p) (I.map X) (J.map X) (by simp) (by simp [len])
    (by rw [List.pairwise_map]; exact pI.imp fun h => Xs h)
    (by rw [List.pairwise_map]; exact pJ.imp fun h => Xs h)
    (inR I i0le) (inR J j0le)
  exact this.mpr mem

theorem extend (M : NormalMeasure Ω) {G : Set Ω} (GU : G ∈ M.U) {K : ℕ} (xs : Fin (K + 1) → Ω)
    (mono : StrictMono xs) (inG : ∀ i, xs i ∈ G) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ k, X k ∈ G) ∧ ∀ i : Fin (K + 1), X i = xs i := by
  classical
  have nx : ∀ a, ∃ x ∈ G, a < x := M.above GU
  let t : ℕ → Ω := fun k =>
    Nat.rec (Classical.choose (nx (xs (Fin.last K)))) (fun _ a => Classical.choose (nx a)) k
  have tG : ∀ k, t k ∈ G := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (nx (xs (Fin.last K)))).1
    | succ k => exact (Classical.choose_spec (nx (t k))).1
  have t0 : xs (Fin.last K) < t 0 := (Classical.choose_spec (nx (xs (Fin.last K)))).2
  have ts : ∀ k, t k < t (k + 1) := fun k => (Classical.choose_spec (nx (t k))).2
  let X : ℕ → Ω := fun k => if h : k < K + 1 then xs ⟨k, h⟩ else t (k - (K + 1))
  refine ⟨X, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_, fun i => ?_⟩
  · by_cases h1 : k + 1 < K + 1
    · have h0 : k < K + 1 := by omega
      simp only [X, dif_pos h0, dif_pos h1]
      exact mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    · by_cases h0 : k < K + 1
      · have ek : k = K := by omega
        subst ek
        simp only [X, dif_pos h0, dif_neg h1]
        have z : k + 1 - (k + 1) = 0 := by omega
        rw [z]
        exact t0
      · simp only [X, dif_neg h0, dif_neg h1]
        have z : k + 1 - (K + 1) = (k - (K + 1)) + 1 := by omega
        rw [z]
        exact ts _
  · by_cases h : k < K + 1
    · simp only [X, dif_pos h]
      exact inG _
    · simp only [X, dif_neg h]
      exact tG _
  · have hi : (i : ℕ) < K + 1 := i.isLt
    simp only [X, dif_pos hi]

theorem lt_bound : ∀ (L : List ℕ) (i : ℕ), i ∈ L → i < L.foldr max 0 + 1 := by
  intro L
  induction L with
  | nil => intro i hi; simp at hi
  | cons a L ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ (ih i hi)).trans (le_max_right _ _))

/-- Almost every sequence makes every increasing index list a fact. -/
theorem seq_fact (M : NormalMeasure Ω) {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·))
    (lp : 0 < l) (fit : l < L.length) : AE M {s | Fct (L.map s) l} := by
  obtain ⟨G, GU, hG⟩ := chartSet M (assign (Ω := Ω))
  refine ⟨L.foldr max 0 + 1, prodMem_mono M ?_
    (prodMem_inter M (prodMem_strictMono M _) (prodMem_all_mem GU _))⟩
  rintro xs ⟨mono, inG⟩ s a
  obtain ⟨X, Xs, XG, ag⟩ := extend M GU xs mono inG
  have f := chart_fact (hG X Xs XG) inc lp fit
  have e : L.map X = L.map s := List.map_congr_left fun i hi =>
    (ag ⟨i, lt_bound L i hi⟩).trans (a ⟨i, lt_bound L i hi⟩).symm
  change Fct (L.map s) l
  rw [← e]
  exact f

/-- **Every increasing list of seeds is a fact of the image system of the ultrapower.** -/
theorem seed_fact {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < L.length) : Fct (L.map (seed (M := M))) l := by
  rw [los']
  refine ((seq_fact M inc lp fit).inter (AE.list L (fun i => {s | val (seed (M := M) i) s = s i})
    fun i _ => val_seed i)).mono ?_
  rintro s ⟨f, ev⟩
  change Fct ((L.map (seed (M := M))).map (val · s)) l
  have e : (L.map (seed (M := M))).map (val · s) = L.map s := by
    rw [List.map_map]
    exact List.map_congr_left ev
  rw [e]
  exact f

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
/-- **The seeds certify every valid pattern in the image system of the ultrapower**,
completion included. -/
theorem seed_imageCert (M : NormalMeasure Ω) {P : Pat} (v : Valid P) :
    Cert (imageSystem (IterUlt M)).toSys P (seed (M := M)) := by
  refine ⟨fun i j ij _ => seed_strictMono M ij, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  exact seed_fact row.increasing row.step_pos (by have := row.step_fits; omega)

end LogicUnity.CrossRepo.CompletionLos

#print axioms LogicUnity.CrossRepo.CompletionLos.fact_konst
#print axioms LogicUnity.CrossRepo.CompletionLos.konst_answer
#print axioms LogicUnity.CrossRepo.CompletionLos.fact_shift
#print axioms LogicUnity.CrossRepo.CompletionLos.shift_answer
#print axioms LogicUnity.CrossRepo.CompletionLos.seed_fact
#print axioms LogicUnity.CrossRepo.CompletionLos.seed_imageCert
