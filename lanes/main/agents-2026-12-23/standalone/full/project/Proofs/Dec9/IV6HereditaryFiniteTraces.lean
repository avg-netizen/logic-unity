-- Origin: logic-lineages, module Proofs.Dec9.IV6HereditaryFiniteTraces; 247 of 280 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6GrowthMarkers
import Proofs.Dec8.IV6PolynomialMultiplier
import Proofs.Dec8.IV6RelativeTraces
import Proofs.Dec9.IV6EpsilonGrowthPlan
import Proofs.N61.AdditiveAnchors

/-! # IV6HereditaryFiniteTraces

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec9.IV6.HereditaryTrace:
`Proofs.Dec9.IV6.TraceValuation`, `Proofs.Dec9.IV6.HereditaryTrace`,
`Proofs.Dec9.IV6.exactCap_markerClosed_unrestricted`, `Proofs.Dec9.IV6.hereditary_trace`.
-/

namespace Proofs.Dec9.IV6

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Proofs.Dec8 Classical

open scoped Ordinal

set_option maxHeartbeats 13000000

universe u

variable {ι : Type u} [LinearOrder ι]

def TraceValuation (f : ι → Ord) (a : Ord) (g : ι → Ord) : Prop :=
  StrictMono g ∧ (∀ i, (ω : Ord)^g i = g i) ∧ ∀ i, f i < a → g i = f i

def HereditaryTrace (R : Rows) (f : ι → Ord) (a c : Ord) (T : (ι → Ord) → Ord) : Prop :=
  ∃ S : Finset Ord, T f ∈ S ∧ (∀ x ∈ S, x ≤ c) ∧
    ∀ (h : Ord → Ord) (g : ι → Ord), AddCopy R 1 S h →
      (∀ x ∈ S, x < a → h x = x) → TraceValuation f a g →
      (∀ i, g i ≤ h (f i)) → T g ≤ h (T f)

namespace HereditaryTrace

variable {R : Rows} {f : ι → Ord} {a c : Ord}

theorem congr {T U : (ι → Ord) → Ord} (H : HereditaryTrace R f a c T)
    (eq : T f = U f) (goal : ∀ g, TraceValuation f a g → T g = U g) :
    HereditaryTrace R f a c U := by
  obtain ⟨S,hS,small,force⟩ := H
  exact ⟨S,eq ▸ hS,small,fun h g copy fixed aG atoms =>
    eq ▸ (goal g aG ▸ force h g copy fixed aG atoms)⟩

theorem frozen {T : (ι → Ord) → Ord} (lt : T f < a) (bound : T f ≤ c)
    (freeze : ∀ g, TraceValuation f a g → T g = T f) : HereditaryTrace R f a c T := by
  refine ⟨{T f},by simp,fun x hx=>(Finset.mem_singleton.mp hx).trans_le bound,?_⟩
  intro h g _ keep aG _
  rw [freeze g aG,keep _ (by simp) lt]

theorem atom (i : ι) (bound : f i ≤ c) : HereditaryTrace R f a c (fun g => g i) :=
  ⟨{f i},by simp,fun x hx=>(Finset.mem_singleton.mp hx).trans_le bound,fun _ _ _ _ _ h=>h i⟩

theorem add {T U : (ι → Ord) → Ord} (HT : HereditaryTrace R f a c T)
    (HU : HereditaryTrace R f a c U) (bound : T f+U f ≤ c) :
    HereditaryTrace R f a c (fun g => T g+U g) := by
  obtain ⟨S,vs,sB,sF⟩ := HT
  obtain ⟨Q,wq,qB,qF⟩ := HU
  let F := insert (T f+U f) (S∪Q)
  have ss : S ⊆ F := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have qq : Q ⊆ F := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have into : T f+U f∈F := Finset.mem_insert_self _ _
  refine ⟨F,into,?_,?_⟩
  · intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|hx|hx
    · exact bound
    · exact sB _ hx
    · exact qB _ hx
  · intro h g copy fixed aG atoms
    exact (add_le_add (sF h g (copy.restrict ss) (fun x hx=>fixed x (ss hx)) aG atoms)
      (qF h g (copy.restrict qq) (fun x hx=>fixed x (qq hx)) aG atoms)).trans_eq
      (copy.add _ (ss vs) _ (qq wq) _ into rfl)

theorem times_nat {T : (ι → Ord) → Ord} (HT : HereditaryTrace R f a c T)
    (ap : 0 < a) (n : ℕ) (bound : T f*n ≤ c) :
    HereditaryTrace R f a c (fun g => T g*n) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,mul_zero] using
      (frozen (R := R) (T := fun _ => 0) ap (zero_le : 0 ≤ c) (fun _ _=>rfl))
  | succ n ih =>
    have le : T f*(n : Ord) ≤ T f*((n+1 : ℕ) : Ord) := by
      by_cases zero : T f = 0
      · simp [zero]
      · exact (Ordinal.isNormal_mul_right (pos_of_ne_zero zero)).monotone (by exact_mod_cast Nat.le_succ n)
    have step : T f*n+T f ≤ c := by simpa only [Nat.cast_succ,mul_add,mul_one] using bound
    simpa only [Nat.cast_succ,mul_add,mul_one] using add (ih (le.trans bound)) HT step

theorem grow {P Q : (ι → Ord) → Ord} (hR : presents (· ≤ 1) true R)
    (i : ι) (al : a ≤ f i) (af : TraceValuation f a f) (closed : MarkerClosed a c)
    (T : HereditaryTrace R f a c (fun g=>(ω : Ord)^P g))
    (M : HereditaryTrace R f a c Q)
    (lower : ∀ g, TraceValuation f a g → g i ≤ P g)
    (upper : ∀ g, TraceValuation f a g → (ω : Ord)^(P g+ω^Q g) < nextEpsLevel hR (g i) 0)
    (zero : ∀ g, TraceValuation f a g → (Q f = 0 ↔ Q g = 0))
    (bound : (ω : Ord)^(P f+ω^Q f) ≤ c) :
    HereditaryTrace R f a c (fun g=>(ω : Ord)^(P g+ω^Q g)) := by
  obtain ⟨S,vs,sB,sF⟩ := T
  obtain ⟨T,rt,tB,tF⟩ := M
  let V := (ω : Ord)^P f
  let r := Q f
  let U := (ω : Ord)^(P f+ω^r)
  have VU : V < U := (Ordinal.isNormal_opow one_lt_omega0).strictMono
    (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
  have aV : a ≤ V := al.trans ((af.2.1 i).symm.trans_le
    ((Ordinal.isNormal_opow one_lt_omega0).monotone (lower f af)))
  have last : U+r ≤ c := by
    have H := closed (P f+ω^r) (aV.trans_lt VU) bound
    rwa [trailingPower_of_first_growth] at H
  let F := insert U (insert (U+r) (S∪T))
  have ss : S⊆F := fun x hx=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have ts : T⊆F := fun x hx=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have Uin : U∈F := Finset.mem_insert_self _ _
  have Ur : U+r∈F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨F,Uin,?_ ,?_⟩
  · intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|rfl|h|h
    · exact bound
    · exact last
    · exact sB _ h
    · exact tB _ h
  · intro h g C fixed aG atoms
    have bV : (ω : Ord)^P g ≤ h V := sF h g (C.restrict ss) (fun x hx=>fixed x (ss hx)) aG atoms
    have bQ : Q g ≤ h r := tF h g (C.restrict ts) (fun x hx=>fixed x (ts hx)) aG atoms
    change (ω : Ord)^(P g+ω^Q g) ≤ h U
    by_cases z : r = 0
    · have zd : Q g = 0 := (zero g aG).mp z
      have src : V+U = U := by
        have E : U = V*ω := by simp [U,V,z,opow_add,opow_one]
        exact Ordinal.add_eq_right_iff_mul_omega0_le.mpr E.symm.le
      have copy := (Ordinal.add_eq_right_iff_mul_omega0_le).mp (C.add V (ss vs) U Uin U Uin src)
      rw [zd,opow_zero,opow_add,opow_one]
      exact (mul_le_mul_left bV ω).trans copy
    · have zd : 0 < Q g := pos_of_ne_zero (fun h=>z ((zero g aG).mpr h))
      have D := rowOne_growth_endpoint hR (af.2.1 i) (lower f af) (upper f af)
      have E : R 1 U (U+r) := (D.2 _ le_self_add).mpr le_rfl
      have edge : R 1 (h U) (h (U+r)) := C.row 1 le_rfl U Uin _ Ur E
      have add := C.add U Uin r (ts rt) (U+r) Ur rfl
      exact rowOne_growth_forces_lower_bound hR (aG.2.1 i) (lower g aG) zd (upper g aG)
        (bV.trans_lt (C.mono (ss vs) Uin VU))
        (((Ordinal.isNormal_add_right _).monotone bQ).trans_eq add) edge

theorem grow_list (hR : presents (· ≤ 1) true R) (i : ι)
    (al : a ≤ f i) (af : TraceValuation f a f) (closed : MarkerClosed a c)
    (xs : List (EpsTerm ι))
    (valid : ∀ g, TraceValuation f a g → ∀ p∈xs,p.Valid g)
    (hasTrace : ∀ p∈xs,HereditaryTrace R f a c p.val) :
    ∀ P : (ι → Ord) → Ord, HereditaryTrace R f a c (fun g=>(ω : Ord)^P g) →
      (∀ g, TraceValuation f a g → g i ≤ P g) →
      (∀ g, TraceValuation f a g → P g+EpsTerm.epsPowSum g xs < nextEpsLevel hR (g i) 0) →
      (ω : Ord)^(P f+EpsTerm.epsPowSum f xs) ≤ c →
      HereditaryTrace R f a c (fun g=>(ω : Ord)^(P g+EpsTerm.epsPowSum g xs)) := by
  induction xs with
  | nil =>
    intro P T _ _ _
    simpa only [EpsTerm.epsPowSum,add_zero] using T
  | cons s ss ih =>
    intro P T lower top bound
    let P' (g : ι → Ord) := P g+(ω : Ord)^s.val g
    have first (g : ι → Ord) : P g+(ω : Ord)^s.val g ≤ P g+EpsTerm.epsPowSum g (s::ss) :=
      (Ordinal.isNormal_add_right _).monotone le_self_add
    have lower' (g : ι → Ord) (aG : TraceValuation f a g) : g i ≤ P' g := (lower g aG).trans le_self_add
    have bound' : (ω : Ord)^P' f ≤ c := ((Ordinal.isNormal_opow one_lt_omega0).monotone (first f)).trans bound
    have upper' (g : ι → Ord) (aG : TraceValuation f a g) :
        (ω : Ord)^P' g < nextEpsLevel hR (g i) 0 := by
      have e : (ω : Ord)^(nextEpsLevel hR (g i) 0) = nextEpsLevel hR (g i) 0 :=
        (nextEpsLevel_isLeast hR (g i) 0).1.1
      exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono ((first g).trans_lt (top g aG))).trans_eq e
    have zero (g : ι → Ord) (aG : TraceValuation f a g) : s.val f = 0 ↔ s.val g = 0 :=
      (EpsTerm.val_zero_iff af.2.1 (valid f af s List.mem_cons_self)).trans
        (EpsTerm.val_zero_iff aG.2.1 (valid g aG s List.mem_cons_self)).symm
    have G := grow hR i al af closed T (hasTrace s List.mem_cons_self) lower upper' zero bound'
    have H := ih (fun g aG p hp=>valid g aG p (List.mem_cons_of_mem _ hp))
      (fun p hp=>hasTrace p (List.mem_cons_of_mem _ hp)) P' G lower'
      (fun g aG=>by simpa only [P',add_assoc,EpsTerm.epsPowSum] using top g aG)
      (by simpa only [P',add_assoc,EpsTerm.epsPowSum] using bound)
    simpa only [P',add_assoc,EpsTerm.epsPowSum] using H

end HereditaryTrace

theorem exactCap_markerClosed_unrestricted {R : Rows} (hR : presents (· ≤ 1) true R)
    {a c : Ord} (ae : (ω : Ord)^a = a) (cap : RowOneExactCap R a c) : MarkerClosed a c := by
  intro s ax xc
  let x := (ω : Ord)^s
  have sp : 0 < s := by
    by_contra! h
    have z : s = 0 := le_antisymm h zero_le
    change a < (ω : Ord)^s at ax
    rw [z,opow_zero] at ax
    exact ax.not_ge (one_lt_omega0.trans (omega_lt_of_epsilon ae)).le
  have R1 : R 1 x (x+trailingPower s) := by
    by_cases xe : (ω : Ord)^x = x
    · have sx : s = x := (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective
        (show (ω : Ord)^s = (ω : Ord)^x from xe.symm)
      have tl : trailingPower s = x := by
        apply le_antisymm ((trailingPower_le sp).trans_eq sx)
        exact (powOmega_dvd_trailingPower_iff sp x).mp (by rw [sx,xe])
      rw [tl]
      exact (rowOne_double_iff hR (epsilon_pos xe)).mpr xe
    · exact (rowOne_iff_nonEpsilonCap hR xe).mpr ⟨le_self_add,(nonEpsilonCap_of_power sp).ge⟩
  exact (cap.2 _ (ax.le.trans le_self_add)).mp
    (rowOne_transitive hR le_rfl ((cap.2 _ ax.le).mpr xc) R1)

/-- Every hereditary ordinal term below a marker-closed cap has a
finite lower trace for arbitrary ordered epsilon interpretations.
The terms used as markers are themselves handled by the induction;
they need not stay fixed. -/
theorem hereditary_trace {R : Rows} (hR : presents (· ≤ 1) true R)
    {f : ι → Ord} (fm : StrictMono f) (fe : ∀ i,(ω : Ord)^f i = f i)
    {a c : Ord} (ae : (ω : Ord)^a = a) (closed : MarkerClosed a c)
    (t : EpsTerm ι) (tv : t.Valid f) (bound : t.val f ≤ c) :
    HereditaryTrace R f a c t.val := by
  have af : TraceValuation f a f := ⟨fm,fe,fun _ _=>rfl⟩
  suffices H : ∀ z : Ord, ∀ t : EpsTerm ι, t.val f = z → t.Valid f → z ≤ c →
      HereditaryTrace R f a c t.val from H _ t rfl tv bound
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro t Eq valid bound
    subst z
    by_cases old : t.val f < a
    · apply HereditaryTrace.frozen old bound
      intro g aG
      exact EpsTerm.val_congr_support t (fun i hi=>aG.2.2 i ((EpsTerm.atom_le_val _ valid hi).trans_lt old))
    cases t with
    | zero => exact (old (epsilon_pos ae)).elim
    | eps i => exact HereditaryTrace.atom i bound
    | node e n r =>
      have NP := valid.2.2.1
      have tail := valid.2.1
      have head := valid.1
      have powerT := omega_term_ge_head (e.val f) NP (r.val f)
      have tailT := valid.2.2.2.1.trans_le powerT
      have tailTrace := ih _ tailT r rfl tail (tailT.le.trans bound)
      have aE : a ≤ e.val f := by
        by_contra! lt
        have lead := omega_term_lt_next_head (e.val f) n valid.2.2.2.1
        have high := (Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt lt)
        exact old (lead.trans_le (high.trans_eq ae))
      have existsAbove : ∃ i∈e.support, a ≤ f i := by
        by_contra! no
        exact aE.not_gt (EpsTerm.val_below_epsilon_of_atoms e ae f no)
      obtain ⟨j,jm,ja⟩ := existsAbove
      let root := e.support.max' ⟨j,jm⟩
      have rootMem : root ∈ e.support := Finset.max'_mem _ _
      have rootTop (i : ι) (hi : i ∈ e.support) : i ≤ root := Finset.le_max' _ _ hi
      have al : a ≤ f root := ja.trans (fm.monotone (rootTop j jm))
      obtain ⟨xs,rootEmpty,supports,plan⟩ := EpsTerm.eps_exponent_plan e root rootMem rootTop
      have below (p : EpsTerm ι) (hp : p ∈ xs) : p.val f < (EpsTerm.node e n r).val f := by
        have pE : p.val f ≤ e.val f :=
          ((right_le_opow _ one_lt_omega0).trans (EpsTerm.epsPowSum_member_le f xs hp)).trans
            (le_add_self.trans_eq (plan f fm fe head).1)
        have Lt : e.val f < (ω : Ord)^e.val f := by
          refine lt_of_le_of_ne (right_le_opow _ one_lt_omega0) ?_
          intro eq
          have atom := (EpsTerm.isAtom_iff_epsilon fe e head).mpr eq.symm
          have E : e = .eps root := by
            cases e with
            | zero => exact False.elim atom
            | node _ _ _ => exact False.elim atom
            | eps i => exact congrArg EpsTerm.eps (Finset.mem_singleton.mp rootMem).symm
          exact List.not_mem_nil (rootEmpty E ▸ hp)
        exact (pE.trans_lt Lt).trans_le powerT
      have validg (g : ι → Ord) (aG : TraceValuation f a g) : e.Valid g :=
        EpsTerm.transfer_valid fm aG.1 fe aG.2.1 _ head
      have planG (g : ι → Ord) (aG : TraceValuation f a g) :=
        plan g aG.1 aG.2.1 (validg g aG)
      have start : HereditaryTrace R f a c (fun g=>(ω : Ord)^g root) :=
        (HereditaryTrace.atom root ((EpsTerm.atom_le_val _ head rootMem).trans
          ((right_le_opow _ one_lt_omega0).trans (powerT.trans bound)))).congr
          (fe root).symm (fun g aG=>(aG.2.1 root).symm)
      have T := HereditaryTrace.grow_list hR root al af closed xs
        (fun g aG => (planG g aG).2)
        (fun p hp => ih _ (below p hp) p rfl ((planG f af).2 p hp) ((below p hp).le.trans bound))
        (fun g => g root) start (fun _ _=>le_rfl)
        (fun g aG => by
          rw [(planG g aG).1]
          have nxt := (nextEpsLevel_isLeast hR (g root) 0).1
          exact EpsTerm.val_below_epsilon_of_atoms e nxt.1 g
            (fun i hi=>(aG.1.monotone (rootTop i hi)).trans_lt nxt.2))
        (by rw [(planG f af).1]; exact powerT.trans bound)
      have pure : HereditaryTrace R f a c (fun g=>(ω : Ord)^e.val g) :=
        T.congr (congrArg (fun x : Ord => (ω : Ord)^x) (planG f af).1)
          (fun g aG=>congrArg (fun x : Ord => (ω : Ord)^x) (planG g aG).1)
      exact HereditaryTrace.add (pure.times_nat (epsilon_pos ae) n (le_self_add.trans bound)) tailTrace bound

end Proofs.Dec9.IV6
