import LogicUnity.CrossRepo.Wilken2021Hull
import LogicUnity.CrossRepo.DotBuchholzReferenceCut
import Mathlib.SetTheory.Ordinal.CantorNormalForm

namespace LogicUnity.CrossRepo.DotBuchholzWilken
open Ordinal Cardinal Set Wilken2021
open scoped Ordinal

abbrev O := Ordinal.{0}

/-- Finite-index restriction of Buchholz's guarded additive hull, not
the GenReflect overapproximation. The guard belongs to the called index
at the actual earlier argument. -/
inductive Hull (Ω : ℕ → O) (N v : ℕ) (M : O → ℕ → (O → Prop) × O)
    (a : O) : O → Prop
  | low {x} : x < Ω v → Hull Ω N v M a x
  | add {x y} : Hull Ω N v M a x → Hull Ω N v M a y → Hull Ω N v M a (x+y)
  | call {u x} : u<N → x<a → (M x u).1 x → Hull Ω N v M a x →
      Hull Ω N v M a (M x u).2

theorem Hull.congr {Ω N v M M' a x} (e : ∀ b<a, ∀ u, M b u = M' b u)
    (h : Hull Ω N v M a x) : Hull Ω N v M' a x := by
  induction h with
  | low l => exact .low l
  | add _ _ p q => exact .add p q
  | @call u x un xa g _ ih => rw [e x xa u]; exact .call un xa (e x xa u ▸ g) ih

theorem Hull.mono {Ω N v w M a b x} (h : Hull Ω N v M a x)
    (hw : Ω v ≤ Ω w) (hb : a≤b) : Hull Ω N w M b x := by
  induction h with
  | low l => exact .low (l.trans_le hw)
  | add _ _ p q => exact .add p q
  | call n l g _ p => exact .call n (l.trans_le hb) g p

noncomputable def missing (cut : O) (C : O → Prop) : O :=
  sInf ({x | x < cut ∧ ¬ C x} ∪ {cut})

theorem missing_le {cut : O} {C : O → Prop} : missing cut C ≤ cut :=
  csInf_le' (Or.inr rfl)

theorem missing_lt {cut : O} {C : O → Prop} {d : O} (h : d<cut) (g : ¬ C d) :
    missing cut C < cut := by
  have m : d ∈ ({x | x<cut ∧ ¬ C x} ∪ {cut}) := Or.inl ⟨h,g⟩
  exact (csInf_le' m).trans_lt h

theorem mem_of_lt_missing {cut : O} {C : O → Prop} {d : O} (h : d<missing cut C) :
    C d := by
  by_contra e
  have m : d ∈ ({x | x < cut ∧ ¬ C x} ∪ {cut}) := Or.inl ⟨h.trans_le missing_le,e⟩
  exact h.not_ge (csInf_le' m)

theorem missing_not_mem {cut : O} {C : O → Prop} (h : missing cut C < cut) :
    ¬ C (missing cut C) := by
  have n : ({x | x < cut ∧ ¬ C x} ∪ {cut}).Nonempty := ⟨cut,Or.inr rfl⟩
  have m := csInf_mem n
  rcases m with l|l
  · exact l.2
  · exact (h.ne l).elim

theorem missing_mono {cut : O} {C D : O → Prop} (h : ∀ x,C x → D x) :
    missing cut C ≤ missing cut D := by
  apply le_of_not_gt
  intro e
  exact missing_not_mem (e.trans_le missing_le) (h _ (mem_of_lt_missing e))

noncomputable def core (Ω : ℕ → O) (N : ℕ) (a : O) : ℕ → (O → Prop) × O :=
  Ordinal.lt_wf.fix (C:=fun _=>ℕ → (O → Prop) × O)
    (fun a prev v=>
      let C := Hull Ω N v (fun x u=>if h : x<a then prev x h u else (fun _=>False,0)) a
      (C,missing (Ω (v+1)) C)) a

def C (Ω : ℕ → O) (N v : ℕ) (a : O) : O → Prop := (core Ω N a v).1
noncomputable def psi (Ω : ℕ → O) (N v : ℕ) (a : O) : O := (core Ω N a v).2

theorem core_def (Ω : ℕ → O) (N v : ℕ) (a : O) :
    core Ω N a v = (Hull Ω N v (core Ω N) a, missing (Ω (v+1)) (Hull Ω N v (core Ω N) a)) := by
  conv_lhs => unfold core; rw [WellFounded.fix_eq]
  let M := core Ω N
  have e : Hull Ω N v (fun x u=>if _h : x<a then M x u else (fun _=>False,0)) a =
      Hull Ω N v M a := by
    funext x
    apply propext
    exact ⟨Hull.congr (by intro b h u; simp [h]),Hull.congr (by intro b h u; simp [h])⟩
  change (Hull Ω N v (fun x u=>if _h : x<a then M x u else (fun _=>False,0)) a,
    missing _ (Hull Ω N v (fun x u=>if _h : x<a then M x u else (fun _=>False,0)) a)) = _
  rw [e]

theorem C_iff {Ω N v a x} : C Ω N v a x ↔ Hull Ω N v (core Ω N) a x := by
  unfold C; rw [core_def]

theorem psi_eq {Ω N v a} : psi Ω N v a = missing (Ω (v+1)) (C Ω N v a) := by
  conv_lhs => rw [psi,core_def]
  change missing (Ω (v+1)) (Hull Ω N v (core Ω N) a) = _
  rw [show Hull Ω N v (core Ω N) a = C Ω N v a from
    funext fun y=>propext C_iff.symm]

theorem C_mono {Ω N v w a b x} (h : C Ω N v a x) (l : Ω v ≤ Ω w) (e : a≤b) :
    C Ω N w b x := C_iff.2 ((C_iff.1 h).mono l e)
theorem C_low {Ω N v a x} (h : x<Ω v) : C Ω N v a x := C_iff.2 (.low h)
theorem C_add {Ω N v a x y} (h : C Ω N v a x) (q : C Ω N v a y) : C Ω N v a (x+y) :=
  C_iff.2 (.add (C_iff.1 h) (C_iff.1 q))
theorem C_call {Ω N v u a x} (n : u<N) (l : x<a) (g : C Ω N u x x)
    (h : C Ω N v a x) : C Ω N v a (psi Ω N u x) := C_iff.2 (.call n l g (C_iff.1 h))

theorem bounded {Ω N v a} (L : Ladder Ω) :
    ∃ d < Ω (v+1), ∀ x, C Ω N v a x → x < Ω (v+1) → x < d := by
  let g : ℕ→O→O := fun u x=>psi Ω N u x
  let s : ℕ→Set O := fun k=>Wilken2021.Hull.stage Ω v g (fun _=>0) 0 k ∩ Iio (Ω (v+1))
  have cover {x} (h : Hull Ω N v (core Ω N) a x) :
      ∃ k, x ∈ Wilken2021.Hull.stage Ω v g (fun _=>0) 0 k := by
    induction h with
    | low l => exact ⟨0,Or.inl l⟩
    | @add x y _ _ ih jh =>
      obtain ⟨i,p⟩ := ih
      obtain ⟨j,q⟩ := jh
      exact ⟨max i j+1,Or.inl (Or.inl (Or.inr
        ⟨(⟨x,Wilken2021.Hull.stage_mono (le_max_left i j) p⟩,
        ⟨y,Wilken2021.Hull.stage_mono (le_max_right i j) q⟩),rfl⟩))⟩
    | @call u x _ _ _ _ ih =>
      obtain ⟨i,p⟩ := ih
      exact ⟨i+1,Or.inl (Or.inr ⟨(⟨u⟩,⟨x,p⟩),rfl⟩)⟩
  have hs : ∀ k, sSup (s k) < Ω (v+1) := by
    intro k
    apply Ordinal.sSup_lt_of_lt_cof _ (fun i h=>h.2)
    rw [←Ordinal.lift_cof,L.cof_eq v]
    exact (mk_le_mk_of_subset inter_subset_left).trans_lt
      (Wilken2021.Hull.mk_stage_lt L (L.pos (v+1)) k)
  refine ⟨⨆ k, Order.succ (sSup (s k)), L.iSup_nat_lt (fun k=>?_),
    fun x hx hlt=>?_⟩
  · rw [Order.succ_eq_add_one]
    exact L.add_one_lt (hs k)
  · obtain ⟨k,h⟩ := cover (C_iff.1 hx)
    have B : BddAbove (s k) := ⟨Ω (v+1),fun _ m=>m.2.le⟩
    exact (Order.lt_succ_iff.2 (le_csSup B ⟨h,hlt⟩)).trans_le (Ordinal.le_iSup _ k)

theorem psi_lt {Ω N v a} (L : Ladder Ω) : psi Ω N v a < Ω (v+1) := by
  obtain ⟨d,l,h⟩ := bounded (N:=N) (a:=a) L
  rw [psi_eq]
  exact missing_lt l (fun Hd=>(lt_irrefl d (h d Hd l)).elim)

theorem psi_omitted {Ω N v a} (L : Ladder Ω) : ¬ C Ω N v a (psi Ω N v a) := by
  have h := psi_lt (N:=N) (v:=v) (a:=a) L
  rw [psi_eq] at h ⊢
  exact missing_not_mem h

theorem lt_psi_mem {Ω N v a x} (h : x<psi Ω N v a) : C Ω N v a x :=
  mem_of_lt_missing (psi_eq (Ω:=Ω) (N:=N) (v:=v) (a:=a) ▸ h)

theorem Omega_le_psi {Ω N v a} (L : Ladder Ω) : Ω v ≤ psi Ω N v a :=
  le_of_not_gt fun h=>psi_omitted L (C_low h)

theorem psi_principal {Ω N v a} (L : Ladder Ω) : IsPrincipal (·+·) (psi Ω N v a) := by
  rw [isPrincipal_add_iff_add_lt_ne_self]
  intro b hb c hc e
  exact psi_omitted L (e ▸ C_add (lt_psi_mem hb) (lt_psi_mem hc))

theorem psi_mono {Ω N v a b} (h : a≤b) : psi Ω N v a ≤ psi Ω N v b := by
  rw [psi_eq,psi_eq]
  exact missing_mono fun x q=>C_mono q le_rfl h

theorem psi_strict_of_guard {Ω N v a b} (L : Ladder Ω) (n : v<N)
    (h : a<b) (g : C Ω N v a a) : psi Ω N v a < psi Ω N v b := by
  apply lt_of_le_of_ne (psi_mono h.le)
  intro e
  exact psi_omitted L (e ▸ C_call n h g (C_mono g le_rfl h.le))

/-- Below its next cardinal, the exact guarded hull is an initial segment.
The guard is essential in the collapse case of this proof. -/
theorem mem_lt_psi {Ω N v a x} (L : Ladder Ω) (h : C Ω N v a x)
    (z : x < Ω (v+1)) : x < psi Ω N v a := by
  have H := C_iff.1 h
  clear h
  induction H with
  | low l => exact l.trans_le (Omega_le_psi L)
  | add _ _ ih jh =>
    exact psi_principal L (ih (le_self_add.trans_lt z)) (jh (le_add_self.trans_lt z))
  | @call u y un lt G _ ih =>
    change psi Ω N u y < _ at z ⊢
    have e : u≤v := by
      by_contra k
      have hle : v+1≤u := by omega
      exact z.not_ge ((L.strictMono.monotone hle).trans (Omega_le_psi L))
    rcases e.lt_or_eq with uv|rfl
    · exact (psi_lt L).trans_le ((L.strictMono.monotone (by omega : u+1≤v)).trans (Omega_le_psi L))
    · exact psi_strict_of_guard L un lt G

theorem C_initial {Ω N v a x} (L : Ladder Ω) (z : x<Ω (v+1)) :
    C Ω N v a x ↔ x < psi Ω N v a :=
  ⟨fun h=>mem_lt_psi L h z,lt_psi_mem⟩


open DotBuchholzReferenceSource

mutual
noncomputable def valP (Ω : ℕ→O) (N : ℕ) : PTerm → O
  | .D (.fin k) a => psi Ω N k (val Ω N a)
  | .D .omega _ => 0
noncomputable def val (Ω : ℕ→O) (N : ℕ) : Term → O
  | [] => 0
  | x::xs => valP Ω N x + val Ω N xs
end

mutual
def ReadyP (Ω : ℕ→O) (N : ℕ) : PTerm → Prop
  | .D (.fin k) a => k<N ∧ ReadyT Ω N a ∧ C Ω N k (val Ω N a) (val Ω N a)
  | .D .omega _ => False
def ReadyT (Ω : ℕ→O) (N : ℕ) : Term → Prop
  | [] => True
  | x::xs => ReadyP Ω N x ∧ ReadyT Ω N xs
end

variable {Ω : ℕ→O} {N : ℕ}

theorem valP_principal (L : Ladder Ω) {t} (h : ReadyP Ω N t) :
    IsPrincipal (·+·) (valP Ω N t) := by
  cases t with | D k a =>
  cases k with
  | omega => exact h.elim
  | fin k => exact psi_principal L

theorem valP_pos (L : Ladder Ω) {t} (h : ReadyP Ω N t) : 0 < valP Ω N t := by
  cases t with | D k a =>
  cases k with
  | omega => exact h.elim
  | fin k => exact (L.pos k).trans_le (Omega_le_psi L)

theorem val_lt_of_heads {xs : Term} {a : O} (p : IsPrincipal (·+·) a) (z : 0<a)
    (H : ∀ x∈xs,valP Ω N x<a) : val Ω N xs<a := by
  induction xs with
  | nil => exact z
  | cons x xs ih => exact p (H _ List.mem_cons_self) (ih fun y h=>H y (List.mem_cons_of_mem _ h))

theorem member_wt {a : Term} {x : PTerm} (h : x∈a) : x.wt≤Term.wt a := by
  induction a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [Term.wt]; omega
    · have t := ih h
      simp [Term.wt]; omega

theorem ReadyT.mem {a : Term} (h : ReadyT Ω N a) {x : PTerm} (e : x ∈ a) : ReadyP Ω N x := by
  induction a with
  | nil => simp at e
  | cons y ys ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact h.1
    · exact ih h.2 e

theorem compare_aux (L : Ladder Ω) : ∀ M,
    (∀ a b : PTerm, a.wt+b.wt≤M → IsOTP a → IsOTP b → ReadyP Ω N a → ReadyP Ω N b →
      PLT a b → valP Ω N a < valP Ω N b) ∧
    (∀ a b : Term, Term.wt a+Term.wt b≤M → IsOT a → IsOT b → ReadyT Ω N a → ReadyT Ω N b →
      TLT a b → val Ω N a < val Ω N b) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun a _ h=>by cases a; simp [PTerm.wt] at h, fun a b h _ _ _ _ hlt=>?_⟩
    cases b with
    | nil => exact False.elim (not_TLT_nil a hlt)
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    have p : ∀ a b : PTerm, a.wt+b.wt≤M+1 → IsOTP a → IsOTP b → ReadyP Ω N a → ReadyP Ω N b →
        PLT a b → valP Ω N a < valP Ω N b := by
      intro a b h aO bO A B ab
      cases a with | D u as =>
      cases b with | D v bs =>
      cases u with
      | omega => exact A.elim
      | fin u =>
        cases v with
        | omega => exact B.elim
        | fin v =>
          rw [PLT_iff] at ab
          rcases ab with l|⟨e,l⟩
          · have uv := (OrdIdx.fin_lt_fin u v).1 l
            exact (psi_lt L).trans_le ((L.strictMono.monotone uv).trans (Omega_le_psi L))
          · injection e with eq
            subst v
            simp only [PTerm.wt] at h
            exact psi_strict_of_guard L A.1 (ih.2 as bs (by omega) aO.1 bO.1 A.2.1 B.2.1 l) A.2.2
    refine ⟨p,fun a b h aO bO A B ab=>?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] ab)
      | cons y ys => exact (valP_pos L B.1).trans_le le_self_add
    | cons x xs =>
      cases b with
      | nil => exact False.elim (not_TLT_nil _ ab)
      | cons y ys =>
        simp only [Term.wt] at h
        rw [TLT_cons_cons] at ab
        rcases ab with l|⟨rfl,l⟩
        · have hxy := p x y (by omega) aO.1 bO.1 A.1 B.1 l
          have hs : val Ω N xs < valP Ω N y := by
            apply val_lt_of_heads (valP_principal L B.1) (valP_pos L B.1)
            intro z m
            have hm := member_wt m
            have zxy : PLT z y := by
              rcases aO.2.2 z m with zx|rfl
              · exact PLT_trans zx l
              · exact l
            exact p z y (by omega) (isOT_mem aO.2.1 m) bO.1 (A.2.mem m) B.1 zxy
          exact (valP_principal L B.1 hxy hs).trans_le le_self_add
        · exact (add_lt_add_iff_left (valP Ω N x)).2
            (ih.2 xs ys (by omega) aO.2.1 bO.2.1 A.2 B.2 l)

theorem strict_terms (L : Ladder Ω) {a b : Term}
    (aO : IsOT a) (bO : IsOT b) (A : ReadyT Ω N a) (B : ReadyT Ω N b)
    (h : TLT a b) : val Ω N a < val Ω N b :=
  (compare_aux L (Term.wt a+Term.wt b)).2 a b le_rfl aO bO A B h

theorem support_hull (L : Ladder Ω) (v : ℕ) (a : O) : ∀ M,
    (∀ x : PTerm, x.wt≤M → ReadyP Ω N x →
      (∀ g ∈ x.G (.fin v),val Ω N g<a) → C Ω N v a (valP Ω N x)) ∧
    (∀ xs : Term, Term.wt xs≤M → ReadyT Ω N xs →
      (∀ g ∈ Term.G (.fin v) xs,val Ω N g<a) → C Ω N v a (val Ω N xs)) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun x h=>by cases x; simp [PTerm.wt] at h, fun xs h _ _=>?_⟩
    cases xs with
    | nil => exact C_low (L.pos _)
    | cons x xs => simp [Term.wt] at h
  | succ M ih =>
    constructor
    · intro x hx X G
      cases x with | D k ys =>
      cases k with
      | omega => exact X.elim
      | fin k =>
        by_cases l : k<v
        · exact C_low ((psi_lt L).trans_le (L.strictMono.monotone l))
        · have e : ¬ OrdIdx.fin k < OrdIdx.fin v := fun h=>l ((OrdIdx.fin_lt_fin _ _).1 h)
          have gl : val Ω N ys<a := G ys (by simp [PTerm.G,e])
          have hh : C Ω N v a (val Ω N ys) := ih.2 ys (by simp [PTerm.wt] at hx; omega) X.2.1
            (fun b hb=>G b (by simp [PTerm.G,e,hb]))
          exact C_call X.1 gl X.2.2 hh
    · intro xs hx X G
      cases xs with
      | nil => exact C_low (L.pos _)
      | cons x xs =>
        simp only [Term.wt] at hx
        exact C_add (ih.1 x (by omega) X.1 (fun g h=>G g (by simp [Term.G,h])))
          (ih.2 xs (by omega) X.2 (fun g h=>G g (by simp [Term.G,h])))

theorem guard_subterms : ∀ M,
    (∀ x : PTerm, x.wt≤M → IsOTP x → ReadyP Ω N x →
       ∀ u g, g∈x.G u → IsOT g ∧ ReadyT Ω N g) ∧
    (∀ a : Term, Term.wt a≤M → IsOT a → ReadyT Ω N a →
       ∀ u g, g∈Term.G u a → IsOT g ∧ ReadyT Ω N g) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun x h=>by cases x; simp [PTerm.wt] at h,fun a h _ _ _ g e=>?_⟩
    cases a with
    | nil => simp [Term.G] at e
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    constructor
    · intro x hx X R u g m
      cases x with | D k xs =>
      cases k with
      | omega => exact R.elim
      | fin k =>
        simp only [PTerm.G] at m
        split at m
        · simp at m
        · rcases List.mem_cons.mp m with rfl|m
          · exact ⟨X.1,R.2.1⟩
          · exact ih.2 xs (by simp [PTerm.wt] at hx; omega) X.1 R.2.1 u g m
    · intro xs hx X R u g m
      cases xs with
      | nil => simp [Term.G] at m
      | cons x xs =>
        simp only [Term.G,List.mem_append] at m
        simp only [Term.wt] at hx
        exact m.elim (ih.1 x (by omega) X.1 R.1 u g) (ih.2 xs (by omega) X.2.1 R.2 u g)

theorem ready_of_OTBelow_aux (L : Ladder Ω) : ∀ M,
    (∀ x : PTerm, x.wt≤M → IsOTPBelow (.fin N) x → ReadyP Ω N x) ∧
    (∀ a : Term, Term.wt a≤M → IsOTBelow (.fin N) a → ReadyT Ω N a) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun x h=>by cases x; simp [PTerm.wt] at h,fun a h _=>?_⟩
    cases a with
    | nil => trivial
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    constructor
    · intro x hx X
      cases x with | D k xs =>
      cases k with
      | omega => exact (OrdIdx.not_omega_lt _ X.2.1).elim
      | fin k =>
        have P := ih.2 xs (by simp [PTerm.wt] at hx; omega) ⟨X.1.1,X.2.2⟩
        refine ⟨(OrdIdx.fin_lt_fin _ _).1 X.2.1,P,?_⟩
        apply (support_hull (N:=N) L k (val Ω N xs) (Term.wt xs)).2 xs le_rfl P
        intro g hg
        have s := (guard_subterms (Ω:=Ω) (N:=N) (Term.wt xs)).2 xs le_rfl X.1.1 P _ g hg
        exact strict_terms L s.1 X.1.1 s.2 P (X.1.2 g hg)
    · intro a ha A
      cases a with
      | nil => trivial
      | cons x xs =>
        simp only [Term.wt] at ha
        exact ⟨ih.1 x (by omega) ⟨A.1.1,A.2.1⟩,ih.2 xs (by omega) ⟨A.1.2.1,A.2.2⟩⟩

theorem strict_OTBelow (L : Ladder Ω) {a b : Term}
    (A : IsOTBelow (.fin N) a) (B : IsOTBelow (.fin N) b) (l : TLT a b) :
    val Ω N a < val Ω N b :=
  strict_terms L A.1 B.1 ((ready_of_OTBelow_aux L (Term.wt a)).2 a le_rfl A)
    ((ready_of_OTBelow_aux L (Term.wt b)).2 b le_rfl B) l


theorem psi_zero (L : Ladder Ω) (N v : ℕ) : psi Ω N v 0 = Ω v := by
  refine le_antisymm ?_ (Omega_le_psi L)
  apply le_of_not_gt
  intro bad
  have hx := lt_psi_mem bad
  have H := C_iff.1 hx
  clear hx bad
  generalize e : (0:O) = a at H
  have h : ∀ x, Hull Ω N v (core Ω N) a x → x < Ω v := by
    intro x T
    induction T with
    | low h => exact h
    | add _ _ p q => exact L.principal v p q
    | call _ h _ _ _ => exact (not_lt_zero (e.symm ▸ h)).elim
  exact (lt_irrefl _) (h _ H)

open DotBuchholzReference (Cut CutLt cut_wf index level levelTerm)

theorem valid_level_below (n : ℕ) : IsOTBelow (.fin (n+2)) (level n).val := by
  refine ⟨(level n).2.1,?_⟩
  change Term.SubscriptsLt (.fin (n+2)) [.D (.fin 0) [.D (.fin (n+1)) []]]
  exact ⟨⟨(OrdIdx.fin_lt_fin _ _).2 (by omega),
    ⟨⟨(OrdIdx.fin_lt_fin _ _).2 (by omega),trivial⟩,trivial⟩⟩,trivial⟩

theorem level_val (L : Ladder Ω) (n : ℕ) :
    val Ω (n+2) (level n).val = psi Ω (n+2) 0 (Ω (n+1)) := by
  change psi Ω (n+2) 0 (psi Ω (n+2) (n+1) 0 + 0) + 0 = _
  rw [add_zero,add_zero,psi_zero L]


mutual
theorem subP_mono {u v : OrdIdx} (e : u≤v) : ∀ x : PTerm, x.SubscriptsLt u → x.SubscriptsLt v := by
  intro x h
  cases x with | D w a =>
  exact ⟨((e.elim (OrdIdx.lt_trans h.1) (fun eq=>eq ▸ h.1))),subT_mono e _ h.2⟩
termination_by structural x => x
theorem subT_mono {u v : OrdIdx} (e : u≤v) : ∀ a : Term, Term.SubscriptsLt u a → Term.SubscriptsLt v a := by
  intro a h
  cases a with
  | nil => trivial
  | cons x xs => exact ⟨subP_mono e _ h.1,subT_mono e _ h.2⟩
termination_by structural a => a
end
theorem cut_value_le (L : Ladder Ω) (n : ℕ) :
    ∀ a : Cut, CutLt a (level n) → index a ≤ val Ω (n+2) a.val := by
  intro a
  induction a using WellFounded.induction cut_wf with
  | h a ih =>
    intro ha
    have A := (lemma_4_2_2 a.2.1 ha).2
    have AN : IsOTBelow (.fin (n+2)) a.val :=
      ⟨A.1,subT_mono (Or.inl ((OrdIdx.fin_lt_fin (n+1) (n+2)).2 (by omega))) _ A.2⟩
    refine not_lt.mp fun l=>?_
    obtain ⟨b,e⟩ := Ordinal.typein_surj CutLt (l.trans (Ordinal.typein_lt_type CutLt a))
    have ba : CutLt b a := (Ordinal.typein_lt_typein CutLt).1 (e.symm ▸ l)
    have bN := CutLt.trans ba ha
    have B := (lemma_4_2_2 b.2.1 bN).2
    exact ((ih b ba bN).trans_lt (strict_OTBelow L
      ⟨B.1,subT_mono (Or.inl ((OrdIdx.fin_lt_fin (n+1) (n+2)).2 (by omega))) _ B.2⟩ AN ba)).ne e

/-- A uniform comparison to the original guarded collapse (rather than
the previously used reflection approximation). -/
theorem index_level_le_guarded (L : Ladder Ω) (n : ℕ) :
    index (level n) ≤ psi Ω (n+2) 0 (Ω (n+1)) := by
  refine not_lt.mp fun l=>?_
  obtain ⟨a,e⟩ := Ordinal.typein_surj CutLt
    (l.trans (Ordinal.typein_lt_type CutLt (level n)))
  have ha : CutLt a (level n) := (Ordinal.typein_lt_typein CutLt).1 (e.symm ▸ l)
  have A := (lemma_4_2_2 a.2.1 ha).2
  have h := (cut_value_le L n a ha).trans_lt
    (strict_OTBelow L ⟨A.1,subT_mono (Or.inl ((OrdIdx.fin_lt_fin (n+1) (n+2)).2 (by omega))) _ A.2⟩ (valid_level_below n) ha)
  rw [level_val L n] at h
  exact h.ne e


section Parts
def sumL (xs : List O) : O := xs.foldr (·+·) 0
abbrev Desc (xs : List O) := xs.Pairwise (·≥·)
abbrev Principal (x : O) : Prop := 0<x ∧ IsPrincipal (·+·) x
abbrev Heads (xs : List O) := ∀ x∈xs, Principal x

theorem sumL_append (xs ys : List O) : sumL (xs++ys) = sumL xs + sumL ys := by
  induction xs with
  | nil => simp [sumL]
  | cons h t ih => simpa only [List.cons_append,sumL,List.foldr_cons,add_assoc] using (congrArg (h+·) ih)

theorem sumL_repl (n : ℕ) (x : O) : sumL (List.replicate n x) = x * (n:O) := by
  induction n with
  | zero => simp [sumL]
  | succ n ih =>
    rw [List.replicate_succ]
    change x+sumL (List.replicate n x)=_
    rw [ih]
    calc
      x+x*(n:O) = x*((1:ℕ):O)+x*(n:O) := by rw [Nat.cast_one,mul_one]
      _ = x*((1+n:ℕ):O) := by rw [Nat.cast_add,mul_add]
      _ = x*((n+1:ℕ):O) := by rw [Nat.add_comm 1 n]

theorem head_le_sumL {x : O} {xs : List O} (h : x∈xs) : x ≤ sumL xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|l
    · exact le_self_add
    · exact (ih l).trans le_add_self

theorem sumL_lt_of {a : O} (p : Principal a) {xs : List O}
    (H : ∀ x∈xs,x<a) : sumL xs<a := by
  induction xs with
  | nil => exact p.1
  | cons x xs ih => exact p.2 (H x List.mem_cons_self) (ih fun y h=>H y (List.mem_cons_of_mem _ h))

theorem parts_ex (a : O) : ∃ xs : List O, sumL xs=a ∧ Desc xs ∧ Heads xs := by
  induction a using Ordinal.CNF.rec ω with
  | H0 => exact ⟨[],rfl,.nil,by intro x h; cases h⟩
  | H a h ih =>
    let p : O := ω ^ log ω a
    let c : O := a/p
    let u : O := a%p
    have pos : 0<p := opow_pos _ omega0_pos
    have cu : c<ω := div_opow_log_lt a one_lt_omega0
    obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 cu
    obtain ⟨xs,r,s,T⟩ := ih
    have hsum : sumL (List.replicate n p ++ xs)=a := by
      rw [sumL_append,sumL_repl,←en,r]
      exact div_add_mod _ _
    refine ⟨List.replicate n p ++ xs,hsum,?_,?_⟩
    · unfold Desc
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),s,?_⟩
      intro x hx y hy
      have e := List.eq_of_mem_replicate hx
      subst x
      exact ((head_le_sumL hy).trans_eq r |>.trans_lt (Ordinal.mod_lt a pos.ne')).le
    · intro x hx
      rcases List.mem_append.mp hx with l|l
      · rw [List.eq_of_mem_replicate l]
        exact ⟨pos,isPrincipal_add_omega0_opow _⟩
      · exact T x l

theorem parts_injective {xs ys : List O} (hx : Desc xs) (hy : Desc ys)
    (px : Heads xs) (py : Heads ys) (e : sumL xs = sumL ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      exact ((py y List.mem_cons_self).1.trans_le (head_le_sumL List.mem_cons_self)).ne e |>.elim
  | cons x xs ih =>
    cases ys with
    | nil => exact ((px x List.mem_cons_self).1.trans_le (head_le_sumL List.mem_cons_self)).ne e.symm |>.elim
    | cons y ys =>
      have skip {a b : O} {u v : List O} (ss : Desc (a::u)) (p : Principal b)
          (lt : a<b) : sumL (a::u)<sumL (b::v) := by
        refine (sumL_lt_of p (fun z hz=>?_)).trans_le (head_le_sumL List.mem_cons_self)
        rcases List.mem_cons.mp hz with rfl|hz
        · exact lt
        · exact (((List.pairwise_cons.mp ss).1 _ hz).trans_lt lt)
      rcases lt_trichotomy x y with l|rfl|l
      · exact ((skip hx (py y List.mem_cons_self) l).ne e).elim
      · congr 1
        exact ih hx.tail hy.tail (fun z m=>px z (List.mem_cons_of_mem _ m))
          (fun z m=>py z (List.mem_cons_of_mem _ m)) ((add_left_cancel e : sumL xs=sumL ys))
      · exact ((skip hy (px x List.mem_cons_self) l).ne e.symm).elim

/-- Trim just the smaller suffix absorbed by the new leading summand. -/
noncomputable def merge (xs ys : List O) : List O :=
  match ys with
  | [] => xs
  | y::ys => xs.takeWhile (fun x=>decide (y≤x)) ++ y::ys

theorem merge_mem {xs ys : List O} {x : O} (h : x∈merge xs ys) : x∈xs ∨ x∈ys := by
  cases ys with
  | nil => exact Or.inl h
  | cons y ys =>
    unfold merge at h
    rcases List.mem_append.mp h with m|m
    · exact Or.inl ((List.takeWhile_sublist _).subset m)
    · exact Or.inr m

private theorem takes {α : Type*} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a::as, x, h => by
      cases e : p a with
      | false => simp [e] at h
      | true =>
        simp only [List.takeWhile_cons,e,ite_true,List.mem_cons] at h
        rcases h with rfl|m
        · exact e
        · exact takes m

theorem merge_desc {xs ys : List O} (X : Desc xs) (Y : Desc ys) : Desc (merge xs ys) := by
  cases ys with
  | nil => exact X
  | cons y ys =>
    change List.Pairwise (·≥·) (xs.takeWhile (fun a=>decide (y≤a)) ++ y::ys)
    rw [List.pairwise_append]
    refine ⟨X.sublist (List.takeWhile_sublist _),Y,?_⟩
    intro x hx z hz
    have h : y≤x := by simpa using takes hx
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact ((List.pairwise_cons.mp Y).1 z hz).trans h

theorem merge_sum {xs ys : List O} (X : Desc xs) (Y : Heads ys) :
    sumL (merge xs ys)=sumL xs+sumL ys := by
  cases ys with
  | nil => simp [merge,sumL]
  | cons y ys =>
    induction xs with
    | nil => simp [merge,sumL]
    | cons x xs ih =>
      by_cases e : y≤x
      · simp only [merge,List.takeWhile_cons,decide_eq_true e,if_true,List.cons_append]
        change x+sumL (merge xs (y::ys))= (x+sumL xs)+sumL (y::ys)
        rw [ih X.tail,add_assoc]
      · simp only [merge,List.takeWhile_cons,decide_eq_false_iff_not.mpr e,Bool.false_eq_true,if_false,List.nil_append]
        change y+sumL ys = sumL (x::xs)+(y+sumL ys)
        have yp := Y y List.mem_cons_self
        have lt := sumL_lt_of yp (xs:=x::xs) fun z hz=>by
          rcases List.mem_cons.mp hz with rfl|hz
          · exact lt_of_not_ge e
          · exact ((List.pairwise_cons.mp X).1 z hz).trans_lt (lt_of_not_ge e)
        rw [←add_assoc,yp.2.add_eq_right lt]
end Parts

theorem C_parts (L : Ladder Ω) {v a x} (h : C Ω N v a x) :
    ∃ xs : List O, sumL xs=x ∧ Desc xs ∧ Heads xs ∧ ∀ z∈xs, C Ω N v a z := by
  have w := C_iff.1 h
  clear h
  induction w with
  | @low x h =>
    obtain ⟨xs,e,d,p⟩ := parts_ex x
    refine ⟨xs,e,d,p,fun z m=>C_low ?_⟩
    exact ((head_le_sumL m).trans_eq e).trans_lt h
  | add _ _ ih jh =>
    obtain ⟨xs,ex,dx,px,HX⟩ := ih
    obtain ⟨ys,ey,dy,py,HY⟩ := jh
    refine ⟨merge xs ys,by rw [merge_sum dx py,ex,ey],merge_desc dx dy,?_,?_⟩
    · exact fun z m=>(merge_mem m).elim (px z) (py z)
    · exact fun z m=>(merge_mem m).elim (HX z) (HY z)
  | @call u x un l g h _ =>
    refine ⟨[psi Ω N u x],by simp [sumL,psi],by simp,?_ ,?_⟩
    · intro z m
      rw [List.mem_singleton.mp m]
      exact ⟨(L.pos u).trans_le (Omega_le_psi L),psi_principal L⟩
    · intro z m
      rw [List.mem_singleton.mp m]
      exact C_call un l g (C_iff.2 h)

theorem psi_inj_admitted (L : Ladder Ω) {u v a b} (U : u<N) (V : v<N)
    (A : C Ω N u a a) (B : C Ω N v b b) (e : psi Ω N u a = psi Ω N v b) :
    u=v ∧ a=b := by
  have arg {j k a b} (lt : j<k) : psi Ω N j a < psi Ω N k b :=
    (psi_lt L).trans_le ((L.strictMono.monotone lt).trans (Omega_le_psi L))
  have uv : u=v := by
    rcases lt_trichotomy u v with l|q|l
    · exact ((arg l).ne e).elim
    · exact q
    · exact ((arg l).ne e.symm).elim
  subst v
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy a b with l|q|l
  · exact ((psi_strict_of_guard L U l A).ne e).elim
  · exact q
  · exact ((psi_strict_of_guard L U l B).ne e.symm).elim

theorem invert_principal (L : Ladder Ω) {v a y} (H : C Ω N v a y)
    (V : Ω v≤y) (P : IsPrincipal (·+·) y) :
    ∃ u<N, ∃ b<a, C Ω N u b b ∧ C Ω N v a b ∧ y=psi Ω N u b := by
  have w := C_iff.1 H
  clear H
  induction w with
  | low l => exact (l.not_ge V).elim
  | @add x y _ _ ix iy =>
    by_cases hx : x=x+y
    · exact (ix (by rw [hx]; exact V) (by rw [hx]; exact P)) |> fun ⟨u,n,b,l,g,h,e⟩=>⟨u,n,b,l,g,h,hx.symm.trans e⟩
    · by_cases hy : y=x+y
      · exact (iy (by rw [hy]; exact V) (by rw [hy]; exact P)) |> fun ⟨u,n,b,l,g,h,e⟩=>⟨u,n,b,l,g,h,hy.symm.trans e⟩
      · exact (lt_irrefl _ (P (lt_of_le_of_ne le_self_add hx) (lt_of_le_of_ne le_add_self hy))).elim
  | @call u x n l g h ih => exact ⟨u,n,x,l,g,C_iff.2 h,rfl⟩

theorem invert_call (L : Ladder Ω) {u v a b} (U : u<N) (V : v≤u)
    (G : C Ω N u b b) (H : C Ω N v a (psi Ω N u b)) :
    b<a ∧ C Ω N v a b := by
  obtain ⟨w,wn,x,l,guard,h,cor⟩ :=
    invert_principal L H ((L.strictMono.monotone V).trans (Omega_le_psi L)) (psi_principal L)
  obtain ⟨-,rfl⟩ := psi_inj_admitted L U wn G guard cor
  exact ⟨l,h⟩

theorem pval_strict (L : Ladder Ω) {x y : PTerm}
    (X : IsOTP x) (Y : IsOTP y) (A : ReadyP Ω N x) (B : ReadyP Ω N y)
    (l : PLT x y) : valP Ω N x < valP Ω N y :=
  (compare_aux L (x.wt+y.wt)).1 x y le_rfl X Y A B l

theorem ord_heads (L : Ladder Ω) {a : Term} (A : IsOT a) (R : ReadyT Ω N a) :
    Desc (a.map (valP Ω N)) ∧ Heads (a.map (valP Ω N)) := by
  induction a with
  | nil => exact ⟨.nil,by simp [Heads]⟩
  | cons x xs ih =>
    obtain ⟨d,p⟩ := ih A.2.1 R.2
    constructor
    · change List.Pairwise (·≥·) (valP Ω N x :: xs.map (valP Ω N))
      refine .cons ?_ d
      intro b h
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
      rcases A.2.2 y m with l|rfl
      · exact (pval_strict L (isOT_mem A.2.1 m) A.1 (R.2.mem m) R.1 l).le
      · exact le_rfl
    · intro b h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨valP_pos L R.1,valP_principal L R.1⟩
      · exact p b h

theorem val_sum (Ω : ℕ→O) (N : ℕ) (a : Term) :
    sumL (a.map (valP Ω N)) = val Ω N a := by
  induction a with
  | nil => rfl
  | cons x a ih => change valP Ω N x + sumL (a.map (valP Ω N)) = _
                   rw [ih]; rfl

theorem C_val_heads (L : Ladder Ω) {v a} {xs : Term}
    (A : IsOT xs) (R : ReadyT Ω N xs) (H : C Ω N v a (val Ω N xs)) :
    ∀ x∈xs, C Ω N v a (valP Ω N x) := by
  obtain ⟨S,e,DS,PS,z⟩ := C_parts L H
  obtain ⟨D,P⟩ := ord_heads L A R
  have eq := parts_injective D DS P PS ((val_sum _ _ _).trans e.symm)
  intro x m
  exact z _ (eq ▸ List.mem_map_of_mem m)

theorem C_support_back (L : Ladder Ω) (v : ℕ) (a : O) : ∀ M,
    (∀ x : PTerm, x.wt≤M → IsOTP x → ReadyP Ω N x → C Ω N v a (valP Ω N x) →
      ∀ g∈x.G (.fin v), val Ω N g < a) ∧
    (∀ xs : Term, Term.wt xs≤M → IsOT xs → ReadyT Ω N xs → C Ω N v a (val Ω N xs) →
      ∀ g∈Term.G (.fin v) xs, val Ω N g < a) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun x h=>by cases x; simp [PTerm.wt] at h,fun xs h _ _ _ g l=>?_⟩
    cases xs with
    | nil => simp [Term.G] at l
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    constructor
    · intro x hx X R C g l
      cases x with | D k xs =>
      cases k with
      | omega => exact R.elim
      | fin k =>
        simp only [PTerm.G] at l
        split at l
        · simp at l
        · rename_i h
          have w := invert_call L R.1 (Nat.le_of_not_gt (fun h'=>h ((OrdIdx.fin_lt_fin _ _).2 h')))
            R.2.2 C
          rcases List.mem_cons.mp l with rfl|l
          · exact w.1
          · exact ih.2 xs (by simp [PTerm.wt] at hx; omega) X.1 R.2.1 w.2 g l
    · intro xs hx X R HC g l
      cases xs with
      | nil => simp [Term.G] at l
      | cons x xs =>
        simp only [Term.wt] at hx
        have head := C_val_heads L X R HC
        have all : ∀ ys : Term, (∀ y∈ys,C Ω N v a (valP Ω N y)) →
            C Ω N v a (val Ω N ys) := by
          intro ys D
          induction ys with
          | nil => exact C_low (L.pos _)
          | cons y ys I =>
            exact C_add (D y List.mem_cons_self) (I (fun z h=>D z (List.mem_cons_of_mem _ h)))
        have tail := all xs fun y m=>head y (List.mem_cons_of_mem _ m)
        simp only [Term.G,List.mem_append] at l
        exact l.elim (ih.1 x (by omega) X.1 R.1 (head x List.mem_cons_self) g)
          (ih.2 xs (by omega) X.2.1 R.2 tail g)


noncomputable def mergeT (Ω : ℕ→O) (N : ℕ) (xs ys : Term) : Term :=
  match ys with
  | [] => xs
  | y::ys => xs.takeWhile (fun x=>decide (valP Ω N y≤valP Ω N x)) ++ y::ys

theorem mergeT_mem {xs ys : Term} {z : PTerm} (m : z ∈ mergeT Ω N xs ys) :
    z∈xs ∨ z∈ys := by
  cases ys with
  | nil => exact Or.inl m
  | cons y ys =>
    unfold mergeT at m
    rcases List.mem_append.mp m with h|h
    · exact Or.inl ((List.takeWhile_sublist _).subset h)
    · exact Or.inr h

theorem mergeT_map (Ω : ℕ→O) (N : ℕ) (xs ys : Term) :
    (mergeT Ω N xs ys).map (valP Ω N) =
      merge (xs.map (valP Ω N)) (ys.map (valP Ω N)) := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    simp only [mergeT,merge,List.map_cons,List.map_append]
    congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : valP Ω N y ≤ valP Ω N x
      · simp [e,ih]
      · simp [e]

theorem ple_of_val_le (L : Ladder Ω) {x y : PTerm} (X : IsOTP x) (Y : IsOTP y)
    (A : ReadyP Ω N x) (B : ReadyP Ω N y) (l : valP Ω N x ≤ valP Ω N y) : PLE x y := by
  rcases PLT_trichotomy x y with h|rfl|h
  · exact Or.inl h
  · exact Or.inr rfl
  · exact (l.not_gt (pval_strict L Y X B A h)).elim

theorem normalized_of_desc (L : Ladder Ω) {xs : Term}
    (h : Desc (xs.map (valP Ω N))) (W : ∀ x∈xs, IsOTPBelow (.fin N) x ∧ ReadyP Ω N x) :
    IsOTBelow (.fin N) xs := by
  induction xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons x xs ih =>
    have p := W x List.mem_cons_self
    have d := List.pairwise_cons.mp h
    have t := ih d.2 (fun z zM=>W z (List.mem_cons_of_mem _ zM))
    refine ⟨⟨p.1.1,t.1,fun y m=>?_⟩,⟨p.1.2,t.2⟩⟩
    have y := W y (List.mem_cons_of_mem _ m)
    exact ple_of_val_le L y.1.1 p.1.1 y.2 p.2 (d.1 _ (List.mem_map_of_mem m))

theorem add_normal (L : Ladder Ω) {xs ys : Term}
    (X : IsOTBelow (.fin N) xs) (Y : IsOTBelow (.fin N) ys) :
    IsOTBelow (.fin N) (mergeT Ω N xs ys) ∧
      val Ω N (mergeT Ω N xs ys) = val Ω N xs + val Ω N ys := by
  have RX := (ready_of_OTBelow_aux L (Term.wt xs)).2 xs le_rfl X
  have RY := (ready_of_OTBelow_aux L (Term.wt ys)).2 ys le_rfl Y
  obtain ⟨DX,PX⟩ := ord_heads L X.1 RX
  obtain ⟨DY,PY⟩ := ord_heads L Y.1 RY
  constructor
  · refine normalized_of_desc L (?_) (fun z m=>?_ )
    · rw [mergeT_map]
      exact merge_desc DX DY
    · rcases mergeT_mem m with q|q
      · exact ⟨⟨isOT_mem X.1 q,Term.subscriptsLt_mem X.2 q⟩,RX.mem q⟩
      · exact ⟨⟨isOT_mem Y.1 q,Term.subscriptsLt_mem Y.2 q⟩,RY.mem q⟩
  · rw [←val_sum,mergeT_map,merge_sum DX PY,val_sum,val_sum]

theorem TLT_of_val_lt (L : Ladder Ω) {a b : Term}
    (A : IsOTBelow (.fin N) a) (B : IsOTBelow (.fin N) b) (l : val Ω N a < val Ω N b) :
    TLT a b := by
  rcases TLT_trichotomy a b with m|rfl|m
  · exact m
  · exact (lt_irrefl _ l).elim
  · exact (l.asymm (strict_OTBelow L B A m)).elim

theorem principal_normal (L : Ladder Ω) {u a} {t : Term} (U : u<N)
    (OT : IsOTBelow (.fin N) t) (e : val Ω N t=a) (G : C Ω N u a a) :
    IsOTBelow (.fin N) [.D (.fin u) t] := by
  have R := (ready_of_OTBelow_aux L (Term.wt t)).2 t le_rfl OT
  have h := (C_support_back (N:=N) L u a (Term.wt t)).2 t le_rfl OT.1 R
    (by simpa only [e] using G)
  refine ⟨⟨⟨OT.1,fun g m=>?_⟩,trivial,by simp⟩,
     ⟨⟨(OrdIdx.fin_lt_fin _ _).2 U,OT.2⟩,trivial⟩⟩
  have rp := (guard_subterms (Ω:=Ω) (N:=N) (Term.wt t)).2 t le_rfl OT.1 R _ g m
  have numeric : val Ω N g < val Ω N t := by rw [e]; exact h g m
  -- Avoid needing a fresh subscript argument for the support subterm:
  -- its admission already encodes the same finite signature.
  rcases TLT_trichotomy g t with l|rfl|l
  · exact l
  · exact (lt_irrefl _ numeric).elim
  · exact (numeric.asymm (strict_terms L OT.1 rp.1 R rp.2 l)).elim

/-- Exact coverage: a finite, guarded additive hull from the standard
base 1 consists of actual executable OT representatives. -/
theorem guarded_surj (L : Ladder Ω) (base : Ω 0=1) {a x} (hx : C Ω N 0 a x) :
    ∃ t : Term, IsOTBelow (.fin N) t ∧ val Ω N t=x := by
  have H := C_iff.1 hx
  clear hx
  induction H with
  | @low x lt =>
    rw [base] at lt
    have one : Order.succ (0:O)=1 := by rw [Order.succ_eq_add_one,zero_add]
    obtain rfl : x=0 := (Order.lt_succ_iff.1 (one.symm ▸ lt)).antisymm zero_le
    exact ⟨[],⟨trivial,trivial⟩,rfl⟩
  | add _ _ il ir =>
    obtain ⟨l,L',e⟩ := il
    obtain ⟨r,R',f⟩ := ir
    obtain ⟨A,B⟩ := add_normal L L' R'
    exact ⟨mergeT Ω N l r,A,by rw [B,e,f]⟩
  | @call u x n l g h ih =>
    obtain ⟨t,T,W⟩ := ih
    refine ⟨[.D (.fin u) t],principal_normal L n T W g,?_⟩
    change psi Ω N u (val Ω N t)+0=psi Ω N u x
    rw [add_zero,W]

/-- No slack between the finite Carlson cut and Buchholz's original
guarded semantic collapse. -/
theorem index_level_eq_guarded (L : Ladder Ω) (base : Ω 0=1) (n : ℕ) :
    index (level n) = psi Ω (n+2) 0 (Ω (n+1)) := by
  refine le_antisymm (index_level_le_guarded L n) ?_
  rw [←level_val L n]
  have all : ∀ a : Cut, CutLt a (level n) → val Ω (n+2) a.val ≤ index a := by
    intro a
    induction a using WellFounded.induction cut_wf with
    | h a ih =>
      intro ha
      have A := (lemma_4_2_2 a.2.1 ha).2
      have AN : IsOTBelow (.fin (n+2)) a.val :=
        ⟨A.1,subT_mono (Or.inl ((OrdIdx.fin_lt_fin (n+1) (n+2)).2 (by omega))) _ A.2⟩
      refine not_lt.mp fun l=>?_
      have w : index a < psi Ω (n+2) 0 (Ω (n+1)) :=
        (l.trans (strict_OTBelow L AN (valid_level_below n) ha)).trans_eq (level_val L n)
      obtain ⟨t,T,e⟩ := guarded_surj L base (lt_psi_mem w)
      have tA := TLT_of_val_lt L T AN (e.symm ▸ l)
      let q : Cut := ⟨t,T.1,TLT_trans tA a.2.2⟩
      have qA : CutLt q a := tA
      have h := (ih q qA (CutLt.trans qA ha)).trans_lt (Ordinal.typein_lt_typein CutLt |>.2 qA)
      exact h.ne e
  refine not_lt.mp fun l=>?_
  have h : index (level n) < psi Ω (n+2) 0 (Ω (n+1)) := l.trans_eq (level_val L n)
  obtain ⟨t,T,e⟩ := guarded_surj L base (lt_psi_mem h)
  have tA := TLT_of_val_lt L T (valid_level_below n) (e.symm ▸ l)
  let q : Cut := ⟨t,T.1,TLT_trans tA (level n).2.2⟩
  have qA : CutLt q (level n) := tA
  exact ((all q qA).trans_lt ((Ordinal.typein_lt_typein CutLt).2 qA)).ne e


/-- Transfer one side of a hull comparison when all earlier
low-index calls already agree. No assumption on high calls is needed:
their outputs cannot participate below the cardinal cut. -/
theorem hull_clip_transfer (L : Ladder Ω) {K M r a} (kr : r≤K) (mr : r≤M)
    (ha : a ≤ Ω r)
    (ih : ∀ b<a, ∀ u<r, (C Ω K u b b ↔ C Ω M u b b) ∧ psi Ω K u b = psi Ω M u b)
    {v x} (h : C Ω K v a x) (hx : x<Ω r) : C Ω M v a x := by
  have h' := C_iff.1 h
  clear h
  induction h' with
  | low h => exact C_low h
  | add _ _ ihx ihy => exact C_add (ihx (le_self_add.trans_lt hx)) (ihy (le_add_self.trans_lt hx))
  | @call u b k ba g h hb =>
    change psi Ω K u b < Ω r at hx
    have ur : u<r := by
      by_contra e
      exact hx.not_ge ((L.strictMono.monotone (Nat.le_of_not_gt e)).trans (Omega_le_psi L))
    have h' := ih b ba u ur
    change C Ω M v a (psi Ω K u b)
    rw [h'.2]
    exact C_call (ur.trans_le mr) ba (h'.1.1 g) (hb (ba.trans_le ha))

/-- A finite cardinal horizon is genuine: adding arbitrary further
collapse symbols changes nothing below Ω_r when the input is ≤ Ω_r. -/
theorem semantic_horizon (L : Ladder Ω) {K M r : ℕ} (kr : r≤K) (mr : r≤M) :
    ∀ a : O, a ≤ Ω r →
      (∀ v x, x < Ω r → (C Ω K v a x ↔ C Ω M v a x)) ∧
      (∀ v<r, psi Ω K v a = psi Ω M v a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have E (b : O) (l : b<a) (u : ℕ) (ur : u<r) :
        (C Ω K u b b ↔ C Ω M u b b) ∧ psi Ω K u b = psi Ω M u b := by
      have br := l.trans_le ha
      obtain ⟨i,j⟩ := ih b l br.le
      exact ⟨i u b br,j u ur⟩
    have H (v : ℕ) (x : O) (xr : x<Ω r) : C Ω K v a x ↔ C Ω M v a x :=
      ⟨fun h=>hull_clip_transfer L kr mr ha E h xr,
       fun h=>hull_clip_transfer L mr kr ha
         (fun b l u ur=>⟨(E b l u ur).1.symm,(E b l u ur).2.symm⟩) h xr⟩
    refine ⟨H,fun v vr=>?_⟩
    rw [psi_eq,psi_eq]
    have setEq : {x | x<Ω (v+1) ∧ ¬ C Ω K v a x} =
        {x | x<Ω (v+1) ∧ ¬ C Ω M v a x} := by
      ext x; constructor <;> rintro ⟨l,q⟩
      · exact ⟨l,fun h=>q ((H v x (l.trans_le (L.strictMono.monotone vr))).2 h)⟩
      · exact ⟨l,fun h=>q ((H v x (l.trans_le (L.strictMono.monotone vr))).1 h)⟩
    unfold missing
    rw [setEq]

theorem index_level_exact (L : Ladder Ω) (base : Ω 0=1) (n : ℕ) :
    index (level n) = psi Ω (n+1) 0 (Ω (n+1)) := by
  rw [index_level_eq_guarded L base,
    (semantic_horizon L (K:=n+2) (M:=n+1) (r:=n+1) (by omega) le_rfl _ le_rfl).2 0 (by omega)]

#print axioms psi_lt
#print axioms psi_strict_of_guard
#print axioms C_initial
#print axioms strict_OTBelow
#print axioms index_level_le_guarded
#print axioms guarded_surj
#print axioms index_level_eq_guarded
#print axioms semantic_horizon
#print axioms index_level_exact
end LogicUnity.CrossRepo.DotBuchholzWilken

