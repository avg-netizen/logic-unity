import LogicUnity.CrossRepo.RoadFootBuchholz
import LogicUnity.CrossRepo.RoadFootRankAll

/-!
# Words and Buchholz's notation

`Bz.ex_low`: the terms D_0 τ all of whose levels are ≤ m go into the bottom level of every tower of m + 1 levels, with the order kept. With
`RoadFootBuchholz` and `RoadFootRankAll.start_eq`:
* `start_nu`: the rank of the word 0 (n + 2) is the order type of the terms D_0 τ in the (n + 1)-collapse of X ↦ ω^X, that is in Buchholz's
  notation with D_0, …, D_n;
* `sup_nu`: the supremum over all n is the order type of the terms D_0 τ in Buchholz's notation with all D_n.
Any (n + 1)-collapse will do, they are isomorphic; `start_psi`, `sup_psi`: with the term system `Psi` of `RnDilatorIteratedCollapse`.
-/

namespace LogicUnity.CrossRepo.RoadFootBuchholz
open Ordinal Set
open RnDilatorIteratedCollapse (CNF cnf_lt_iff NuCollapse omegaDilator Psi)
open RoadFootLevels RoadFootTwoAll RoadFootReachEnds LogicUnity.FoothillSystems

/-! ### Codes for lists -/
section cd
variable {m : ℕ} {T : Type} [LinearOrder T] (N : Lv m T)
abbrev Cg : Type := {q : T // ∃ x z h, q = N.c x z h}
variable {N}
theorem o_cg (a : Cg N) : N.o < a.1 := by obtain ⟨_, x, z, h, rfl⟩ := a; exact o_c N h
theorem o_dcg {k} (hk : k ≤ m) (a : Cg N) : N.o < N.d k a.1 := by obtain ⟨_, x, z, h, rfl⟩ := a; exact N.B4 h hk
theorem d_dcg {j k q} (hj : j < k) (hk : k ≤ m) (a : Cg N) : N.d j q < N.d k a.1 := by obtain ⟨_, x, z, h, rfl⟩ := a; exact N.A3 h hj hk
def stp (a : Cg N) (y : T) : Cg N := ⟨ad N a.1 y (o_cg a), _, _, _, rfl⟩
def cdl : Cg N → List T → Cg N
  | a, [] => a
  | a, y :: l => cdl (stp a y) l
theorem stp_gt (a : Cg N) (y) : a.1 < (stp a y).1 := lt_ad N _
theorem stp_lt {a a' : Cg N} {y y'} (l : y < y') (k : a.1 < (stp a' y').1) : (stp a y).1 < (stp a' y').1 := ad_lt N _ _ l k
theorem cdl_ge : ∀ (l : List T) (a : Cg N), a.1 ≤ (cdl a l).1
  | [], _ => le_rfl
  | y :: l, a => (stp_gt a y).le.trans (cdl_ge l _)
theorem cdl_lt {a' : Cg N} {y'} : ∀ (l : List T) (a : Cg N), (∀ y ∈ l, y < y') → a.1 < (stp a' y').1 → (cdl a l).1 < (stp a' y').1
  | [], _, _, h => h
  | y :: l, a, h, k => cdl_lt l _ (fun z hz => h z (List.mem_cons_of_mem _ hz)) (stp_lt (h y List.mem_cons_self) k)
theorem cdl_par {j e} (hj : j < m) : ∀ (l : List T) (a : Cg N), (N.P j e (cdl a l).1 → N.P j e a.1 ∨ e = N.o ∨ ∃ t ∈ l, N.P j e t) ∧ (N.P j e a.1 → N.P j e (cdl a l).1)
  | [], _ => ⟨.inl, id⟩
  | y :: l, a => by
    have h := cdl_par (e := e) hj l (stp a y)
    have h' := par_ad (x := a.1) (y := y) (e := e) N (o_cg a) hj
    refine ⟨fun k => ?_, fun k => h.2 (h'.2 (.inl k))⟩
    rcases h.1 k with k | k | ⟨t, ht, k⟩
    · rcases h'.1 k with k | k | k
      · exact .inl k
      · exact .inr (.inr ⟨y, List.mem_cons_self, k⟩)
      · exact .inr (.inl k)
    · exact .inr (.inl k)
    · exact .inr (.inr ⟨t, List.mem_cons_of_mem _ ht, k⟩)
/-- The code keeps the order of the lists. -/
theorem cdl_mono {X : Type} [LinearOrder X] {f : X → T} {l l' : List X} (h : l.Pairwise (· ≥ ·)) (hf : ∀ x ∈ l, ∀ y ∈ l', x < y → f x < f y) (q : List.Lex (· < ·) l l') :
    ∀ a : Cg N, (cdl a (l.map f)).1 < (cdl a (l'.map f)).1 := by
  induction q with
  | nil => exact fun a => (stp_gt a _).trans_le (cdl_ge _ _)
  | @rel a₁ l₁ a₂ l₂ q =>
    refine fun a => lt_of_lt_of_le (cdl_lt (a' := a) (y' := f a₂) ((a₁ :: l₁).map f) a (fun y hy => ?_) (stp_gt a _)) (cdl_ge _ _)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine hf x hx _ List.mem_cons_self ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact q
    · exact lt_of_le_of_lt ((List.pairwise_cons.1 h).1 _ hx) q
  | cons q ih => exact fun a => ih (List.pairwise_cons.1 h).2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) _
end cd

variable {X : Type} [LinearOrder X]
namespace Bz
/-- Recursion on terms. -/
theorem ex_rec {m : ℕ} (B : Bz m X) {β : Type} (H : ℕ → List β → β) : ∃ f : X → β, ∀ x, f x = H (B.lv x) ((B.arg x).1.map f) := by
  refine ⟨B.wf.fix fun x f => H (B.lv x) ((B.arg x).1.attach.map fun y => f y.1 y.2), fun x => ?_⟩
  rw [WellFounded.fix_eq]
  congr 1
  exact List.attach_map_val (l := (B.arg x).1) (f := fun y => B.wf.fix (C := fun _ => β) (fun x f => H (B.lv x) ((B.arg x).1.attach.map fun y => f y.1 y.2)) y)
/-- All levels in x are ≤ n. -/
inductive Her {m : ℕ} (B : Bz m X) (n : ℕ) : X → Prop
  | mk {x} : B.lv x ≤ n → (∀ y ∈ (B.arg x).1, Her B n y) → Her B n x

section low
variable {m' m : ℕ} (B : Bz m' X) {T : Type} [LinearOrder T] (N : Lv m T)
/-- **Terms with levels ≤ m go into every tower of m + 1 levels.** -/
theorem ex_low : ∃ g : X → T, ∀ x y, B.Her m x → B.Her m y → B.lv x = 0 → B.lv y = 0 → x < y → N.d 0 (g x) < N.d 0 (g y) := by
  let a0 : Cg N := ⟨N.c N.o N.o1 N.o_lt, _, _, _, rfl⟩
  obtain ⟨sz, hsz⟩ := B.ex_rec (β := ℕ) fun _ l => 1 + l.sum
  obtain ⟨f, hf⟩ := B.ex_rec (β := T) fun k l => N.d k (cdl a0 l).1
  let S : CNF X → ℕ := fun τ => (τ.1.map sz).sum
  let cd : CNF X → Cg N := fun τ => cdl a0 (τ.1.map f)
  let HH : CNF X → Prop := fun τ => ∀ y ∈ τ.1, B.Her m y
  have hf' : ∀ x, f x = N.d (B.lv x) (cd (B.arg x)).1 := hf
  have s1 : ∀ x, S (B.arg x) < sz x := fun x => by rw [hsz x]; change S (B.arg x) < 1 + S (B.arg x); omega
  have s2 : ∀ {τ : CNF X} {y}, y ∈ τ.1 → sz y ≤ S τ := fun h => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
  have s3 : ∀ {j x τ}, B.Vis j x τ → HH τ → S (B.arg x) < S τ ∧ HH (B.arg x) := fun h => by
    induction h with
    | pt a _ => intro k; obtain ⟨_, k⟩ := k _ a; exact ⟨(s1 _).trans_le (s2 a), k⟩
    | go a _ _ ih => intro k; obtain ⟨_, k⟩ := k _ a; exact ⟨(ih k).1.trans ((s1 _).trans_le (s2 a)), (ih k).2⟩
  have vA : ∀ n, ∀ τ, S τ ≤ n → HH τ → ∀ j < m, ∀ e, N.P j e (cd τ).1 → N.P j e a0.1 ∨ e = N.o ∨ ∃ x, B.Vis j x τ ∧ e = f x := by
    intro n
    induction n with
    | zero =>
      intro τ h _ j hj e k
      rcases (cdl_par hj _ _).1 k with k | k | ⟨t, ht, k⟩
      · exact .inl k
      · exact .inr (.inl k)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        have := s1 y; have := s2 hy; omega
    | succ n ih =>
      intro τ h hh j hj e k
      rcases (cdl_par hj _ _).1 k with k | k | ⟨t, ht, k⟩
      · exact .inl k
      · exact .inr (.inl k)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        obtain ⟨hl, hy'⟩ := hh y hy
        rcases le_or_gt (B.lv y) j with l | l
        · rw [hf', N.A4 l hj, ← hf'] at k
          exact .inr (.inr ⟨y, .pt hy l, k⟩)
        · rw [hf', N.A4' l hl] at k
          have := s1 y; have := s2 hy
          rcases ih _ (by omega) hy' j hj e k with k | k | ⟨x, hx, k⟩
          · exact .inl k
          · exact .inr (.inl k)
          · exact .inr (.inr ⟨x, .go hy l hx, k⟩)
  have main : ∀ n, ∀ ρ τ, S ρ + S τ ≤ n → HH ρ → HH τ → ρ < τ → (cd ρ).1 < (cd τ).1 ∧
      ∀ k ≤ m, (∀ σ, Gi B.lv B.arg k ρ σ → σ < τ) → N.d k (cd ρ).1 < N.d k (cd τ).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro ρ τ h hρ hτ l
    have c0 : (cd ρ).1 < (cd τ).1 := by
      refine cdl_mono ρ.2 (fun x hx y hy l => ?_) ((cnf_lt_iff _ _).1 l) a0
      obtain ⟨hx1, hx2⟩ := hρ x hx
      obtain ⟨hy1, hy2⟩ := hτ y hy
      have := s1 x; have := s2 hx; have := s1 y; have := s2 hy
      rw [hf', hf' y]
      rcases (B.lt_iff _ _).1 l with l | ⟨e, l⟩
      · exact d_dcg l hy1 _
      · rw [← e]
        exact (ih (S (B.arg x) + S (B.arg y)) (by omega) _ _ le_rfl hx2 hy2 l).2 _ hx1 fun σ g => (B.nf x σ g).trans l
    refine ⟨c0, fun k hk g => N.A2 hk c0 fun j hj hj' e he => ?_⟩
    rcases vA _ ρ le_rfl hρ j hj' e he with he | rfl | ⟨x, hx, rfl⟩
    · exact N.A1 hj' ((cdl_par hj' _ _).2 he)
    · exact o_dcg hj'.le _
    · rw [hf']
      rcases hx.lev.lt_or_eq with q | q
      · exact d_dcg q hj'.le _
      · have := s3 hx hρ
        have gx := hx.gi q
        rw [q]
        exact (ih (S (B.arg x) + S τ) (by omega) _ _ le_rfl this.2 hτ (g _ (gx.anti hj))).2 j hj'.le fun σ g' => g σ ((gx.trans g').anti hj)
  refine ⟨fun x => (cd (B.arg x)).1, fun x y hx hy ex ey l => ?_⟩
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  have l := (((B.lt_iff _ _).1 l).resolve_left (by omega)).2
  exact (main _ _ _ le_rfl hx hy l).2 0 (Nat.zero_le _) fun σ g => (B.nf x σ (ex ▸ g)).trans l
end low

section size
variable [WellFoundedLT X] {m : ℕ} (B : Bz m X)
/-- At least: the terms D_0 τ with levels ≤ n. -/
theorem le_start (n : ℕ) : typeLT {x : X // B.lv x = 0 ∧ B.Her n x} ≤ (ends (start n)).rank := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn n (Fin 2)
  rw [RoadFootRankAll.start_eq n K]
  obtain ⟨T, _, ⟨F⟩⟩ := RoadFootRankUp.ex_fl n (Fin 2) E K
  obtain ⟨g, hg⟩ := B.ex_low (ofFl F)
  have mono : StrictMono fun x : {x : X // B.lv x = 0 ∧ B.Her n x} => F.D (g x.1) := fun x y l => by
    have := hg x.1 y.1 x.2.2 y.2.2 x.2.1 y.2.1 l
    change F.d 0 _ < F.d 0 _ at this
    rw [F.d0, F.d0] at this
    exact F.em_lt.lt_iff_lt.1 this
  exact type_le_iff'.2 ⟨⟨⟨_, mono.injective⟩, mono.lt_iff_lt⟩⟩
/-- **With all levels up to m and no other: exactly.** -/
theorem start_eq (hB : ∀ x, B.lv x ≤ m) : (ends (start m)).rank = typeLT {x : X // B.lv x = 0} := by
  refine le_antisymm (B.start_le hB) (le_trans ?_ (B.le_start m))
  have her : ∀ x, B.Her m x := fun x => B.wf.induction (C := B.Her m) x fun x ih => .mk (hB x) ih
  exact type_le_iff'.2 ⟨⟨⟨fun x => ⟨x.1, x.2, her _⟩, fun x y h => Subtype.ext (congrArg (fun z => z.1) h)⟩, Iff.rfl⟩⟩
omit [WellFoundedLT X] in
theorem ex_her : ∀ x, ∃ n, B.Her n x := fun x => B.wf.induction (C := fun x => ∃ n, B.Her n x) x fun x ih => by
  have mo : ∀ {n n' y}, n ≤ n' → B.Her n y → B.Her n' y := fun h g => by
    induction g with
    | mk a _ ih => exact .mk (a.trans h) ih
  choose! u hu using ih
  refine ⟨B.lv x + ((B.arg x).1.map u).sum, .mk (Nat.le_add_right _ _) fun y hy => mo ?_ (hu y hy)⟩
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)).trans (Nat.le_add_left _ _)
omit [WellFoundedLT X] in
/-- Below D_0 τ no greater levels are needed. -/
theorem her_down {n x y} (hx : B.Her n x) (ex : B.lv x = 0) (ey : B.lv y = 0) (l : y < x) : B.Her n y := by
  obtain ⟨_, hx⟩ := hx
  have l := (((B.lt_iff _ _).1 l).resolve_left (by omega)).2
  have hd : ∀ σ, σ < B.arg x → ∀ z ∈ σ.1, B.lv z ≤ n := fun σ h z hz => by
    have h := (sg_le hz).trans_lt h
    rcases e : B.arg x with ⟨r, hr⟩
    rw [e] at h
    cases r with
    | nil => exact absurd ((cnf_lt_iff _ _).1 h) (by rintro ⟨⟩)
    | cons b r =>
      obtain ⟨hb, _⟩ := hx b (by rw [e]; exact List.mem_cons_self)
      refine le_trans ?_ hb
      cases (cnf_lt_iff _ _).1 h with
      | rel h => rcases (B.lt_iff _ _).1 h with h | h; exacts [h.le, h.1.le]
      | cons h => exact le_rfl
  have key : ∀ z, (∀ σ, Gi B.lv B.arg 0 (B.arg z) σ → σ < B.arg x) → B.arg z < B.arg x → B.lv z ≤ n → B.Her n z := fun z =>
    B.wf.induction (C := fun z => (∀ σ, Gi B.lv B.arg 0 (B.arg z) σ → σ < B.arg x) → B.arg z < B.arg x → B.lv z ≤ n → B.Her n z) z fun z ih h1 h2 h3 =>
      .mk h3 fun w hw => ih w hw (fun σ g => h1 σ (.go hw (Nat.zero_le _) g)) (h1 _ (.mk hw (Nat.zero_le _))) (hd _ h2 w hw)
  exact key y (fun σ g => (B.nf y σ (ey ▸ g)).trans l) l (by omega)
/-- **All levels: at most the supremum.** -/
theorem type_le_sup : typeLT {x : X // B.lv x = 0} ≤ ⨆ n, (ends (start n)).rank := by
  refine not_lt.1 fun c => ?_
  obtain ⟨x, hx⟩ := typein_surj (α := {x : X // B.lv x = 0}) (· < ·) c
  obtain ⟨n, hn⟩ := B.ex_her x.1
  let i : InitialSeg (fun a b : {x : X // B.lv x = 0 ∧ B.Her n x} => a < b) (fun a b : {x : X // B.lv x = 0} => a < b) :=
    { toFun := fun z => ⟨z.1, z.2.1⟩
      inj' := fun a b h => Subtype.ext (congrArg (fun z => z.1) h)
      map_rel_iff' := Iff.rfl
      mem_range_of_rel' := fun a b h => ⟨⟨b.1, b.2, B.her_down a.2.2 a.2.1 b.2 h⟩, rfl⟩ }
  have := typein_apply i ⟨x.1, x.2, hn⟩
  change typein _ x = _ at this
  rw [hx] at this
  exact absurd ((typein_lt_type _ _).trans_le ((B.le_start n).trans (Ordinal.le_iSup (fun n => (ends (start n)).rank) n))) (by rw [← this]; exact lt_irrefl _)
end size
end Bz

/-! ### The collapses of Freund and Rathjen -/
section nu
variable {ν : Type} [LinearOrder ν] (C : NuCollapse ν omegaDilator.toPredilator X)
theorem mem_supp {s : X} {τ : CNF X} : s ∈ omegaDilator.toPredilator.supp (X := X) τ ↔ s ∈ τ.1 := by
  change s ∈ @List.toFinset _ _ τ.1 ↔ _
  exact List.mem_toFinset
theorem gi_iff {i : ν → ℕ} (hi : StrictMono i) (γ : ν) (τ σ : CNF X) : Gi (fun x => i (C.piFst x)) (fun x => (C.piSnd x : CNF X)) (i γ) τ σ ↔ σ ∈ C.G γ τ := by
  have gd0 : ∀ s (σ : CNF X), σ ∈ C.GD γ s ↔ γ ≤ C.piFst s ∧ (σ = C.piSnd s ∨ σ ∈ C.G γ (C.piSnd s)) := fun s σ => by
    rw [C.GD_eq]; split_ifs with h
    · exact ⟨fun k => ⟨h, Finset.mem_insert.1 k⟩, fun k => Finset.mem_insert.2 k.2⟩
    · exact ⟨fun k => absurd k (Finset.notMem_empty _), fun k => absurd k.1 h⟩
  constructor
  · intro g
    induction g with
    | mk a b => exact C.mem_G_iff.2 ⟨_, mem_supp.2 a, (gd0 _ _).2 ⟨hi.le_iff_le.1 b, .inl rfl⟩⟩
    | go a b _ ih => exact C.mem_G_iff.2 ⟨_, mem_supp.2 a, (gd0 _ _).2 ⟨hi.le_iff_le.1 b, .inr ih⟩⟩
  · have key : ∀ s, σ ∈ C.GD γ s → γ ≤ C.piFst s ∧ (σ = C.piSnd s ∨ Gi (fun x => i (C.piFst x)) (fun x => (C.piSnd x : CNF X)) (i γ) (C.piSnd s) σ) := fun s => by
      induction s using C.wf_subterm.induction with
      | h s ih =>
        intro h
        obtain ⟨h1, h2⟩ := (gd0 s σ).1 h
        refine ⟨h1, h2.imp_right fun h => ?_⟩
        obtain ⟨t, ht, h⟩ := C.mem_G_iff.1 h
        obtain ⟨h3, h4⟩ := ih t ht h
        have ht : t ∈ (C.piSnd s : CNF X).1 := mem_supp.1 ht
        rcases h4 with rfl | h4
        · exact .mk ht (hi.monotone h3)
        · exact .go ht (hi.monotone h3) h4
    intro h
    obtain ⟨t, ht, h⟩ := C.mem_G_iff.1 h
    obtain ⟨h3, h4⟩ := key t h
    have ht : t ∈ τ.1 := mem_supp.1 ht
    rcases h4 with rfl | h4
    · exact .mk ht (hi.monotone h3)
    · exact .go ht (hi.monotone h3) h4
/-- A ν-collapse of X ↦ ω^X is ordered like Buchholz's terms. -/
noncomputable def ofNu (m : ℕ) (i : ν → ℕ) (hi : StrictMono i) (hm : ∀ k ≤ m, ∃ γ, i γ = k) : Bz m X where
  lv x := i (C.piFst x)
  arg x := C.piSnd x
  lt_iff x y := by
    rw [← C.pi.lt_iff_lt, C.pi_eq, C.pi_eq, Prod.Lex.lt_iff]
    exact or_congr hi.lt_iff_lt.symm (and_congr hi.injective.eq_iff.symm Iff.rfl)
  nf x σ g := C.G_lt_self x σ ((gi_iff C hi _ _ _).1 g)
  ex k hk τ h := by
    obtain ⟨γ, rfl⟩ := hm k hk
    obtain ⟨t, ht⟩ := (C.range_pi γ τ).2 fun σ hσ => h σ ((gi_iff C hi _ _ _).2 hσ)
    rw [C.pi_eq] at ht
    have := Prod.ext_iff.1 (toLex.injective ht)
    exact ⟨t, congrArg i this.1, this.2⟩
  wf := Subrelation.wf (fun h => mem_supp.2 h) C.wf_subterm
end nu

/-- **The word 0 (n + 2), and Buchholz's notation with D_0, …, D_n**: the rank is the order type of the terms D_0 τ. -/
theorem start_nu (n : ℕ) (C : NuCollapse (Fin (n + 1)) omegaDilator.toPredilator X) [WellFoundedLT X] : (ends (start n)).rank = typeLT {x : X // C.piFst x = 0} := by
  let B := ofNu C n Fin.val Fin.val_strictMono fun k hk => ⟨⟨k, by omega⟩, rfl⟩
  rw [B.start_eq fun x => Nat.le_of_lt_succ (C.piFst x).2]
  have h : ∀ x, B.lv x = 0 ↔ C.piFst x = 0 := fun x => Fin.val_eq_zero_iff
  exact type_eq.2 ⟨⟨Equiv.subtypeEquivRight h, Iff.rfl⟩⟩
/-- **All n: Buchholz's notation with all D_n.** -/
theorem sup_nu (C : NuCollapse ℕ omegaDilator.toPredilator X) [WellFoundedLT X] : ⨆ n, (ends (start n)).rank = typeLT {x : X // C.piFst x = 0} := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ((ofNu C 0 id strictMono_id fun k _ => ⟨k, rfl⟩).type_le_sup)
  have C' := RnDilatorIteratedCollapse.thm_2_9 (Fin (n + 1)) omegaDilator.toPredilator
  haveI := RnDilatorIteratedCollapse.thm_3_12 C'
  obtain ⟨f, hf, -⟩ := RnDilatorIteratedCollapse.prop_2_1 C' C (OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono)
  rw [start_nu n C']
  have h : ∀ x, C'.piFst x = 0 → C.piFst (f x) = 0 := fun x e => by
    have := congrArg (fun z => (ofLex z).1) (hf x)
    exact this.trans (congrArg Fin.val e)
  exact type_le_iff'.2 ⟨⟨⟨fun x => ⟨f x.1, h _ x.2⟩, fun x y e => Subtype.ext (f.injective (congrArg (fun z => z.1) e))⟩, f.lt_iff_lt⟩⟩

theorem start_psi (n : ℕ) : haveI := RnDilatorIteratedCollapse.psi_wellFounded (Fin (n + 1)) omegaDilator
    (ends (start n)).rank = typeLT {x : Psi (Fin (n + 1)) omegaDilator.toPredilator // (RnDilatorIteratedCollapse.thm_2_9 _ _).piFst x = 0} :=
  haveI := RnDilatorIteratedCollapse.psi_wellFounded (Fin (n + 1)) omegaDilator
  start_nu n _
theorem sup_psi : haveI := RnDilatorIteratedCollapse.psi_wellFounded ℕ omegaDilator
    ⨆ n, (ends (start n)).rank = typeLT {x : Psi ℕ omegaDilator.toPredilator // (RnDilatorIteratedCollapse.thm_2_9 _ _).piFst x = 0} :=
  haveI := RnDilatorIteratedCollapse.psi_wellFounded ℕ omegaDilator
  sup_nu _
end LogicUnity.CrossRepo.RoadFootBuchholz
