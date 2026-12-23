import LogicUnity.CrossRepo.RoadCrossRootAnyLaw

/-!
# CROSS-ROOT: the value of a pointer to a cut, with any items after it

`any_value`: with `h` the action of the whole word, the row adds `ω^...^ω` closings of `h`, one letter for
each enclosing start; the words and the repeated closings after the cut do not matter.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {k j N : ℕ} {f g u G H : O → O} {x y z e : O} {l : List Itm} {I : ℕ → List Itm}

/-! ### Items at the first type -/

structure Nice (f : O → O) : Prop where
  mono : Monotone f
  le : ∀ r, r ≤ f r

theorem Nice.comp (a : Nice f) (b : Nice g) : Nice (g ∘ f) :=
  ⟨b.mono.comp a.mono,fun r => (a.le r).trans (b.le _)⟩
theorem Nice.itr (a : Nice f) : ∀ n : ℕ, Nice f^[n]
  | 0 => ⟨fun _ _ h => h,fun _ => le_rfl⟩
  | n+1 => by rw [Function.iterate_succ']; exact (a.itr n).comp a
theorem Nice.lim_ge (a : Nice f) (r : O) : f r ≤ limF f r := by
  refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] r) 0)
  change f r ≤ f (f r)
  exact a.le _
theorem Nice.lim (a : Nice f) : Nice (limF f) :=
  ⟨fun _ _ h => Ordinal.iSup_le fun n => ((a.itr _).mono h).trans
    (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] _) n),fun r => (a.le r).trans (a.lim_ge r)⟩
theorem Mw.nice (c : Mw) : Nice c.1.2 := ⟨c.2.mono,c.2.le⟩

theorem items_nice : ∀ (l : List Itm) {H : O → O}, Nice H → Nice (tmF 0 l H) ∧ (∀ r, H r ≤ tmF 0 l H r) ∧
    ∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ tmF 0 l H r
  | [], _, h => ⟨h,fun _ => le_rfl,fun _ m => absurd m List.not_mem_nil⟩
  | none::l, H, h => by
    obtain ⟨a,b,c⟩ := items_nice l h.lim
    refine ⟨a,fun r => (h.lim_ge r).trans (b r),fun d m => c d ?_⟩
    exact (List.mem_cons.mp m).resolve_left fun q => by cases q
  | some d::l, H, h => by
    obtain ⟨a,b,c⟩ := items_nice l (h.comp d.nice)
    refine ⟨a,fun r => (d.2.le _).trans (b r),fun d' m r => ?_⟩
    rcases List.mem_cons.mp m with q|m
    · obtain rfl := Option.some.inj q
      exact (d'.2.mono (h.le r)).trans (b r)
    · exact c d' m r

theorem supS_upw : ∀ (k : ℕ) (g : ℕ → O → O) (y : Sem k),
    supS (fun n => upw k (g n) y) = upw k (fun r => ⨆ n, g n r) y
  | 0, _, _ => rfl
  | k+1, g, y => by funext x; exact supS_upw k g (y x)

theorem upw_iter (k : ℕ) (g : O → O) (y : Sem k) : ∀ n : ℕ, (upw k g)^[n] y = upw k g^[n] y
  | 0 => by
    have q : ∀ (k : ℕ) (y : Sem k), upw k (fun r => r) y = y := fun k => by
      induction k with
      | zero => intro y; rfl
      | succ k ih => intro y; funext x; exact ih (y x)
    exact (q k y).symm
  | n+1 => by
    rw [Function.iterate_succ_apply',upw_iter k g y n,Function.iterate_succ']
    exact congrFun (upw_comp g g^[n] k) y

theorem limS_upw (k : ℕ) (G : O → O) : limS (upw k G) = upw k (limF G) := by
  funext y
  rw [limS]
  simp only [upw_iter]
  exact supS_upw k (fun n => G^[2^(n+1)]) y

theorem items_upw (k : ℕ) : ∀ (l : List Itm) (G : O → O), tmF k l (upw k G) = upw k (tmF 0 l G)
  | [], _ => rfl
  | none::l, G => by rw [tmF,limS_upw,items_upw k l]; rfl
  | some c::l, G => by rw [tmF,upw_comp,items_upw k l]; rfl

/-- The action of the whole word. -/
noncomputable def wr (a : ℕ → O → O) (I : ℕ → List Itm) : ℕ → (O → O) → O → O
  | 0, H => H
  | k+1, H => wr a I k (tmF 0 (I k) (H ∘ a k))

theorem dn_wr (a : ℕ → O → O) (I : ℕ → List Itm) : ∀ (k : ℕ) (H : O → O),
    dnF a k (zq I k (upw k H)) = wr a I k H
  | 0, _ => rfl
  | k+1, H => by
    have e : zq I (k+1) (upw (k+1) H) (upw k (a k)) = zq I k (upw k (tmF 0 (I k) (H ∘ a k))) := by
      rw [← items_upw,← upw_comp]; rfl
    rw [dnF,e,dn_wr a I k,wr]

theorem wr_nice {a : ℕ → O → O} (na : ∀ j, Nice (a j)) : ∀ (k : ℕ) {H : O → O}, Nice H →
    Nice (wr a I k H) ∧ (∀ r, H r ≤ wr a I k H r) ∧ (∀ i, i < k → ∀ r, a i r ≤ wr a I k H r) ∧
      ∀ i, i < k → ∀ c : Mw, some c ∈ I i → ∀ r, c.1.2 r ≤ wr a I k H r
  | 0, _, h => ⟨h,fun _ => le_rfl,fun _ l => absurd l (Nat.not_lt_zero _),fun _ l => absurd l (Nat.not_lt_zero _)⟩
  | k+1, H, h => by
    obtain ⟨p,q,s⟩ := items_nice (I k) ((na k).comp h)
    obtain ⟨p',q',s',t'⟩ := wr_nice na k p
    refine ⟨p',fun r => ((h.mono ((na k).le r)).trans (q r)).trans (q' r),fun i l r => ?_,fun i l c m r => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact s' i l r
      · exact ((h.le _).trans (q r)).trans (q' r)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact t' i l c m r
      · exact (s c m r).trans (q' r)

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

theorem lowN_clo (q : ∀ r, powF h e r ≤ u r) (r : O) : powF h (e+1) r ≤ limF u r := by
  rw [powF_succ m i]; exact limF_le (powF_nice m i _).1 q r

theorem low_items : ∀ (l : List Itm) {u : O → O} {e : O}, (∀ r, powF h e r ≤ u r) →
    ∀ r, powF h e r ≤ tmF 0 l u r
  | [], _, _, q => q
  | none::l, _, _, q => low_items l fun r => (powF_le m i le_self_add r).trans (lowN_clo m i q r)
  | some c::l, _, _, q => low_items l fun r => (q r).trans (c.2.le _)

theorem low_close : ∀ {l : List Itm} {u : O → O} {e : O}, none ∈ l → (∀ r, powF h e r ≤ u r) →
    ∀ r, powF h (e+1) r ≤ tmF 0 l u r
  | none::l, _, _, _, q => low_items m i l (lowN_clo m i q)
  | some c::l, _, _, n, q => low_close (l:=l) ((List.mem_cons.mp n).resolve_left fun q => by cases q)
      fun r => (q r).trans (c.2.le _)

/-! ### Lower bounds -/

theorem RL.items : ∀ (l : List Itm) {j : ℕ} {F : Sem (j+2)} {x : O}, 0 < x → RL h a j F x →
    RL h a j (tmF (j+1) l F) x
  | [], _, _, _, _, q => q
  | none::l, _, _, _, p, q => RL.items l p
      ((q.star m i).mono m i (le_mul_of_one_le_right zero_le one_lt_omega0.le))
  | some c::l, _, _, _, p, q => RL.items l p (q.word c.2.le)

theorem RL.close : ∀ {l : List Itm} {j : ℕ} {F : Sem (j+2)} {x : O}, none ∈ l → 0 < x → RL h a j F x →
    RL h a j (tmF (j+1) l F) (x*ω)
  | none::l, _, _, _, _, p, q => RL.items m i l (mul_pos p omega0_pos) (q.star m i)
  | some c::l, _, _, _, n, p, q => RL.close (l:=l)
      ((List.mem_cons.mp n).resolve_left fun q => by cases q) p (q.word c.2.le)

theorem RL.zq (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)} {x : O}, 0 < x → RL h a j F x →
    RL h a j (Gen.zq I (j+1) F) x
  | 0, _, _, _, q => ⟨fun u e hu => low_items m i (I 0) (q.1 u e hu),low_items m i (I 0) q.2⟩
  | j+1, _, _, _, ⟨p,y',l,b⟩ => ⟨fun T z hz hT => RL.zq I (pow_pos hz)
        (RL.items m i (I (j+1)) (pow_pos hz) (p T z hz hT)),y',l,
      RL.zq I (opow_pos _ omega0_pos) (RL.items m i (I (j+1)) (opow_pos _ omega0_pos) b)⟩

theorem RW.items : ∀ (l : List Itm) {j : ℕ} {F : Sem (j+2)}, RW h a j F → RW h a j (tmF (j+1) l F)
  | [], _, _, q => q
  | none::l, _, _, q => RW.items l (q.star m i)
  | some c::l, _, _, q => RW.items l (q.word c.2.le)

theorem RW.zq (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)}, RW h a j F → RW h a j (Gen.zq I (j+1) F)
  | 0, _, q => ⟨fun u e hu => low_items m i (I 0) (q.1 u e hu),low_items m i (I 0) q.2⟩
  | j+1, _, q => ⟨fun T z hz hT => RL.zq m i I hz (RL.items m i (I (j+1)) hz (q.1 T z hz hT)),
      fun T hT => RW.zq I (RW.items m i (I (j+1)) (q.2.1 T hT)),RW.zq I (RW.items m i (I (j+1)) q.2.2)⟩

/-- If every outer start is closed, the action adds one. -/
theorem RW.zq_one (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)}, (∀ t, t ≤ j → none ∈ I t) →
    RW h a j F → RL h a j (Gen.zq I (j+1) F) 1
  | 0, _, n, q => by
    refine ⟨fun u e hu => low_close m i (n 0 le_rfl) (q.1 u e hu),fun r => ?_⟩
    have p := low_close m i (n 0 le_rfl) q.2 r
    rwa [zero_add] at p
  | j+1, _, n, q => by
    refine ⟨fun T z hz hT => ?_,0,by rw [add_zero],?_⟩
    · rw [opow_one]
      exact RL.zq m i I (mul_pos hz omega0_pos) (RL.close m i (n _ le_rfl) hz (q.1 T z hz hT))
    · rw [opow_zero]
      exact RW.zq_one I (fun t l => n t (l.trans (Nat.le_succ j))) (RW.items m i (I (j+1)) q.2.2)
end

section
variable (h : O → O) (a : ℕ → O → O)
/-- Adds nothing and need not complete the word. -/
def PW : (j : ℕ) → Sem (j+2) → Prop
  | 0, F => ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ r, powF h e r ≤ F u r
  | j+1, F => (∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → RL h a j (F T) x) ∧
      (∀ T : Sem (j+2), RW h a j T → RW h a j (F T)) ∧ ∀ T : Sem (j+2), PW j T → PW j (F T)
end

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)

theorem PW.word (ig : ∀ r, r ≤ G r) : ∀ {j : ℕ} {F : Sem (j+2)}, PW h a j F →
    PW h a j (fun T => upw j G ∘ F T : Sem (j+2))
  | 0, _, q => fun u e hu r => (q u e hu r).trans (ig _)
  | j+1, _, q => ⟨fun T z hz hT => RL.word ig (q.1 T z hz hT),fun T hT => RW.word ig (q.2.1 T hT),
      fun T hT => PW.word ig (q.2.2 T hT)⟩

theorem PW.alone (ig : ∀ r, r ≤ G r) : ∀ {j : ℕ}, PW h a j (upw (j+1) G)
  | 0 => fun u e hu r => (hu r).trans (ig _)
  | j+1 => ⟨fun _ _ _ hT => RL.word ig hT,fun _ hT => RW.word ig hT,fun _ hT => PW.word ig hT⟩

theorem RW.of (ia : ∀ j r, r ≤ a j r) : ∀ {j : ℕ} {F : Sem (j+2)}, PW h a j F →
    (∀ r, h r ≤ dnF a (j+1) F r) → RW h a j F
  | 0, _, p, c => ⟨p,fun r => by rw [powF_zero]; exact c r⟩
  | j+1, _, p, c => ⟨p.1,p.2.1,RW.of ia (p.2.2 _ (PW.alone (ia _))) c⟩

include m i
theorem PW.sup : ∀ {j : ℕ} {F : ℕ → Sem (j+2)}, (∀ n, PW h a j (F n)) → PW h a j (supS F)
  | 0, F, q => fun u e hu r => (q 0 u e hu r).trans (Ordinal.le_iSup (fun n => (F n u r : O)) 0)
  | j+1, F, q => ⟨fun T x hx hT => by
        have p := RL.sup m i (F:=fun n => F n T) (x:=fun _ => x) fun n => (q n).1 T x hx hT
        rwa [sup_const] at p,
      fun T hT => RW.sup m i (F:=fun n => F n T) fun n => (q n).2.1 T hT,
      fun T hT => PW.sup (F:=fun n => F n T) fun n => (q n).2.2 T hT⟩

omit m i in
theorem PW.id_ : ∀ {j : ℕ}, PW h a j (fun T => T : Sem (j+2))
  | 0 => fun _ _ hu => hu
  | j+1 => ⟨fun _ _ _ hT => hT,fun _ hT => hT,fun _ hT => hT⟩

omit m i in
theorem PW.itr : ∀ {j : ℕ} {F : Sem (j+2)}, PW h a j F → ∀ n : ℕ, PW h a j (F^[n] : Sem (j+2))
  | 0, F, q => fun n u e hu => by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply']; exact q _ _ ih
  | j+1, F, q => fun n => by
    refine ⟨fun T x hx hT => ?_,fun T hT => ?_,fun T hT => ?_⟩
    all_goals
      induction n with
      | zero => exact hT
      | succ n ih => rw [Function.iterate_succ_apply']; first | exact q.1 _ _ hx ih | exact q.2.1 _ ih | exact q.2.2 _ ih

theorem PW.star {F : Sem (j+2)} (q : PW h a j F) : PW h a j (limS F) :=
  PW.sup m i (F:=fun n => (F^[2^(n+1)] : Sem (j+2))) fun n => q.itr _

theorem PW.items : ∀ (l : List Itm) {j : ℕ} {F : Sem (j+2)}, PW h a j F → PW h a j (tmF (j+1) l F)
  | [], _, _, q => q
  | none::l, _, _, q => PW.items l (q.star m i)
  | some c::l, _, _, q => PW.items l (q.word c.2.le)

theorem PW.zq (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)}, PW h a j F → PW h a j (Gen.zq I (j+1) F)
  | 0, _, q => fun u e hu => low_items m i (I 0) (q u e hu)
  | j+1, _, q => ⟨fun T z hz hT => RL.zq m i I hz (RL.items m i (I (j+1)) hz (q.1 T z hz hT)),
      fun T hT => RW.zq m i I (RW.items m i (I (j+1)) (q.2.1 T hT)),
      fun T hT => PW.zq I (PW.items m i (I (j+1)) (q.2.2 T hT))⟩

/-! ### Upper bounds -/

omit m i in
theorem one_pw (hx : 1 ≤ x) : 1 ≤ x*(ω:O)^y :=
  Order.one_le_iff_pos.mpr (pow_pos (Order.one_le_iff_pos.mp hx))
omit m i in
theorem one_up (hx : 1 ≤ x) : x+1 ≤ x*ω := ((add_le_add_iff_left x).mpr one_le_two).trans (two_le hx)

omit m i in
theorem len_pow (x : O) (n : ℕ) : x*ω*(ω:O)^(n:O) = x*(ω:O)^((n+1 : ℕ):O) := by
  have e : ((n+1 : ℕ):O) = 1+(n:O) := by rw [Nat.add_comm,Nat.cast_add,Nat.cast_one]
  rw [e,opow_add,opow_one,mul_assoc]

theorem Upp.items : ∀ (l : List Itm) {Φ : (O → O) → O → O} {x : O},
    (∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ h r) → 1 ≤ x → Upp h Φ x →
    Upp h (fun u => tmF 0 l (Φ u)) (x*(ω:O)^((l.length : ℕ):O))
  | [], Φ, x, _, _, q => by rw [List.length_nil,Nat.cast_zero,opow_zero,mul_one]; exact q
  | none::l, Φ, x, lh, hx, q => by
    have p : Upp h (fun u => limF (Φ u)) (x*ω) := RU.mono (j:=0) m i (one_up hx) (Upp.clo m i q)
    rw [List.length_cons,← len_pow]
    exact Upp.items l (fun c n => lh c (List.mem_cons_of_mem _ n))
      (hx.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)) p
  | some c::l, Φ, x, lh, hx, q => by
    have p : Upp h (fun u => c.1.2 ∘ Φ u) (x*ω) := RU.mono (j:=0) m i (one_up hx)
      (Upp.word m i q c.2.mono (lh c List.mem_cons_self))
    rw [List.length_cons,← len_pow]
    exact Upp.items l (fun c n => lh c (List.mem_cons_of_mem _ n))
      (hx.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)) p

theorem RU.items : ∀ (l : List Itm) {j : ℕ} {F : Sem (j+2)} {x : O},
    (∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ h r) → 1 ≤ x → RU h j F x →
    RU h j (tmF (j+1) l F) (x*(ω:O)^((l.length : ℕ):O))
  | [], _, _, x, _, _, q => by rw [List.length_nil,Nat.cast_zero,opow_zero,mul_one]; exact q
  | none::l, _, _, x, lh, hx, q => by
    rw [List.length_cons,← len_pow]
    exact RU.items l (fun c n => lh c (List.mem_cons_of_mem _ n))
      (hx.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)) (q.star m i)
  | some c::l, _, _, x, lh, hx, q => by
    rw [List.length_cons,← len_pow]
    exact RU.items l (fun c n => lh c (List.mem_cons_of_mem _ n))
      (hx.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le))
      ((q.word m i c.2.mono (lh c List.mem_cons_self)).mono m i (one_up hx))

/-- The number of items at the starts below `k`. -/
def cq (I : ℕ → List Itm) : ℕ → ℕ
  | 0 => 0
  | k+1 => (I k).length+cq I k

theorem RU.zq (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)} {x : O},
    (∀ t, t ≤ j → ∀ c : Mw, some c ∈ I t → ∀ r, c.1.2 r ≤ h r) → 1 ≤ x → RU h j F x →
    RU h j (Gen.zq I (j+1) F) (x*(ω:O)^((cq I (j+1) : ℕ):O))
  | 0, _, x, lh, hx, q => Upp.items m i (I 0) (lh 0 le_rfl) hx q
  | j+1, F, y, lh, hy, q => fun T z hz hT => by
    have s := RU.zq I (fun t l => lh t (l.trans (Nat.le_succ j))) (one_pw (one_pw hz))
      (RU.items m i (I (j+1)) (lh _ le_rfl) (one_pw hz) (q T z hz hT))
    refine s.mono m i ?_
    rw [mul_assoc,mul_assoc,← opow_add,← opow_add]
    refine mul_le_mul_right (opow_le_opow_right omega0_pos ?_) z
    rw [← Nat.cast_add,show (I (j+1)).length+cq I (j+1) = cq I (j+1+1) from rfl]
    generalize cq I (j+1+1) = n
    cases n with
    | zero => rw [Nat.cast_zero,add_zero,opow_zero,mul_one]
    | succ n =>
      calc y+((n+1 : ℕ):O) ≤ y*1+y*((n+1 : ℕ):O) := by
            rw [mul_one]; exact (add_le_add_iff_left y).mpr (le_mul_of_one_le_left zero_le hy)
        _ = y*(1+((n+1 : ℕ):O)) := (mul_add _ _ _).symm
        _ ≤ y*(ω:O)^((n+1 : ℕ):O) := mul_le_mul_right (by
          have a : (1:O)+((n+1 : ℕ):O) < ω := by exact_mod_cast natCast_lt_omega0 (1+(n+1))
          exact a.le.trans (by
            have := opow_le_opow_right omega0_pos (show (1:O) ≤ ((n+1 : ℕ):O) by exact_mod_cast Nat.succ_pos n)
            rwa [opow_one] at this)) y

theorem dn_upp' : ∀ {N : ℕ} {F : Sem (N+2)} {y : O}, (∀ j, Monotone (a j)) →
    (∀ j, j ≤ N → ∀ r, a j r ≤ h r) → RU h N F y → ∀ r, dnF a (N+1) F r ≤ powF h (twr N y) r
  | 0, F, y, ma, ah, q => fun r => by
    have p := (q 0 (a 0) (ma 0) (fun r => by rw [powF_zero]; exact ah 0 le_rfl r)).2 r
    rwa [zero_add] at p
  | N+1, F, y, ma, ah, q => by
    refine dn_upp' (F:=F (upw (N+1) (a (N+1)))) (y:=(ω:O)^y) ma (fun j l => ah j (l.trans (Nat.le_succ N))) ?_
    have p := q _ 1 le_rfl (RU.alone m i (ma (N+1)) (ah (N+1) le_rfl))
    rwa [one_mul] at p
end

/-! ### The value -/

/-- `ω`, `ω^ω`, ... -/
noncomputable def dpO (n : ℕ) : O := twr n ω

theorem dpO_succ (n : ℕ) : dpO (n+1) = twr n ((ω:O)^(ω:O)) := rfl

theorem pow_seq : (ω:O)^(ω:O) ≤ ⨆ n : ℕ, (ω:O)^((n:ℕ):O) := by
  refine ((isNormal_opow one_lt_omega0).le_iff_forall_le isSuccLimit_omega0).mpr fun y hy => ?_
  obtain ⟨n,rfl⟩ := lt_omega0.mp hy
  exact Ordinal.le_iSup (fun n : ℕ => (ω:O)^((n:ℕ):O)) n

/-- **The value.** -/
theorem any_value {a : ℕ → O → O} {g : O → O} (na : ∀ j, Nice (a j)) (ng : Nice g) : ∀ (K : ℕ),
    (∀ t, t ≤ K → none ∈ I t) →
    dnF a K (supS fun n => ciF I K (upw K (a K)) g (2^(n+1))) =
      powF (wr a I K (tmF 0 (I K) (g ∘ a K))) (dpO K) := fun K cl => by
  set h := wr a I K (tmF 0 (I K) (g ∘ a K)) with hh
  obtain ⟨nn,q0,s0⟩ := items_nice (I K) ((na K).comp ng)
  obtain ⟨nh,q1,s1,t1⟩ := wr_nice (I:=I) na K nn
  rw [← hh] at nh q1 s1 t1
  have ak : ∀ r, a K r ≤ h r := fun r => ((ng.le _).trans (q0 r)).trans (q1 r)
  have ah : ∀ j, j ≤ K → ∀ r, a j r ≤ h r := fun j l => by
    rcases Nat.lt_or_eq_of_le l with l|rfl
    · exact s1 j l
    · exact ak
  have gh : ∀ r, g r ≤ h r := fun r => ((ng.mono ((na K).le r)).trans (q0 r)).trans (q1 r)
  have lh : ∀ t, t ≤ K → ∀ c : Mw, some c ∈ I t → ∀ r, c.1.2 r ≤ h r := fun t l c n r => by
    rcases Nat.lt_or_eq_of_le l with l|rfl
    · exact t1 t l c n r
    · exact (s0 c n r).trans (q1 r)
  have m := nh.mono
  have i := nh.le
  have h1 : dnF a K (ciF I K (upw K (a K)) g 1) = h := by
    rw [hh,← dn_wr,← items_upw,← upw_comp]; rfl
  have pick : ∀ n : ℕ, ∃ t, 2^(n+1) = t+2 ∧ n ≤ t := fun n =>
    ⟨2^(n+1)-2,by have := pow_succ 2 n; have := Nat.one_le_two_pow (n:=n); omega,by
      have := pow_succ 2 n; have := Nat.lt_two_pow_self (n:=n); omega⟩
  funext r
  cases K with
  | zero =>
    have h1 : ciF I 0 (upw 0 (a 0)) g 1 = h := h1
    have low : ∀ n : ℕ, ∀ r, powF h (n:O) r ≤ ciF I 0 (upw 0 (a 0)) g (n+1) r := fun n => by
      induction n with
      | zero => intro r; rw [Nat.cast_zero,powF_zero,h1]
      | succ n ih =>
        rw [Nat.cast_succ]
        exact low_close m i (cl 0 le_rfl) fun r => (ih r).trans (ng.le _)
    have upp : ∀ n : ℕ, ∃ N : ℕ, Upp h (fun u => ciF I 0 u g n) (N:O) := fun n => by
      induction n with
      | zero => exact ⟨0,by rw [Nat.cast_zero]; exact upp_id⟩
      | succ n ih =>
        obtain ⟨N,ih⟩ := ih
        have it : ∀ (l : List Itm) (Φ : (O → O) → O → O) (N : ℕ),
            (∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ h r) → Upp h Φ (N:O) →
            Upp h (fun u => tmF 0 l (Φ u)) ((N+l.length : ℕ):O) := fun l => by
          induction l with
          | nil => intro Φ N _ q; exact q
          | cons c l ih =>
            intro Φ N lh q
            rw [List.length_cons,show N+(l.length+1) = N+1+l.length by omega]
            cases c with
            | none =>
              exact ih (fun u => limF (Φ u)) (N+1) (fun c n => lh c (List.mem_cons_of_mem _ n))
                (by rw [Nat.cast_succ]; exact Upp.clo m i q)
            | some c =>
              exact ih (fun u => c.1.2 ∘ Φ u) (N+1) (fun c n => lh c (List.mem_cons_of_mem _ n))
                (by rw [Nat.cast_succ]; exact Upp.word m i q c.2.mono (lh c List.mem_cons_self))
        refine ⟨N+1+(I 0).length,it (I 0) (fun u => g ∘ ciF I 0 u g n) (N+1) (lh 0 le_rfl) ?_⟩
        rw [Nat.cast_succ]
        exact Upp.word m i ih ng.mono gh
    change (⨆ n : ℕ, (ciF I 0 (a 0) g (2^(n+1)) r : O)) = powF h ω r
    refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
    · obtain ⟨N,q⟩ := upp (2^(n+1))
      have p := (q 0 (a 0) (na 0).mono fun r => by rw [powF_zero]; exact ak r).2 r
      rw [zero_add] at p
      exact p.trans (powF_le m i (natCast_lt_omega0 N).le r)
    · have e : (⨆ n : ℕ, ((n:ℕ):O)) = ω := Ordinal.iSup_natCast
      rw [← e,powF_sup m i]
      refine Ordinal.iSup_le fun n => ?_
      obtain ⟨t,ht,l⟩ := pick n
      refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (ciF I 0 (a 0) g (2^(n+1)) r : O)) n)
      rw [ht]
      exact (powF_le m i (Nat.cast_le.mpr (l.trans (Nat.le_succ t))) r).trans (low (t+1) r)
  | succ j =>
    rw [dpO_succ]
    have first : RW h a j (ciF I (j+1) (upw (j+1) (a (j+1))) g 1) := by
      refine RW.of (fun j => (na j).le) ?_ fun r => by rw [h1]
      exact PW.zq m i I (PW.items m i (I (j+1)) (PW.word ng.le (PW.alone (na _).le)))
    have low : ∀ n : ℕ, RL h a j (ciF I (j+1) (upw (j+1) (a (j+1))) g (n+2)) ((ω:O)^((n:ℕ):O)) := fun n => by
      induction n with
      | zero =>
        rw [Nat.cast_zero,opow_zero]
        exact RW.zq_one m i I (fun t l => cl t (l.trans (Nat.le_succ j)))
          (RW.items m i (I (j+1)) (first.word ng.le))
      | succ n ih =>
        rw [Nat.cast_succ,opow_add,opow_one]
        exact RL.zq m i I (mul_pos (opow_pos _ omega0_pos) omega0_pos)
          (RL.close m i (cl _ le_rfl) (opow_pos _ omega0_pos) (ih.word ng.le))
    have upp : ∀ n : ℕ, ∃ N : ℕ, RU h j (ciF I (j+1) (upw (j+1) (a (j+1))) g n) ((ω:O)^((N:ℕ):O)) :=
      fun n => by
      induction n with
      | zero => exact ⟨0,by rw [Nat.cast_zero,opow_zero]; exact RU.alone m i (na _).mono ak⟩
      | succ n ih =>
        obtain ⟨N,ih⟩ := ih
        have one : ∀ y : O, 1 ≤ (ω:O)^y := fun y => Order.one_le_iff_pos.mpr (opow_pos y omega0_pos)
        have p := RU.zq m i I (fun t l => lh t (l.trans (Nat.le_succ j))) (one_pw (one _))
          (RU.items m i (I (j+1)) (lh _ le_rfl) (one _) ((ih.word m i ng.mono gh).mono m i
            (y:=(ω:O)^((N+1 : ℕ):O)) (by
              rw [Nat.cast_succ,opow_add,opow_one]; exact one_up (one _))))
        refine ⟨N+1+(I (j+1)).length+cq I (j+1),?_⟩
        rw [Nat.cast_add,Nat.cast_add (N+1),opow_add,opow_add]
        exact p
    refine le_antisymm (dn_upp' m i (fun j => (na j).mono) (fun t l => ah t (l.trans (Nat.le_succ j)))
      (RU.sup fun n => ?_) r) (dn_low m i (right_le_opow _ one_lt_omega0) (RL.mono m i pow_seq
        (RL.sup m i (x:=fun n : ℕ => (ω:O)^((n:ℕ):O)) fun n => ?_)) r)
    · obtain ⟨N,q⟩ := upp (2^(n+1))
      exact q.mono m i (opow_le_opow_right omega0_pos (natCast_lt_omega0 N).le)
    · obtain ⟨t,ht,l⟩ := pick n
      rw [ht]
      exact (low t).mono m i (opow_le_opow_right omega0_pos (Nat.cast_le.mpr l))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
