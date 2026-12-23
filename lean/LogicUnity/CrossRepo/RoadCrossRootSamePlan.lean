import LogicUnity.CrossRepo.RoadCrossRootSameBack

/-!
# CROSS-ROOT: any rows after a row to a cut

After a word with a cut inside `n+1` closed starts and a row to the cut come any words and rows, to the cut or
to enclosing starts in any order; the last one is a row to some start (`Plan`). `Moves.plan` is the exact action.
A plan lists, for the cut and then for each next enclosing start, what happens up to the last row to that
start while no row goes further in.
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
/-- The same post seen from one start further in. -/
def posU : Post → Post
  | .inl t => .inl (t+1)
  | .inr c => .inr c

/-- For each start from the cut outwards: nothing, or posts with a row to this start after them. -/
abbrev Plan := List (Option (List Post))

def phP : Option (List Post) → List Post
  | none => []
  | some p => p ++ [.inl 0]
/-- The posts of a plan. -/
def plP : Plan → List Post
  | [] => []
  | x::xs => phP x ++ (plP xs).map posU

noncomputable def phO : Option (List Post) → O → O
  | none, y => y
  | some p, y => y*(ω:O)^((zp p+1 : ℕ):O)
/-- The exponent after a plan. -/
noncomputable def plO : ℕ → Plan → O → O
  | n, [], y => twr n y
  | 0, x::_, y => phO x y
  | n+1, x::xs, y => plO n xs ((ω:O)^(phO x y))

theorem poF_append (k : ℕ) : ∀ (l l' : List Post) (F : Sem (k+1)), poF k (l ++ l') F = poF k l' (poF k l F)
  | [], _, _ => rfl
  | .inl t::l, l', F => by rw [List.cons_append,poF,poF_append k l,poF]
  | .inr c::l, l', F => by rw [List.cons_append,poF,poF_append k l,poF]

theorem poF_up (k : ℕ) : ∀ (l : List Post) (F : Sem (k+2)) (T : Sem (k+1)),
    poF (k+1) (l.map posU) F T = poF k l (F T)
  | [], _, _ => rfl
  | .inl t::l, F, T => by rw [List.map_cons,posU,poF,poF_up k l,poF]; rfl
  | .inr c::l, F, T => by rw [List.map_cons,posU,poF,poF_up k l,poF]; rfl

theorem poP_append : ∀ (l l' : List Post) (V : Pc), poP (l ++ l') V = poP l' (poP l V)
  | [], _, _ => rfl
  | .inl t::l, l', V => by rw [List.cons_append,poP,poP_append l,poP]
  | .inr c::l, l', V => by rw [List.cons_append,poP,poP_append l,poP]

theorem mem_up {c : Mw} {l : List Post} (h : .inr c ∈ l) : .inr c ∈ l.map posU :=
  List.mem_map.mpr ⟨_,h,rfl⟩
theorem mem_upl {t : ℕ} {l : List Post} (h : .inl t ∈ l) : .inl (t+1) ∈ l.map posU :=
  List.mem_map.mpr ⟨_,h,rfl⟩

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)

theorem pow_step (y : O) (n : ℕ) : y*ω*(ω:O)^((n:ℕ):O) = y*(ω:O)^((n+1 : ℕ):O) := by
  rw [mul_assoc,show n+1 = 1+n by omega,Nat.cast_add,Nat.cast_one,opow_add,opow_one]

include m i
theorem low_posts : ∀ {l : List Post} {j : ℕ} {F : Sem (j+2)} {y : O}, (∀ t, .inl t ∈ l → t ≤ j+1) → 0 < y →
    RL h a j F y → RL h a j (poF (j+1) l F) (y*(ω:O)^((zp l : ℕ):O))
  | [], _, _, _, _, _, q => by rw [zp,Nat.cast_zero,opow_zero,mul_one]; exact q
  | .inl 0::l, j, F, y, b, y0, q => by
    rw [zp,← pow_step]
    exact low_posts (l:=l) (F:=limS F) (fun s n => b s (List.mem_cons_of_mem _ n)) (mul_pos y0 omega0_pos) (q.star m i)
  | .inl (t+1)::l, j, F, y, b, y0, q => low_posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n)) y0
      (q.rowTo m i (b _ List.mem_cons_self) y0)
  | .inr c::l, j, F, y, b, y0, q => low_posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n)) y0 (RL.word c.2.le q)

omit m i in
theorem nat_up' {y : O} (y0 : 1 ≤ y) (c : ℕ) : y*((c+1 : ℕ):O)+1 ≤ y*((c+1+1 : ℕ):O) := by
  rw [Nat.cast_succ (c+1),mul_add_one]
  exact (add_le_add_iff_left _).mpr y0

theorem upp_posts : ∀ {l : List Post} {j c : ℕ} {F : Sem (j+2)} {y : O}, (∀ t, .inl t ∈ l → t ≤ j+1) →
    (∀ w : Mw, .inr w ∈ l → ∀ r, w.1.2 r ≤ h r) → 1 ≤ y → RU h j F (y*((c+1 : ℕ):O)) →
    ∃ c' : ℕ, RU h j (poF (j+1) l F) (y*(ω:O)^((zp l : ℕ):O)*((c'+1 : ℕ):O))
  | [], _, c, _, _, _, _, _, q => ⟨c,by rw [zp,Nat.cast_zero,opow_zero,mul_one]; exact q⟩
  | .inl 0::l, j, c, F, y, b, d, y0, q => by
    have s := q.star m i
    rw [mul_assoc,natCast_mul_omega0 (Nat.succ_pos c)] at s
    rw [zp,← pow_step]
    exact upp_posts (l:=l) (c:=0) (F:=limS F) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n)) (y0.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)) (by
        rw [Nat.zero_add,Nat.cast_one,mul_one]; exact s)
  | .inl (t+1)::l, j, c, F, y, b, d, y0, q => upp_posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n)) y0 ((q.rowTo m i (Nat.le_of_succ_le_succ
        (b _ List.mem_cons_self)) (Order.one_le_iff_pos.mpr (mul_pos (Order.one_le_iff_pos.mp y0)
          (by exact_mod_cast Nat.succ_pos c)))).mono m i (nat_up' y0 c))
  | .inr w::l, j, c, F, y, b, d, y0, q => upp_posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n)) y0
      ((q.word m i w.2.mono (d w List.mem_cons_self)).mono m i (nat_up' y0 c))

/-- One start: the bounds are exact again after its last row. -/
theorem phase {j : ℕ} {F : Sem (j+2)} {y : O} : ∀ (x : Option (List Post)), (∀ t, .inl t ∈ phP x → t ≤ j+1) →
    (∀ w : Mw, .inr w ∈ phP x → ∀ r, w.1.2 r ≤ h r) → 1 ≤ y → RL h a j F y → RU h j F y →
    RL h a j (poF (j+1) (phP x) F) (phO x y) ∧ RU h j (poF (j+1) (phP x) F) (phO x y) ∧ y ≤ phO x y
  | none, _, _, _, p, q => ⟨p,q,le_rfl⟩
  | some l, b, d, y0, p, q => by
    have b' : ∀ t, .inl t ∈ l → t ≤ j+1 := fun t n => b t (List.mem_append_left _ n)
    have d' : ∀ w : Mw, .inr w ∈ l → ∀ r, w.1.2 r ≤ h r := fun w n => d w (List.mem_append_left _ n)
    have e : phO (some l) y = y*(ω:O)^((zp l : ℕ):O)*ω := by
      rw [phO,Nat.cast_succ,opow_add,opow_one,mul_assoc]
    rw [phP,poF_append,e]
    refine ⟨(low_posts m i b' (Order.one_le_iff_pos.mp y0) p).star m i,?_,?_⟩
    · obtain ⟨c,u⟩ := upp_posts m i (c:=0) b' d' y0 (by rw [Nat.zero_add,Nat.cast_one,mul_one]; exact q)
      have s := u.star m i
      rw [mul_assoc _ _ ω,natCast_mul_omega0 (Nat.succ_pos c)] at s
      exact s
    · rw [← e,phO]
      exact le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))

theorem plan_value (ma : ∀ j, Monotone (a j)) : ∀ (P : Plan) {N : ℕ} {F : Sem (N+2)} {y : O}, P.length ≤ N+1 →
    (∀ t, .inl t ∈ plP P → t ≤ N+1) → (∀ w : Mw, .inr w ∈ plP P → ∀ r, w.1.2 r ≤ h r) →
    (∀ j, j ≤ N → ∀ r, a j r ≤ h r) → ω ≤ y → RL h a N F y → RU h N F y →
    dnF a (N+1) (poF (N+1) (plP P) F) = powF h (plO N P y)
  | [], N, F, y, _, _, _, ah, l, p, q => by
    funext r
    have e : plO N [] y = twr N y := by cases N <;> rfl
    rw [e]
    exact le_antisymm (dn_upp' m i ma ah q r) (dn_low m i l p r)
  | x::xs, N, F, y, len, b, d, ah, l, p, q => by
    obtain ⟨p',q',l'⟩ := phase m i x (fun t n => b t (List.mem_append_left _ n))
      (fun w n => d w (List.mem_append_left _ n)) (one_lt_omega0.le.trans l) p q
    have l1 := l.trans l'
    rw [plP,poF_append]
    cases N with
    | zero =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at len; omega)
      funext r
      exact le_antisymm (dn_upp' m i ma ah q' r) (dn_low m i l1 p' r)
    | succ N =>
      obtain ⟨_,y',l2,z⟩ := p'
      have w : ω ≤ y' := by
        by_contra c
        obtain ⟨n,rfl⟩ := lt_omega0.mp (not_le.mp c)
        have : (1:O)+(n:O) < ω := by exact_mod_cast natCast_lt_omega0 (1+n)
        exact absurd (l1.trans l2) (not_le.mpr this)
      rw [Ordinal.one_add_of_omega0_le w] at l2
      have u := q' _ 1 le_rfl (RU.alone m i (ma (N+1)) (ah (N+1) le_rfl))
      rw [one_mul] at u
      have r := plan_value ma xs (N:=N) (F:=poF (N+2) (phP x) F (upw (N+1) (a (N+1)))) (y:=(ω:O)^(phO x y))
        (by rw [List.length_cons] at len; omega)
        (fun t n => by have := b _ (List.mem_append_right _ (mem_upl n)); omega)
        (fun w n => d w (List.mem_append_right _ (mem_up n))) (fun j s => ah j (s.trans (Nat.le_succ N)))
        (l1.trans (right_le_opow _ one_lt_omega0)) (z.mono m i (opow_le_opow_right omega0_pos l2)) u
      rw [plO,← r]
      exact congrArg (dnF a (N+1)) (poF_up (N+1) (plP xs) (poF (N+2) (phP x) F) (upw (N+1) (a (N+1))))
end

/-- **Any rows after a row to a cut.** `S` is the word with its posts `l`; then a row to the cut and a plan. -/
theorem Moves.plan (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) {S : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length)) :
    ∃ h : O → O, Moves S h ∧ ∀ P : Plan, P.length ≤ n+1 → (∀ t, .inl t ∈ plP P → t ≤ n+1) →
      (∀ w : Mw, .inr w ∈ plP P → ∀ r, w.1.2 r ≤ h r) →
      Moves (fun j => S j ++ poR (opens n L j) (.inl 0::plP P) (j+(S j).length))
        (powF h (plO n P ((ω:O)^((zp l+1 : ℕ):O)))) := by
  have na : ∀ i, Nice (L i).1.1.2 := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (L i).1.1.2 := fun i => (L i).1.2
  have B := Mv.posts lt (Mv.outer (fun i => (L i).2) (Mv.word b.2 (n+1)))
  have cl' : ∀ t, t ≤ n → none ∈ (L t).2 := fun t q => cl t (Nat.lt_succ_of_le q)
  obtain ⟨nh,ah,low,upp⟩ := same_exact (I:=fun i => (L i).2) na b n cl' l lt 0
  have e : ∀ j, S j = wdsS (fun i => (L i).1.1.1) n j ++ poP l
      (addQ (fun i => (L i).2) (n+1) (wordP b.1.1)) (flA (fun i => (L i).1.1.1) n j).reverse
        (ct (n+1) L j) := fun j => by
    have e : fr (n+1) L b.1.1 j = wdsS (fun i => (L i).1.1.1) n j ++
        addQ (fun i => (L i).2) (n+1) (wordP b.1.1) (flA (fun i => (L i).1.1.1) n j).reverse
          (ct (n+1) L j) := fr_flat b.1.1 n L j
    rw [hS,poP_rows,e,opens,List.append_assoc,List.length_append]
    congr 3
    rw [ct_st,stA]; omega
  have big : ω ≤ (ω:O)^((zp l+1 : ℕ):O) := by
    have p := opow_le_opow_right omega0_pos (show (1:O) ≤ ((zp l+1 : ℕ):O) by
      exact_mod_cast Nat.le_add_left 1 _)
    rwa [opow_one] at p
  refine ⟨dnF (fun i => (L i).1.1.2) (n+1)
    (poF (n+1) l (zq (fun i => (L i).2) (n+1) (upw (n+1) b.1.2))),?_,fun P len lp hw => ?_⟩
  · refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) (dnP_mv mw B)
    rw [dnP_flat,← ct_st,e]
  · have lp' : ∀ t, .inl t ∈ Sum.inl 0::plP P → t ≤ n+1 := fun t q => by
      rcases List.mem_cons.mp q with q|q
      · obtain rfl := Sum.inl.inj q; exact Nat.zero_le _
      · exact lp t q
    have p := dnP_mv mw (Mv.posts lp' B)
    have v := plan_value nh.mono nh.le (fun j => (na j).mono) P len lp hw
      (fun j q => ah j (Nat.lt_succ_of_le q)) big low upp
    have v : dnF (fun i => (L i).1.1.2) (n+1) (poF (n+1) (.inl 0::plP P) (poF (n+1) l
        (zq (fun i => (L i).2) (n+1) (upw (n+1) b.1.2)))) = _ := v
    rw [v] at p
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
    rw [dnP_flat,poP_rows,← ct_st,← List.append_assoc,← e]
    congr 2
    rw [e,List.length_append,ct_st,stA]; omega

/-- A plan with one row to the next start only. -/
theorem plan_back (n : ℕ) (y : O) : plO (n+1) [none,some []] y = twr n ((ω:O)^(y+1)) := by
  have e : plO (n+1) [none,some []] y = plO n [some []] ((ω:O)^y) := rfl
  have f : ∀ n z, plO n [some []] z = twr n (z*ω) := fun n z => by
    cases n with
    | zero => rw [plO,phO,zp,Nat.zero_add,Nat.cast_one,opow_one]; rfl
    | succ n => rw [plO,phO,zp,Nat.zero_add,Nat.cast_one,opow_one]; cases n <;> rfl
  rw [e,f,← opow_succ]; rfl

/-! ## Every sequence is a plan -/

/-- Split after the last row to the cut. -/
theorem split_cut : ∀ l : List Post, ∃ (x : Option (List Post)) (s : List Post), l = phP x ++ s.map posU
  | [] => ⟨none,[],rfl⟩
  | p::l => by
    obtain ⟨x,s,e⟩ := split_cut l
    cases x with
    | some q => exact ⟨some (p::q),s,by rw [e]; rfl⟩
    | none =>
      have e : l = s.map posU := e
      rcases p with (_|t)|c
      · exact ⟨some [],s,by rw [e]; rfl⟩
      · exact ⟨none,.inl t::s,by rw [e]; rfl⟩
      · exact ⟨none,.inr c::s,by rw [e]; rfl⟩

/-- Any posts with a last row to the start number `t` are a plan with at most `t+1` entries. -/
theorem plan_exists : ∀ (t : ℕ) (l : List Post), ∃ P : Plan, plP P = l ++ [.inl t] ∧ P.length ≤ t+1
  | 0, l => ⟨[some l],by rw [plP,plP,phP,List.map_nil,List.append_nil],le_rfl⟩
  | t+1, l => by
    obtain ⟨x,s,e⟩ := split_cut l
    obtain ⟨P,hP,len⟩ := plan_exists t s
    refine ⟨x::P,?_,by rw [List.length_cons]; omega⟩
    rw [plP,hP,List.map_append,e,List.append_assoc]; rfl

/-- **Every sequence.** `S` is a word with a cut inside `n+1` closed starts and posts `l`. After it: a row to the
cut, any words and rows `k`, and a last row to a start `t ≤ n`. The whole has an exact power of the action
of `S`, provided the later words are not above it. -/
theorem Moves.every (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) {S : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length)) :
    ∃ h : O → O, Moves S h ∧ ∀ (k : List Post) (t : ℕ), t ≤ n → (∀ t, .inl t ∈ k → t ≤ n+1) →
      (∀ w : Mw, .inr w ∈ k → ∀ r, w.1.2 r ≤ h r) → ∃ P : Plan, plP P = k ++ [.inl t] ∧
        Moves (fun j => S j ++ poR (opens n L j) (.inl 0::(k ++ [.inl t])) (j+(S j).length))
          (powF h (plO n P ((ω:O)^((zp l+1 : ℕ):O)))) := by
  obtain ⟨h,mS,all⟩ := Moves.plan n L b cl l lt hS
  refine ⟨h,mS,fun k t ht hk hw => ?_⟩
  obtain ⟨P,hP,len⟩ := plan_exists t k
  refine ⟨P,hP,?_⟩
  have p := all P (by omega) (fun s q => ?_) fun w q => ?_
  · rwa [hP] at p
  · rw [hP] at q
    rcases List.mem_append.mp q with q|q
    · exact hk s q
    · obtain rfl := Sum.inl.inj (List.mem_singleton.mp q); omega
  · rw [hP] at q
    rcases List.mem_append.mp q with q|q
    · exact hw w q
    · cases List.mem_singleton.mp q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
