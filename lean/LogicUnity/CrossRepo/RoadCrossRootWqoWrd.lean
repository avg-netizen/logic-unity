import LogicUnity.CrossRepo.RoadCrossRootWqoWdec
import LogicUnity.CrossRepo.RoadCrossRootWqoNormal
/-!
# CROSS-ROOT: unique reading in the wider class

`Ww.co w j`: the word `w` at the slot `j` in the four constructors of `Co`.
* `Ww.good`: a word with `wf` has a good form with its rows. So the row reader and the normal form of tapes apply without change:
  **`wide_reading`** (`Co.Rw`, `Co.canon`), **`wide_pw`** (the program `Co.pw` returns the canonical form), `wide_peel` (`peelT`, the bottom of `nfT`).
* **`step_same`**: steps with keys and the same rows have the same key, the same stage and the same rows of the parts.
* **`top_unique`**: words with the same rows have the same largest step. So the step of a closing is forced by the rows.
* **`amount_unique`**: words with the same rows have the same amount in their largest step, over every base of the class.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x y s r z : O} {i j n M d : ℕ} {U V W X P : Pat} {a b p q : At} {c e t d' : Tm} {k k' : SK} {A B : Bl} {w w' : Ww}

/-! ## Words in the old constructors -/

def St.sp : St → Sp
  | .eps => .eps
  | .ins i p q => .ins i (.leaf p.rows 0) (.leaf q.rows 0)
def Ww.wd : Ww → Wd
  | .st s => .one s.sp
  | .cat a b => .cat a.wd b.wd
  | .cp a => .cap .eps a.wd
  | .ov a X => .ovr .eps a.wd X.rows 0
  | .mk a p v => .mk .eps a.wd p v
/-- The form of a word at the slot `j`. -/
def Ww.co (w : Ww) (j : ℕ) : Co := w.wd.core j

theorem St.sp_step (s : St) : s.sp.step = s.step := by
  cases s with
  | eps => rw [St.sp,Sp.step,St.step]
  | ins i p q => rw [St.sp,Sp.step,St.step,Tr.rows,Tr.rows]

theorem Ww.wd_dep : ∀ (w : Ww) (p : List Dir) (o : Bool), w.wd.dep p o = w.dep p o
  | .st _, p, o => by simp [Ww.wd,Ww.dep,Wd.dep]
  | .ov _ _, p, o => by simp [Ww.wd,Ww.dep,Wd.dep]
  | .mk _ _ _, p, o => by simp [Ww.wd,Ww.dep,Wd.dep]
  | .cat a b, p, o => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp [Ww.wd,Ww.dep,Wd.dep,a.wd_dep,b.wd_dep]
  | .cp a, p, o => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp [Ww.wd,Ww.dep,Wd.dep,a.wd_dep]
theorem Ww.wd_dS : ∀ (w : Ww) (p : List Dir), w.wd.dS p = w.dS p
  | .st _, p => by simp [Ww.wd,Ww.dS,Wd.dS]
  | .ov _ _, p => by simp [Ww.wd,Ww.dS,Wd.dS]
  | .mk a q v, p => by rcases p with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> simp [Ww.wd,Ww.dS,Wd.dS,a.wd_dS]
  | .cat a b, p => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp [Ww.wd,Ww.dS,Wd.dS,a.wd_dS]
  | .cp a, p => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,Ww.dS,Wd.dS,a.wd_dS,a.wd_dep]
    cases a.dep p true <;> rfl
mutual
theorem Ww.wd_den : ∀ w : Ww, w.wd.den = w.den
  | .st s => by rw [Ww.wd,Wd.den,Ww.den,s.sp_step]
  | .cat a b => by rw [Ww.wd,Wd.den,Ww.den,a.wd_den,b.wd_den]
  | .cp a => by rw [Ww.wd,Wd.den,Ww.den,a.wd_den]
  | .ov a X => by rw [Ww.wd,Wd.den,Ww.den,a.wd_den]
  | .mk a p v => by
    rw [Ww.wd,Wd.den,Ww.den,a.wd_den,a.wd_dS]
    simp only [a.wd_mkpos]
theorem Ww.wd_mkpos : ∀ (w : Ww) (p : List Dir) (j : ℕ), w.wd.mkpos p j = w.mkpos p j
  | .st _, p, j => by simp [Ww.wd,Ww.mkpos,Wd.mkpos]
  | .ov _ _, p, j => by simp [Ww.wd,Ww.mkpos,Wd.mkpos]
  | .cat a b, p, j => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,Ww.mkpos,Wd.mkpos,a.wd_mkpos,b.wd_mkpos,a.wd_den]
  | .cp a, p, j => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,Ww.mkpos,Wd.mkpos,a.wd_mkpos]
  | .mk a q v, p, j => by rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,Ww.mkpos,Wd.mkpos,a.wd_mkpos]
end

/-! ## Good words -/

theorem let_some {t : Option Tm} (h : letB t = true) : ∃ e, t = some e ∧ e ≠ .z := by
  cases t with
  | none => cases h
  | some e => exact ⟨e,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩
theorem bl_head (h : B.ex = some e) (ne : e ≠ .z) : Headed B.rows ∧ B.rows ≠ [] :=
  ⟨Block.headed (Bl.reads B h).2,List.length_pos_iff.mp (len_pos h ne)⟩

theorem Ww.rd : ∀ w : Ww, w.wf = true → w.wd.Rd
  | .st _, _ => trivial
  | .cat a b, h => by rw [Ww.wf,Bool.and_eq_true] at h; exact ⟨a.rd h.1,b.rd h.2⟩
  | .cp a, h => by rw [Ww.wf] at h; exact a.rd h
  | .ov a X, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨e,he,ne⟩ := let_some h.2
    exact ⟨bl_head he ne,a.rd h.1⟩
  | .mk a p v, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    exact ⟨by rw [a.wd_dS]; exact h.2,a.rd h.1⟩

def St.cd : St → Sc
  | .eps => none
  | .ins i p q => some (i,p.rows,q.rows)
theorem St.cd_step (s : St) : s.cd.step = s.step := by cases s <;> rw [St.step] <;> rfl
theorem St.cd_ok {s : St} (h : s.key = some k) : s.cd.Ok := by
  cases s with
  | eps => trivial
  | ins i p q =>
    rw [St.key] at h
    obtain ⟨u,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    exact bl_head (atL_some hv).1 (by simp)

/-- All steps of a word. -/
def Ww.stl : Ww → List St
  | .st s => [s]
  | .cat a b => a.stl ++ b.stl
  | .cp a => a.stl
  | .ov a _ => a.stl
  | .mk a _ _ => a.stl

theorem Ww.stl_key : ∀ w : Ww, w.wf = true → ∀ s ∈ w.stl, s.key.isSome = true
  | .st s, h, t, m => by rw [Ww.wf] at h; rw [List.mem_singleton.mp m]; exact h
  | .cat a b, h, t, m => by
    rw [Ww.wf,Bool.and_eq_true] at h
    exact (List.mem_append.mp m).elim (a.stl_key h.1 t) (b.stl_key h.2 t)
  | .cp a, h, t, m => by rw [Ww.wf] at h; exact a.stl_key h t m
  | .ov a _, h, t, m => by rw [Ww.wf,Bool.and_eq_true] at h; exact a.stl_key h.1 t m
  | .mk a _ _, h, t, m => by rw [Ww.wf,Bool.and_eq_true] at h; exact a.stl_key h.1 t m

/-- The steps of the form are the steps of the word. -/
theorem Ww.stl_steps : ∀ (w : Ww) {j : ℕ}, w.wf = true → 4 < j → (∀ t ∈ (w.co j).steps j, j ≤ t.1 ∧ ∃ s ∈ w.stl, t.2 = s.step t.1) ∧
    ∀ s ∈ w.stl, ∃ t ∈ (w.co j).steps j, t.2 = s.step t.1
  | .st s, j, _, _ => by
    refine ⟨fun t m => ?_,fun t m => ⟨(j,s.step j),?_,?_⟩⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨le_rfl,s,List.mem_singleton_self _,by rw [← s.sp_step]⟩
    · rw [← s.sp_step]; exact List.mem_singleton_self _
    · rw [List.mem_singleton.mp m]
  | .cat a b, j, h, hj => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨a1,a2⟩ := a.stl_steps h.1 hj
    obtain ⟨b1,b2⟩ := b.stl_steps (j:=j+(a.wd.den j).length) h.2 (by omega)
    have l : (a.co j).den j = a.wd.den j := (a.wd.core_ok hj (a.rd h.1)).den
    have e : (((Ww.cat a b).co j).steps j) = (a.co j).steps j ++ (b.co (j+(a.wd.den j).length)).steps (j+((a.co j).den j).length) := rfl
    rw [e,l]
    refine ⟨fun t m => ?_,fun s m => ?_⟩
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨x,s,y,z⟩ := a1 t m; exact ⟨x,s,List.mem_append_left _ y,z⟩
      · obtain ⟨x,s,y,z⟩ := b1 t m; exact ⟨by omega,s,List.mem_append_right _ y,z⟩
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨t,x,y⟩ := a2 s m; exact ⟨t,List.mem_append_left _ x,y⟩
      · obtain ⟨t,x,y⟩ := b2 s m; exact ⟨t,List.mem_append_right _ x,y⟩
  | .cp a, j, h, hj => by rw [Ww.wf] at h; exact a.stl_steps h hj
  | .ov a _, j, h, hj => by rw [Ww.wf,Bool.and_eq_true] at h; exact a.stl_steps h.1 hj
  | .mk a _ _, j, h, hj => by rw [Ww.wf,Bool.and_eq_true] at h; exact a.stl_steps h.1 hj

/-- **A word of the wider class has a good form with the same rows.** -/
theorem Ww.good (w : Ww) (h : w.wf = true) (hj : 4 < j) : (w.co j).Good j ∧ (w.co j).den j = w.den j := by
  have q := w.wd.core_ok hj (w.rd h)
  refine ⟨⟨q.ok,fun t m => ?_⟩,by rw [Ww.co,q.den,w.wd_den]⟩
  obtain ⟨_,s,m,e⟩ := (w.stl_steps h hj).1 t m
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (w.stl_key h s m)
  exact ⟨s.cd,St.cd_ok hk,by rw [s.cd_step]; exact e⟩

/-- **Unique reading of words of the wider class**: the same rows exactly if the rewritings join the forms, so exactly if the canonical forms agree. -/
theorem wide_reading (h : w.wf = true) (h' : w'.wf = true) (hj : 4 < j) :
    (w.den j = w'.den j ↔ Co.Rw (w.co j) (w'.co j)) ∧ (w.den j = w'.den j ↔ (w.co j).canon = (w'.co j).canon) := by
  obtain ⟨g,d⟩ := w.good h hj
  obtain ⟨g',d'⟩ := w'.good h' hj
  rw [← d,← d']
  exact ⟨Co.Rw_iff hj g.1 g'.1,Co.den_canon hj g.1 g'.1⟩

/-- **The row reader** returns the canonical form of every word of the wider class. -/
theorem wide_pw (h : w.wf = true) (hj : 4 < j) : Co.pw j (w.den j) = some (w.co j).canon := by
  obtain ⟨g,d⟩ := w.good h hj
  rw [← d]; exact Co.pw_word hj g

/-- **The bottom of the normal form** `nfT` of a row over a base of the class: the word of the row goes with the word of the base. -/
theorem wide_peel (h : B.ex = some e) (ne : e ≠ .z) (hw : w.wf = true) : peelT (Bl.row B w).rows = match peelT B.rows with
    | none => some (B.rows.length,(w.co (slot B.rows)).canon)
    | some (m,u) => some (m,(Co.cat u (w.co (slot B.rows))).canon) := by
  have p := len_pos h ne
  obtain ⟨g,d⟩ := w.good hw (j:=slot B.rows) (by rw [slot4]; omega)
  rw [Bl.rows,← d]
  rw [slot4] at g ⊢
  exact peel_app p g

/-! ## Steps and the largest step -/

/-- **Steps with the same rows.** -/
theorem step_same {s s' : St} (hj : 4 < j) (h : s.key = some k) (h' : s'.key = some k') (e : s.step j = s'.step j) :
    k = k' ∧ s.cd = s'.cd := by
  have c : s.cd = s'.cd := by
    have a := (stepOf_iff (T:=s.step j) hj).mpr ⟨St.cd_ok h,by rw [s.cd_step]⟩
    have b := (stepOf_iff (T:=s.step j) hj).mpr ⟨St.cd_ok h',by rw [s'.cd_step]; exact e⟩
    exact Option.some.inj (a.symm.trans b)
  refine ⟨?_,c⟩
  cases s with
  | eps =>
    cases s' with
    | eps => exact Option.some.inj (h.symm.trans h')
    | ins i p q => simp [St.cd] at c
  | ins i p q =>
    cases s' with
    | eps => simp [St.cd] at c
    | ins i' p' q' =>
      simp only [St.cd,Option.some.injEq,Prod.mk.injEq] at c
      obtain ⟨rfl,cp,cq⟩ := c
      rw [St.key] at h h'
      obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u',hu',h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨v',hv',rfl⟩ := Option.map_eq_some_iff.mp h'
      have x := ex_unique (atL_some hu).1 (atL_some hu').1 cp
      have y := ex_unique (atL_some hv).1 (atL_some hv').1 cq
      injection x with x _
      injection y with y _
      rw [x,y]

/-- The place of a step in the order of the steps. -/
noncomputable def kap : SK → WithBot (ℕ ×ₗ O ×ₗ O)
  | none => ⊥
  | some (i,p,q) => ((toLex (i,toLex (p.val,q.val)) : ℕ ×ₗ O ×ₗ O) : WithBot (ℕ ×ₗ O ×ₗ O))

theorem kap_lt (h : KNf p q) {p' q' : At} (h' : KNf p' q') : kltB i p q j p' q' = true ↔ kap (some (i,p,q)) < kap (some (j,p',q')) := by
  rw [klt_iff h.pos h.coef h'.pos h'.coef,kap,kap,WithBot.coe_lt_coe,Prod.Lex.toLex_lt_toLex]
  dsimp only
  rw [Prod.Lex.toLex_lt_toLex]
  unfold KLe
  tauto

theorem kap_inj (h : SNf k) (h' : SNf k') (e : kap k = kap k') : k = k' := by
  rcases k with _|⟨i,p,q⟩ <;> rcases k' with _|⟨j,p',q'⟩
  · rfl
  · exact absurd e.symm (WithBot.coe_ne_bot)
  · exact absurd e (WithBot.coe_ne_bot)
  · have e1 := toLex.injective (WithBot.coe_injective e)
    obtain ⟨rfl,e2⟩ := Prod.mk.inj e1
    obtain ⟨x,y⟩ := Prod.mk.inj (toLex.injective e2)
    rw [At.inj _ _ h.pos h'.pos x,At.inj _ _ h.coef h'.coef y]

theorem kap_max (h : SNf k) (h' : SNf k') : kap (maxS k k') = max (kap k) (kap k') ∧ (maxS k k' = k ∨ maxS k k' = k') := by
  rcases k with _|⟨i,p,q⟩ <;> rcases k' with _|⟨j,p',q'⟩
  · exact ⟨(max_self _).symm,.inl rfl⟩
  · exact ⟨(max_eq_right bot_le).symm,.inr rfl⟩
  · exact ⟨(max_eq_left bot_le).symm,.inl rfl⟩
  · unfold maxS
    dsimp only
    split_ifs with g
    · exact ⟨(max_eq_right ((kap_lt h h').mp g).le).symm,.inr rfl⟩
    · exact ⟨(max_eq_left (not_lt.mp fun l => g ((kap_lt h h').mpr l))).symm,.inl rfl⟩

/-- **The largest step** is a step of the word, and no step of the word lies above it. -/
theorem Ww.top_spec : ∀ (w : Ww) {k : SK}, w.top = some k → (∃ s ∈ w.stl, s.key = some k) ∧
    ∀ s ∈ w.stl, ∃ k', s.key = some k' ∧ kap k' ≤ kap k
  | .st s, k, h => by
    rw [Ww.top] at h
    exact ⟨⟨s,List.mem_singleton_self _,h⟩,fun t m => ⟨k,by rw [List.mem_singleton.mp m]; exact h,le_rfl⟩⟩
  | .cat a b, k, h => by
    rw [Ww.top] at h
    obtain ⟨k1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨s1,m1,e1⟩,f1⟩ := a.top_spec h1
    obtain ⟨⟨s2,m2,e2⟩,f2⟩ := b.top_spec h2
    obtain ⟨mx,ch⟩ := kap_max (a.jumps h1).1 (b.jumps h2).1
    refine ⟨?_,fun s m => ?_⟩
    · rcases ch with ch|ch
      · exact ⟨s1,List.mem_append_left _ m1,by rw [e1,ch]⟩
      · exact ⟨s2,List.mem_append_right _ m2,by rw [e2,ch]⟩
    · rw [mx]
      rcases List.mem_append.mp m with m|m
      · obtain ⟨k',x,y⟩ := f1 s m; exact ⟨k',x,y.trans (le_max_left _ _)⟩
      · obtain ⟨k',x,y⟩ := f2 s m; exact ⟨k',x,y.trans (le_max_right _ _)⟩
  | .cp a, k, h => by rw [Ww.top] at h; exact a.top_spec h
  | .ov a _, k, h => by rw [Ww.top] at h; exact a.top_spec h
  | .mk a _ _, k, h => by rw [Ww.top] at h; exact a.top_spec h

/-- Every step of `w` is a step of `w'` with the same key, if the rows agree. -/
theorem same_steps (h : w.wf = true) (h' : w'.wf = true) (hj : 4 < j) (e : w.den j = w'.den j) :
    ∀ s ∈ w.stl, ∃ s' ∈ w'.stl, s.key = s'.key ∧ s.cd = s'.cd := by
  intro s m
  obtain ⟨g,_⟩ := w.good h hj
  have r := ((wide_reading h h' hj).1.mp e).steps g.1.full j hj.le
  obtain ⟨t,mt,et⟩ := (w.stl_steps h hj).2 s m
  rw [r] at mt
  obtain ⟨l,s',m',et'⟩ := (w'.stl_steps h' hj).1 t mt
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (w.stl_key h s m)
  obtain ⟨k',hk'⟩ := Option.isSome_iff_exists.mp (w'.stl_key h' s' m')
  obtain ⟨a,b⟩ := step_same (hj.trans_le l) hk hk' (et.symm.trans et')
  exact ⟨s',m',by rw [hk,hk',a],b⟩

/-- **The largest step is determined by the rows.** So a closing has only one possible step. -/
theorem top_unique (h : w.wf = true) (h' : w'.wf = true) (hj : 4 < j) (e : w.den j = w'.den j) (t : w.top = some k) (t' : w'.top = some k') :
    k = k' := by
  have key : ∀ {w w' : Ww} {k k' : SK}, w.wf = true → w'.wf = true → w.den j = w'.den j → w.top = some k → w'.top = some k' → kap k ≤ kap k' := by
    intro w w' k k' h h' e t t'
    obtain ⟨⟨s,m,hs⟩,_⟩ := w.top_spec t
    obtain ⟨s',m',e',_⟩ := same_steps h h' hj e s m
    obtain ⟨k2,x,y⟩ := (w'.top_spec t').2 s' m'
    rw [← e',hs] at x
    obtain rfl := Option.some.inj x
    exact y
  exact kap_inj (w.jumps t).1 (w'.jumps t').1 (le_antisymm (key h h' e t t') (key h' h e.symm t' t))

/-! ## The amount -/

theorem seg_all {S S' : ℕ → Pat} (g : Segment S) (g' : Segment S') (hj : 4 < j) (e : S j = S' j) (hi : 4 < i) : S i = S' i := by
  have five : S 5 = S' 5 := by
    have a := g.shift 5 (by omega) 5 (by omega) le_rfl (j-5)
    have b := g'.shift 5 (by omega) 5 (by omega) le_rfl (j-5)
    rw [show 5+(j-5) = j by omega] at a b
    have m : StrictMono (sh 5 (j-5)) := fun x y l => by unfold sh; split_ifs <;> omega
    exact List.map_injective_iff.mpr (RawNodeProjection.mapRow_injective m) (a.trans (e.trans b.symm))
  have a := g.shift 5 (by omega) 5 (by omega) le_rfl (i-5)
  have b := g'.shift 5 (by omega) 5 (by omega) le_rfl (i-5)
  rw [show 5+(i-5) = i by omega] at a b
  rw [← a,← b,five]

theorem cat_den (a b : Ww) : (Ww.cat a b).den = two a.den b.den := by rw [Ww.den]

/-- The word `w` between a closed step and a step. -/
def probe (s : St) (w : Ww) : Ww := .cat (.cp (.st s)) (.cat w (.st s))

theorem probe_ex {s : St} (hs : s.key = some k) (hB : B.ex = some (.at a .z)) (h : w.wf = true) (t : w.top = some k) (i : w.inc a k = some c) :
    ∃ d : Tm, d.Nf ∧ ω ≤ d.val ∧ d.val = ω+(c.val+1) ∧ (Bl.row B (probe s w)).ex = some (.at (outA k a d) .z) := by
  have ps := pc_st hs
  have nc := w.inc_nf i
  obtain ⟨n1,v1⟩ := mulPow_spec one_spec.1 one_spec.1 (by rw [one_spec.2]; exact zero_lt_one)
  rw [one_spec.2,one_mul,opow_one] at v1
  obtain ⟨n2,v2⟩ := add_spec nc one_spec.1
  obtain ⟨n3,v3⟩ := add_spec n1 n2
  rw [v1,v2,one_spec.2] at v3
  have om : ω ≤ (add (mulPow oneT oneT) (add c oneT)).val := by rw [v3]; exact le_self_add
  refine ⟨_,n3,om,v3,?_⟩
  have t1 : (Ww.cp (.st s)).top = some k := by rw [Ww.top,ps.top]
  have t2 : (Ww.cat w (.st s)).top = some k := by rw [Ww.top,t,Option.bind_some,ps.top,Option.map_some,maxS_self]
  have t3 : (probe s w).top = some k := by rw [probe,Ww.top,t1,Option.bind_some,t2,Option.map_some,maxS_self]
  have i1 : (Ww.cp (.st s)).inc a k = some (mulPow oneT oneT) := by
    rw [Ww.inc,ps.top,Option.bind_some,ps.inc,nzT_pos (by rw [one_spec.2]; exact zero_lt_one),Option.bind_some,absS_same]
  have i3 : (probe s w).inc a k = some (add (mulPow oneT oneT) (add c oneT)) := by
    rw [probe,Ww.inc,i1,Option.bind_some,Ww.inc,i,Option.bind_some,ps.inc,Option.map_some,Option.map_some]
  have f : (probe s w).fin k = true := by rw [probe,Ww.fin,Ww.fin,ps.fin]
  have g : (probe s w).wf = true := by simp only [probe,Ww.wf,h,hs]; rfl
  rw [Bl.ex,hB,atm,Option.bind_some,t3,Option.bind_some,g,f,if_pos (show (true && true) = true from rfl),i3,Option.bind_some,finT,
    if_pos (by rw [bne_iff_ne,ne_eq,cmpT_lt n3 om_spec.1,om_spec.2,not_lt]; exact om)]

/-- **The amount is determined by the rows**: words with the same rows have the same amount in their largest step, over every base of the class. -/
theorem amount_unique (hB : B.ex = some (.at a .z)) (h : w.wf = true) (h' : w'.wf = true) (hj : 4 < j) (e : w.den j = w'.den j)
    (t : w.top = some k) (i : w.inc a k = some c) (t' : w'.top = some k') (i' : w'.inc a k' = some d') : k = k' ∧ c = d' := by
  obtain rfl := top_unique h h' hj e t t'
  refine ⟨rfl,?_⟩
  obtain ⟨⟨s,_,hs⟩,_⟩ := w.top_spec t
  have na := (Bl.reads B hB).1.1
  obtain ⟨kn,L,jl⟩ := w.jumps t
  obtain ⟨d1,n1,o1,v1,x1⟩ := probe_ex hs hB h t i
  obtain ⟨d2,n2,o2,v2,x2⟩ := probe_ex hs hB h' t' i'
  have sg := (w.spec na kn jl le_rfl a.val_eps h i).pass.seg
  have sg' := (w'.spec na kn jl le_rfl a.val_eps h' i').pass.seg
  have rr : (Bl.row B (probe s w)).rows = (Bl.row B (probe s w')).rows := by
    have p := len_pos hB (by simp)
    have l : 4 < slot B.rows + ((Ww.cp (.st s)).den (slot B.rows)).length := by rw [slot4]; omega
    have q := seg_all sg sg' hj e l
    have g : ∀ w : Ww, (Bl.row B (probe s w)).rows = B.rows ++ ((Ww.cp (.st s)).den (slot B.rows) ++
        two w.den (Ww.st s).den (slot B.rows + ((Ww.cp (.st s)).den (slot B.rows)).length)) := fun w => by
      rw [Bl.rows,probe,cat_den,cat_den]; rfl
    rw [g,g,two,two,q]
  have ea := ex_unique x1 x2 rr
  injection ea with ea _
  obtain ⟨_,y1⟩ := outA_spec kn na n1 o1
  obtain ⟨_,y2⟩ := outA_spec kn na n2 o2
  have q := jl.normal.strictMono.injective (y1.symm.trans ((congrArg At.val ea).trans y2))
  have q := (add_right_inj _).mp q
  rw [v1,v2] at q
  have q := (add_right_inj _).mp q
  exact Tm.inj _ _ (w.inc_nf i) (w'.inc_nf i') (Order.succ_injective (by rw [Order.succ_eq_add_one,Order.succ_eq_add_one]; exact q))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
