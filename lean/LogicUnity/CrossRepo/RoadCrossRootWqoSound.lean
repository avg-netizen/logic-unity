import LogicUnity.CrossRepo.RoadCrossRootWqoLet
/-!
# CROSS-ROOT: every answer of the amount program comes from a word

`Co.am_word`: an amount computed from a form is the amount of a word with the same rows, with some choice of markers.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}

theorem mulPow_mulPow (ne : c ≠ []) (hf : f ≠ 0) (hh : h ≠ 0) : cnfMulPow (cnfMulPow c f) h = cnfMulPow c (f+h) := by
  obtain ⟨o,e,t,e',rfl,b,q⟩ := mul_shape (small_pos hf) ne
  have p : (0:NONote) < f+h := small_pos (expo_ne hh)
  rw [b,q,show cnfMulPow ((o,e)::t) (f+h) = [(o,e+(f+h))] from if_pos p,
    show cnfMulPow [(o,e+f)] h = [(o,e+f+h)] from if_pos (small_pos hh)]
  congr 2
  exact note_inj (by simp only [NONote.repr_add,add_assoc])

theorem add_assoc' (gc : Good c) (gd : Good d) {e : Cnf} (ge : Good e) :
    cnfAdd (cnfAdd c d) e = cnfAdd c (cnfAdd d e) :=
  good_unique ((gc.add gd).add ge) (gc.add (gd.add ge)) (by
    rw [(gc.add gd).val_add ge,gc.val_add gd,gc.val_add (gd.add ge),gd.val_add ge,add_assoc])

/-- One closing row is the placed block `c34`. -/
theorem cap_c34 {n : ℕ} (hj : 4 < j) (hn : 0 < n) : relabel (j-3) (j-4+n) c34 = [nodeRow j (j+n)] := by
  rw [c34,relabel,List.map_cons,List.map_nil,map_node le_rfl le_rfl,if_pos rfl]
  congr 2 <;> omega

theorem dep_cap {a : Wd} {s : Sp} {p : List Dir} {t : ℕ} (o : Bool) (h : a.dep p true = some t) :
    (Wd.cap s a).dep (.c::p) o = some (if o = true then t else t+1) := by
  rw [Wd.dep,h]; rfl

/-- What a closed word gives. -/
structure Closed (D : Desc) (a e : Wd) (m : SKey) (d : Cnf) (X : Pat) (j : ℕ) : Prop where
  den : e.den j = a.den j ++ relabel (j-3) (j-4+(a.den j).length) X
  inc : ∀ k, e.inc D k = absorbS D k m d
  has : ∀ Y, e.has Y = a.has Y
  fin : e.fin m = true
  shut : e.shut = true

/-- The cuts of a word under rows to its start. -/
structure CapCuts (a e : Wd) (j : ℕ) : Prop where
  dep : ∀ p o t, a.dep p true = some t → ∃ p', e.dep p' o = some (if o = true then t else t+1) ∧ e.mkpos p' j = a.mkpos p j
  new : ∀ p t, a.dep p true = some t → ∃ p', e.dS p' = some (t,0) ∧ e.mkpos p' j = a.mkpos p j
  old : ∀ p t, a.dS p = some t → ∃ p', e.dS p' = some t ∧ e.mkpos p' j = a.mkpos p j

theorem closed_cap {a : Wd} {s : Sp} (hj : 4 < j) (sk : s.key = some k') (ha : a.inc D k' = some c) (ne : c ≠ []) :
    Closed D a (.cap s a) k' (cnfMulPow c nOne) c34 j := by
  have g := (s.jumps sk).1
  refine ⟨by rw [cap_c34 hj (a.pos j),Wd.den,capStep],fun k => ?_,fun Y => by rw [Wd.has],
    by rw [Wd.fin,key_fin sk,sameS_refl g],rfl⟩
  rw [Wd.inc,sk,Option.bind_some,ha,Option.bind_some,if_neg (by rw [List.isEmpty_iff]; exact ne)]

theorem closed_ovr {a : Wd} {s : Sp} (sk : s.key = some k') (ha : a.inc D k' = some c) (ne : c ≠ [])
    (hs : smallG n X = some f) (f0 : f ≠ 0) : Closed D a (.ovr s a X n) k' (cnfMulPow c f) X j := by
  have g := (s.jumps sk).1
  refine ⟨by rw [Wd.den,Product.placed],fun k => ?_,fun Y => by rw [Wd.has],
    by rw [Wd.fin,key_fin sk,sameS_refl g],rfl⟩
  rw [Wd.inc,sk,Option.bind_some,ha,Option.bind_some,hs,Option.bind_some,
    if_neg (not_or.mpr ⟨by rw [List.isEmpty_iff]; exact ne,f0⟩)]

theorem Closed.trans {a e e' : Wd} (hj : 4 < j) (p : Closed D a e k' c X j) (q : Closed D e e' k' d Y j) :
    Closed D a e' k' d (product X Y) j := by
  refine ⟨?_,q.inc,fun Z => (q.has Z).trans (p.has Z),q.fin,q.shut⟩
  rw [q.den,p.den,Co.relabel_product (by omega) _ _ _ (a.pos j),List.append_assoc,List.length_append,Co.relabel_length]

theorem digit_ne (h : Digit c d) : d ≠ [] := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := h; simp

theorem closed_caps {s : Sp} (hj : 4 < j) (sk : s.key = some k') {a : Wd} (ha : a.inc D k' = some c) (ne : c ≠ []) :
    ∀ n, ∃ e, Closed D a e k' ((fun c => cnfMulPow c nOne)^[n+1] c) (capsP (n+1)) j ∧ CapCuts a e j
  | 0 => ⟨_,closed_cap hj sk ha ne,fun p o t h => ⟨.c::p,dep_cap o h,by rw [Wd.mkpos]⟩,
      fun p t h => ⟨.c::p,Wd.dS_cap.mpr (.inl ⟨h,rfl⟩),by rw [Wd.mkpos]⟩,
      fun p t h => ⟨.c::p,Wd.dS_cap.mpr (.inr h),by rw [Wd.mkpos]⟩⟩
  | n+1 => by
    obtain ⟨e,h,q⟩ := closed_caps hj sk ha ne n
    have g := (s.jumps sk).1
    refine ⟨.cap s e,?_,fun p o t h => ?_,fun p t h => ?_,fun p t h => ?_⟩
    · rw [← capsP_mul,Function.iterate_succ_apply']
      exact h.trans hj (closed_cap hj sk (by rw [h.inc,absorbS_same g]) (digit_ne (iter_digit ne n)))
    · obtain ⟨p',a',b'⟩ := q.dep p true t h
      exact ⟨.c::p',dep_cap o a',by rw [Wd.mkpos,b']⟩
    · obtain ⟨p',a',b'⟩ := q.dep p true t h
      exact ⟨.c::p',Wd.dS_cap.mpr (.inl ⟨a',rfl⟩),by rw [Wd.mkpos,b']⟩
    · obtain ⟨p',a',b'⟩ := q.old p t h
      exact ⟨.c::p',Wd.dS_cap.mpr (.inr a'),by rw [Wd.mkpos,b']⟩

theorem closed_sml {s : Sp} (hj : 4 < j) (sk : s.key = some k') (t : Sml X f) : ∀ {a : Wd} {c : Cnf}, a.inc D k' = some c →
    c ≠ [] → ∃ e, Closed D a e k' (cnfMulPow c f) X j := by
  have g := (s.jumps sk).1
  induction t with
  | one hs f0 => exact fun ha ne => ⟨_,closed_ovr sk ha ne hs f0⟩
  | mul hs f0 t ih =>
    intro a c ha ne
    have p := closed_ovr (j:=j) sk ha ne hs f0
    have ne' := digit_ne (mul_digit f0 ne)
    obtain ⟨e,q⟩ := ih (by rw [p.inc,absorbS_same g]) ne'
    exact ⟨e,by rw [← mulPow_mulPow ne f0 t.ne.2]; exact p.trans hj q⟩

theorem closed_clM (hS : ∀ X f, g.sm X = some f → ∃ n, smallG n X = some f) {s : Sp} (hj : 4 < j) (sk : s.key = some k') {a : Wd} (ha : a.inc D k' = some c)
    (h : clM g.sm X c = some d) : ∃ e, Closed D a e k' d X j ∧ (X = capsP X.length → CapCuts a e j) := by
  unfold clM at h
  split_ifs at h with p q
  · obtain ⟨p1,p2⟩ := not_or.mp p
    have ne : c ≠ [] := fun e => p1 (by rw [e]; rfl)
    obtain rfl := Option.some.inj h
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr p2).ne'
    obtain ⟨e,r,t⟩ := closed_caps hj sk ha ne n
    refine ⟨e,?_,fun _ => t⟩
    rw [hn]
    rw [show X = capsP (n+1) by rw [← Nat.succ_eq_add_one,← hn]; exact q]
    exact r
  · obtain ⟨p1,p2⟩ := not_or.mp p
    have ne : c ≠ [] := fun e => p1 (by rw [e]; rfl)
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e,r⟩ := closed_sml hj sk (sx_some hS hf) ha ne
    exact ⟨e,r,fun q' => absurd q' q⟩

namespace Co

/-- What is known of a word for the form `C`. -/
structure Word (g : Rdr) (D : Desc) (C : Co) (j : ℕ) (k : SKey) (c : Cnf) (e : Wd) : Prop where
  den : e.den j = C.den j
  inc : e.inc D k = some c
  has : ∀ x ∈ prt (keyG g) (letG g) C j, ∃ X : Tr, e.has X.rows = true ∧ X.desc.bind asExpr = some x
  fin : lastK (keyG g) C j = some k → e.fin k = true
  shut : shC (letG g) C j = true → e.shut = true
  dep : ∀ o x d, dpC o C j x = some d → ∃ p, e.dep p o = some d ∧ e.mkpos p j = x
  dS : ∀ x t, ds (keyG g) (letG g) D C j x = some t → ∃ p, e.dS p = some t ∧ e.mkpos p j = x

theorem key_parts {s : Sp} (h : s.key = some k) : ∀ x ∈ kx (some k), ∃ X : Tr, s.has X.rows = true ∧ X.desc.bind asExpr = some x := by
  intro x m
  cases s with
  | eps => rw [Sp.key] at h; obtain rfl := Option.some.inj h; exact absurd m List.not_mem_nil
  | ins i p q =>
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p,by simp [Sp.has],hu⟩
    · rw [List.mem_singleton.mp m]; exact ⟨q,by simp [Sp.has],hv⟩

/-- The largest step is a step of the class. -/
theorem top_step (hg : SndR g) : ∀ (C : Co) {j : ℕ} {k : SKey}, 4 < j → top (keyG g) C j = some k → ∃ s : Sp, s.key = some k
  | .st T, j, k, hj, h => by obtain ⟨s,a,_⟩ := keyG_some hg hj h; exact ⟨s,a⟩
  | .cat a b, j, k, hj, h => by
    rw [top] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rcases maxK_or x y with e|e <;> rw [e]
    · exact top_step hg a hj hx
    · exact top_step hg b (by omega) hy
  | .ov a _, j, k, hj, h => top_step hg a hj h
  | .mk a _ _, j, k, hj, h => top_step hg a hj h

theorem asSt_some {a : Co} (h : a.asSt = some T) : a = .st T := by
  cases a <;> simp [asSt] at h; subst h; rfl

theorem dx_digit (h : Digit c d) : dx (some d) = dx (some c) := by
  obtain ⟨o,e,t,e',rfl,rfl,_⟩ := h
  cases o <;> rfl

theorem sh_digit {a : Co} (ha : a.asSt = some T) (h : (letG g).dig X = some [(o,(0:NONote))]) : shC (letG g) (.ov a X) j = false := by
  simp [shC,ha,h]

/-- `hiW` under its outermost closing. -/
def hiT (s : Sp) : ℕ → Wd → Wd
  | m+1, .cat a b => .cat a (hiW s m b)
  | _, w => w
def hiE : ℕ → List Dir
  | 0 => []
  | m+1 => .r::hiD m

theorem hiW_T (s : Sp) : ∀ (m : ℕ) (w : Wd), hiW s m w = .cap s (hiT s m w)
  | 0, w => by cases w <;> rfl
  | m+1, w => by cases w <;> rfl
theorem hiD_E : ∀ m, hiD m = .c::hiE m
  | 0 => rfl
  | m+1 => rfl

/-- What is known of nested closings. -/
def Nest (g : Rdr) (D : Desc) (C : Co) (j x : ℕ) (k : SKey) (t : Cnf × ℕ) (w : Wd) : Prop :=
  w.inc D k = some t.1 ∧ (∀ x ∈ prt (keyG g) (letG g) C j, ∃ X : Tr, w.has X.rows = true ∧ X.desc.bind asExpr = some x) ∧
  if C.isCat = true then t.2+1 ≤ w.wide ∧ ∀ s, (hiT s t.2 w).den j = C.den j ∧ (hiT s t.2 w).mkpos (hiE t.2) j = x
  else ∃ m, t.2 = m+1 ∧ m+1 ≤ w.wide ∧ ∀ s, (hiW s m w).den j = C.den j ∧ (hiW s m w).mkpos (hiD m) j = x

theorem wide_cat {w : Wd} (h : n+1 ≤ w.wide) : ∃ p q, w = .cat p q := by
  cases w <;> first | exact ⟨_,_,rfl⟩ | exact absurd h (by simp [Wd.wide])

theorem rpN_zero : rpN 0 0 = omegaNote := note_inj (by rw [rpN_repr,omegaNote_repr]; simp [twr])
theorem rpN_tow (n : ℕ) : rpN (n+1) 0 = towN n := note_inj (by
  rw [rpN_repr,towN_repr,twr]; simp [twr_pow])

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
