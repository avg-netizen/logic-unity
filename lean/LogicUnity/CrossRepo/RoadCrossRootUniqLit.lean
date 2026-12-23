import LogicUnity.CrossRepo.RoadCrossRootUniqPat

/-!
# CROSS-ROOT: literal tapes inside a canonical tape

`lit_lo`: a literal tape that stands inside rows with the property `Pt` describes an expression with finite
exponents only. With `tapeD_pt` this holds for all literal tapes inside a tape written by `tapeD` (`tapeD_lc`).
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
variable {T : ℕ → Pat} {X Y Z V P Q U : Pat} {D : ℕ → Pat} {w s : Word} {i j k n a b d o : ℕ}
open PointerCover.Stack (width emit addr build_cat build_zero write)

/-- The step begins with a head over the root. -/
def HdT (T : ℕ → Pat) : Prop := ∀ j, (T j)[0]? = some (Kr 3 4 j)

theorem HdT.app {A : ℕ → Pat} (h : HdT T) (e : ∀ j, ∃ W, A j = T j ++ W) : HdT A := by
  intro j
  obtain ⟨W,e⟩ := e j
  rw [e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h j)).1]; exact h j

theorem hd_eps : HdT epsStep := fun _ => rfl
theorem HdT.large (h : HdT T) : HdT (Product.largeRows T) := h.app fun j => large_ext T j
theorem HdT.base (h : HdT T) (P Q : Pat) : HdT (Diagram.baseStep T P Q) := h.app fun _ => ⟨_,rfl⟩

/-- The rows before the letter `k`. -/
def W (D : ℕ → Pat) (d : ℕ) (w : Word) (k : ℕ) : ℕ := width D d (w.take k)

theorem w_step (hD : ∀ p, p < d → 0 < (D p).length) (h : k < w.length) :
    W D d w (k+1) = W D d w k + PointerCover.Stack.cost D d w[k] ∧ 0 < PointerCover.Stack.cost D d w[k] := by
  constructor
  · unfold W
    rw [List.take_succ_eq_append_getElem h,PointerCover.Stack.width_cat]
    simp [PointerCover.Stack.width]
  · unfold PointerCover.Stack.cost; split_ifs with q
    · exact hD _ q
    · exact Nat.one_pos

theorem w_lt (hD : ∀ p, p < d → 0 < (D p).length) : ∀ {m : ℕ}, k < m → m ≤ w.length → W D d w k < W D d w m
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | m+1, h, l => by
    have := w_step hD (k:=m) (w:=w) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with q|q
    · have := w_lt hD q (by omega); omega
    · subst q; omega

theorem build_at (h : k < w.length) : ∃ Z, PointerCover.Stack.build U D d w = PointerCover.Stack.build U D d (w.take k) ++ (emit (slot U) D d (w.take k) w[k] ++ Z) := by
  refine ⟨write (slot U) D d (w.take k ++ [w[k]]) (w.drop (k+1)),?_⟩
  have e : w = w.take k ++ w[k] :: w.drop (k+1) := by rw [List.getElem_cons_drop,List.take_append_drop]
  conv_lhs => rw [e]
  rw [build_cat,PointerCover.Stack.write]

theorem build_length (s : Word) : (PointerCover.Stack.build U D d s).length = U.length + width D d s := by
  have := PointerCover.Stack.build_slot U D d s
  rw [slot4,slot4] at this; omega

theorem row_let {K : ℕ → Pat} {L : ℕ → Pat} (hL : HdT L) (hU : 0 < U.length) (h : k < w.length) (q : w[k] < d)
    (hK : ∀ p, p < d → D p = Product.placed L (K p) (slot U)) :
    (PointerCover.Stack.build U D d w)[U.length + W D d w k]? = some (Kr 3 4 (U.length + W D d w k + 4)) := by
  obtain ⟨Z,e⟩ := build_at (U:=U) (D:=D) (d:=d) h
  have s := slot4 U
  have n := (List.getElem?_eq_some_iff.mp (hL (slot U))).1
  have g : (emit (slot U) D d (w.take k) w[k])[0]? = some (Kr 3 4 (U.length + W D d w k + 4)) := by
    rw [emit,if_pos q,hK _ q,Above.liftAt,List.getElem?_map,Product.placed,List.getElem?_append_left n,hL]
    change some (mapRow (sh (slot U) (W D d w k)) (Kr 3 4 (slot U))) = _
    simp only [mapRow,Kr,List.map_cons,List.map_nil,sh,s]
    congr 3
    all_goals try (split_ifs <;> omega)
    simp only [List.cons.injEq]
    refine ⟨?_,?_,?_,trivial⟩ <;> split_ifs <;> omega
  rw [e,List.getElem?_append_right (by rw [build_length]; rfl),build_length]
  rw [show U.length + W D d w k - (U.length + width D d (w.take k)) = 0 from Nat.sub_self _,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).1]
  exact g

theorem row_link (hU : 0 < U.length) (h : k < w.length) (q : d ≤ w[k]) (l : w[k]-d < k) :
    (PointerCover.Stack.build U D d w)[U.length + W D d w k]? =
      some (Nr (U.length + W D d w (w[k]-d) + 4) (4 + (U.length + W D d w k))) := by
  obtain ⟨Z,e⟩ := build_at (U:=U) (D:=D) (d:=d) h
  have s := slot4 U
  have g : emit (slot U) D d (w.take k) w[k] = [Nr (U.length + W D d w (w[k]-d) + 4) (4 + (U.length + W D d w k))] := by
    rw [emit,if_neg (not_lt.mpr q),addr,List.take_take,Nat.min_eq_left l.le,node_nr (by omega)]
    unfold W
    rw [show slot U + width D d (w.take (w[k]-d)) = U.length + width D d (w.take (w[k]-d)) + 4 by omega,
      show slot U + width D d (w.take k) = 4 + (U.length + width D d (w.take k)) by omega]
  rw [e,g,List.getElem?_append_right (by rw [build_length]; rfl),build_length,
    show U.length + W D d w k - (U.length + width D d (w.take k)) = 0 from Nat.sub_self _]
  rfl

/-- `o` is the last letter of `s`. -/
def Cur (d : ℕ) (s : Word) : Option ℕ → Prop
  | none => ∀ k (h : k < s.length), d ≤ s[k]
  | some m => ∃ k, ∃ h : k < s.length, m = d+k ∧ s[k] < d ∧ ∀ k' (h' : k' < s.length), k < k' → d ≤ s[k']

/-- **The word of a literal tape inside such rows has links to the last letter only.** -/
theorem word_flat {K : ℕ → Pat} {L : ℕ → Pat} (hL : HdT L) (hU : 0 < U.length)
    (hK : ∀ p, p < d → D p = Product.placed L (K p) (slot U)) (al : Allowed (lower d w)) (hX : Pt X)
    (e : Emb (PointerCover.Stack.build U D d w) X) (v : (PointerCover.Stack.build U D d w)[0]? = some (Nr 3 4)) :
    ∀ (t s : Word) {o : Option ℕ}, w = s ++ t → Cur d s o → Fl d o (d+s.length) t
  | [], _, _, _, _ => trivial
  | p::t, s, o, hw, c => by
    have hD : ∀ p, p < d → 0 < (D p).length := by
      intro p q
      rw [hK p q,Product.placed,List.length_append]
      exact Nat.add_pos_left (List.getElem?_eq_some_iff.mp (hL _)).1 _
    have lw : s.length < w.length := by rw [hw]; simp
    have wp : w[s.length] = p := by simp [hw]
    have ws : ∀ k (h : k < s.length), w[k]'(by omega) = s[k] := by
      intro k h; simp [hw,List.getElem_append_left h]
    have nx : w = (s ++ [p]) ++ t := by simp [hw]
    have ih := fun o => word_flat hL hU hK al hX e v t (s ++ [p]) (o:=o) nx
    have ln : d + (s ++ [p]).length = d+s.length+1 := by simp; omega
    rw [ln] at ih
    by_cases q : p < d
    · refine .inl ⟨q,ih _ ⟨s.length,by simp,rfl,by simpa using q,fun k' h' l => ?_⟩⟩
      simp only [List.length_append,List.length_singleton] at h'
      omega
    have q := not_lt.mp q
    have lk : p-d < s.length := by
      have h := al s.length (by simpa [Words.lower] using lw)
      simp only [Words.lower,List.getElem_map,wp,Words.low,if_neg (not_lt.mpr q)] at h
      omega
    have r := row_link (D:=D) (d:=d) hU lw (by rw [wp]; exact q) (by rw [wp]; exact lk)
    rw [wp] at r
    obtain ⟨h1,h2⟩ := hX.emb e v r (by omega)
    rw [show U.length + W D d w (p-d) + 4 - 4 = U.length + W D d w (p-d) by omega] at h1 h2
    have lp : p-d < w.length := by omega
    -- the target is a letter
    have tl : w[p-d] < d := by
      by_contra z
      have z := not_lt.mp z
      have b := w_step hD lp
      have c1 : PointerCover.Stack.cost D d w[p-d] = 1 := by unfold PointerCover.Stack.cost; rw [if_neg (not_lt.mpr z)]
      rw [c1] at b
      have nxt : ∃ c, (PointerCover.Stack.build U D d w)[U.length + W D d w (p-d)]? = some (Nr c (U.length + W D d w (p-d) + 4)) := by
        have ll : w[p-d]-d < p-d := by
          have h := al (p-d) (by simpa [Words.lower] using lp)
          simp only [Words.lower,List.getElem_map,Words.low,if_neg (not_lt.mpr z)] at h
          omega
        refine ⟨U.length + W D d w (w[p-d]-d) + 4,?_⟩
        have g := row_link (D:=D) (d:=d) hU lp z ll
        rwa [Nat.add_comm 4 (U.length + W D d w (p-d))] at g
      obtain ⟨c0,nxt⟩ := nxt
      have k1 := h1 c0 nxt
      rw [show U.length + W D d w (p-d) + 4 - 3 = U.length + W D d w (p-d+1) by omega] at k1
      have lp1 : p-d+1 < w.length := by omega
      by_cases y : w[p-d+1] < d
      · rw [row_let hL hU lp1 y hK] at k1
        have := (kr_inj (Option.some.inj k1)).2.1
        omega
      · have y := not_lt.mp y
        have ll : w[p-d+1]-d < p-d+1 := by
          have h := al (p-d+1) (by simpa [Words.lower] using lp1)
          simp only [Words.lower,List.getElem_map,Words.low,if_neg (not_lt.mpr y)] at h
          omega
        rw [row_link (D:=D) (d:=d) hU lp1 y ll] at k1
        exact nr_kr _ _ _ _ _ (Option.some.inj k1)
    have tr := row_let hL hU lp tl hK
    have oe : o = some p := by
      cases o with
      | none => exact absurd (c (p-d) lk) (not_le.mpr (ws _ lk ▸ tl))
      | some m =>
        obtain ⟨k,hk,rfl,kl,ka⟩ := c
        rcases Nat.lt_trichotomy (p-d) k with z|z|z
        · exfalso
          have hk' : k < w.length := by omega
          have m1 := w_lt hD z hk'.le
          have m2 := w_lt hD hk lw.le
          exact h2 3 4 tr (U.length + W D d w k) (by omega) (by omega)
            (row_let hL hU hk' (by rw [ws k hk]; exact kl) hK)
        · congr 1; omega
        · exact absurd (ka _ lk z) (not_le.mpr (ws _ lk ▸ tl))
    refine .inr ⟨q,oe,ih _ ?_⟩
    subst oe
    obtain ⟨k,hk,km,kl,ka⟩ := c
    refine ⟨k,by simp; omega,km,by rw [List.getElem_append_left hk]; exact kl,fun k' h' l => ?_⟩
    by_cases z : k' < s.length
    · rw [List.getElem_append_left z]; exact ka k' z l
    · simp only [List.length_append,List.length_singleton] at h'
      have : k' = s.length := by omega
      subst this
      simpa using q

/-- A letter of the word stands inside the rows. -/
theorem letter_emb {K : ℕ → Pat} {L : ℕ → Pat} (hU : 0 < U.length) (h : k < w.length) (q : w[k] < d)
    (hL : HdT L) (hK : ∀ p, p < d → D p = Product.placed L (K p) (slot U)) : Emb (K w[k]) (PointerCover.Stack.build U D d w) := by
  obtain ⟨Z,e⟩ := build_at (U:=U) (D:=D) (d:=d) h
  have s := slot4 U
  have n := (List.getElem?_eq_some_iff.mp (hL (slot U))).1
  have m : Emb (K w[k]) (emit (slot U) D d (w.take k) w[k]) := by
    rw [emit,if_pos q,hK _ q,Product.placed,relabel_ju,Above.liftAt,List.map_append,List.map_map,mapRow_comp]
    refine ⟨slot U + width D d (w.take k),slot U - 4 + (L (slot U)).length + width D d (w.take k),by omega,by omega,?_⟩
    have f : sh (slot U) (width D d (w.take k)) ∘
        ju (3 + min (slot U - 3) (slot U - 4 + (L (slot U)).length)) (slot U - 4 + (L (slot U)).length) =
        ju (slot U + width D d (w.take k)) (slot U - 4 + (L (slot U)).length + width D d (w.take k)) := by
      funext x; simp only [Function.comp_apply,sh,ju]; split_ifs <;> omega
    rw [f]; exact suf_in _ _
  rw [e]
  exact (m.sub (pre_in _ _)).sub (suf_in _ _)

theorem front0 (T : ℕ → Pat) (p : Mixed) : (p.rows T)[0]? = some (Nr 3 4) := by
  obtain ⟨Z,h⟩ := factor_front T p
  rw [← h]; rfl

/-- **A literal tape inside rows with the property has finite exponents only.** -/
theorem lit_lo (hX : Pt X) (p : Mixed) : ∀ {T : ℕ → Pat} (n : ℕ), HdT T → p.legal → Emb (p.rows T) X →
    loB (p.toExpr n) = true := by
  induction p with
  | seed => intros; rfl
  | raise p ih => intro T n h l e; exact ih (n+1) h.large l e
  | move p q d kids w hp hq hk =>
    intro T n h l e
    obtain ⟨lp,lq,lk,al⟩ := l
    let P := p.rows T
    let Q := q.rows T
    let L := Diagram.baseStep T P Q
    let U := P ++ L (slot P)
    let K : ℕ → Pat := Diagram.fill [] fun i => (kids i).rows T
    let D : ℕ → Pat := fun i => Product.placed L (K i) (slot U)
    have hL : HdT L := h.base P Q
    have r : Mixed.rows T (.move p q d kids w) = PointerCover.Stack.build U D d w := by rw [Mixed.rows]; rfl
    have v := front0 T (.move p q d kids w)
    rw [r] at e v
    have hP : 0 < P.length := (List.getElem?_eq_some_iff.mp (front0 T p)).1
    have hU : 0 < U.length := by
      change 0 < (P ++ _).length
      rw [List.length_append]; exact Nat.add_pos_left hP _
    have eU : Emb U (PointerCover.Stack.build U D d w) := (Emb.refl U).sub (pre_in _ _)
    have a := hp n h lp (((Emb.refl P).sub (pre_in _ _)).trans (eU.trans e))
    have b := hq n h lq (((emb_placed (Product.atBlock P (slot P)) Q (slot P + (T (slot P)).length)).sub
      ((suf_in (T (slot P)) _).trans (suf_in P _))).trans (eU.trans e))
    have f := word_flat hL hU (fun _ _ => rfl) al hX e v w [] (o:=none) rfl fun k h => absurd h (Nat.not_lt_zero _)
    rw [Mixed.toExpr,loB,a,b]
    refine flat_lo _ f fun i hi m => ?_
    obtain ⟨k,hk',rfl⟩ := List.mem_iff_getElem.mp m
    have z := letter_emb (K:=K) hU hk' hi hL (D:=D) fun _ _ => rfl
    have z1 : K w[k] = (kids ⟨w[k],hi⟩).rows T := by
      change Diagram.fill _ _ _ = _
      rw [Diagram.fill,dif_pos hi]
    rw [z1] at z
    exact hk _ n h (lk _) (z.trans e)

/-- **All literal tapes inside a canonical tape have finite exponents only.** -/
theorem tapeD_lc (D : Desc) : LC (fun w => loB w = true) (tapeD D) := by
  intro V e w hw
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨l,ht⟩ := PointerCover.Stack.Mixed.Parse.decoded epsilon_jump.toSegment hp
  have ht : p.rows epsStep = V := List.append_cancel_left (as:=stem) ht
  subst ht
  exact lo_tidy _ (lit_lo (tapeD_pt D) p 0 hd_eps l e)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
