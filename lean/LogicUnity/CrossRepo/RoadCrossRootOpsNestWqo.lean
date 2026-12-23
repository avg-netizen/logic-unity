import LogicUnity.CrossRepo.RoadCrossRootOpsNestMap
import LogicUnity.CrossRepo.RnRespectingForestWQO
/-!
# CROSS-ROOT: maps with the gap condition are a well-quasi-order for bounded numbers

`Fr e l n a d ts`: the rows from `a` on, as long as they are at least `d` deep, read as a list of ordered trees with the numbers as labels. An embedding of these lists of trees with the gap condition (`GEmb`) gives a map of rows (`RMap`).
* **`rmap_wqo`**: in every sequence of row sequences with numbers below `K` an earlier one maps into a later one. The proof is Kruskal's theorem with the gap condition for finitely many labels (`gForest_wqo`); no order of the sequences is used.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
open RnRespectingForestWQO
variable {e l e' l' f : ℕ → ℕ} {n m k a b c d d' i j r x y z s N K : ℕ}

abbrev Tre (K : ℕ) := GTree K Empty
abbrev Em {K : ℕ} : Tre K → Tre K → Prop := GEmb Empty.elim

/-- The rows from `a` on, while they are at least `d` deep, as a list of trees. -/
inductive Fr {K : ℕ} (e l : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List (Tre K) → Prop
  | nil {a d : ℕ} : (n < a ∨ e a < d) → Fr e l n a d []
  | cons {a b d : ℕ} {u : Fin K} {cs ts : List (Tre K)} : a ≤ n → d ≤ e a → a < b → b ≤ n+1 → (∀ r, a < r → r < b → e a < e r) →
      (n < b ∨ e b ≤ e a) → (u : ℕ) = l a → Fr e l n (a+1) (e a+1) cs → Fr e l n b d ts → Fr e l n a d (.node u cs :: ts)

theorem next_row (a1 : a ≤ n) : ∃ b, a < b ∧ b ≤ n+1 ∧ (∀ r, a < r → r < b → e a < e r) ∧ (n < b ∨ e b ≤ e a) := by
  classical
  have ex : ∃ b, a < b ∧ (n < b ∨ e b ≤ e a) := ⟨n+1,by omega,.inl (by omega)⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,Nat.find_min' ex ⟨by omega,.inl (by omega)⟩,fun r u v => ?_,(Nat.find_spec ex).2⟩
  have := Nat.find_min ex v
  by_contra c; exact this ⟨u,.inr (by omega)⟩
theorem Fr.ex (B : ∀ i, 3 ≤ i → i ≤ n → l i < K) : ∀ k a d, n+1-a = k → 3 ≤ a → ∃ ts : List (Tre K), Fr e l n a d ts := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a d hk a3
    by_cases c : n < a ∨ e a < d
    · exact ⟨_,.nil c⟩
    obtain ⟨b,b1,b2,b3,b4⟩ := next_row (e:=e) (n:=n) (a:=a) (by omega)
    obtain ⟨cs,h1⟩ := ih (n+1-(a+1)) (by omega) (a+1) (e a+1) rfl (by omega)
    obtain ⟨ts,h2⟩ := ih (n+1-b) (by omega) b d rfl (by omega)
    exact ⟨_,.cons (u:=⟨l a,B a a3 (by omega)⟩) (by omega) (by omega) b1 b2 b3 b4 rfl h1 h2⟩

/-- The rows of a list of trees. -/
def Fo (e : ℕ → ℕ) (n a d i : ℕ) : Prop := a ≤ i ∧ i ≤ n ∧ ∀ r, a ≤ r → r ≤ i → d ≤ e r
/-- The rows of one tree. -/
def Su (e : ℕ → ℕ) (n a i : ℕ) : Prop := a ≤ i ∧ i ≤ n ∧ ∀ r, a < r → r ≤ i → e a < e r
/-- A map between parts of two sequences. `Tp` are the rows whose parent is outside, `b` is the first row of the second part. -/
structure PM (e l e' l' : ℕ → ℕ) (I J Tp : ℕ → Prop) (b : ℕ) (f : ℕ → ℕ) : Prop where
  into : ∀ i, I i → J (f i)
  mono : ∀ i j, I i → I j → i < j → f i < f j
  num : ∀ i, I i → l' (f i) = l i
  anc : ∀ z i, I z → I i → Par e z i → Up e' (f z) (f i)
  gap : ∀ z i, I z → I i → Par e z i → ∀ r, f z < r → Up e' r (f i) → l i ≤ l' r
  top : ∀ i, I i → Tp i → ∀ r, b ≤ r → Up e' r (f i) → l i ≤ l' r

theorem Su.sub (H : Su e n b x) (H' : Su e n x i) : Su e n b i := ⟨H.1.trans H'.1,H'.2.1,fun r u v => by
  rcases Nat.lt_or_ge x r with w|w
  · have := H'.2.2 r w v
    rcases H.1.eq_or_lt with rfl|q
    · exact this
    · have := H.2.2 x q le_rfl; omega
  · exact H.2.2 r u w⟩
theorem Fr.mem {cs : List (Tre K)} {t : Tre K} (H : Fr e l n a d cs) (h : t ∈ cs) : ∃ x u ds, t = .node u ds ∧ (u : ℕ) = l x ∧ Fo e n a d x ∧ Fr e l n (x+1) (e x+1) ds ∧
    ∀ r, a ≤ r → ¬ Up e r x := by
  induction H with
  | nil => cases h
  | @cons a b d u cs ts h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨a,u,cs,rfl,h7,⟨le_rfl,h1,fun r u v => by rw [show r = a by omega]; exact h2⟩,h8,fun r u v => by have := v.1; omega⟩
    · obtain ⟨x,u',ds,e1,e2,e3,e4,e5⟩ := ih h
      refine ⟨x,u',ds,e1,e2,⟨by have := e3.1; omega,e3.2.1,fun r u v => ?_⟩,e4,fun r u v => ?_⟩
      · rcases Nat.lt_or_ge r b with w|w
        · rcases u.eq_or_lt with rfl|u
          · exact h2
          · have := h5 r u w; omega
        · exact e3.2.2 r w v
      · rcases Nat.lt_or_ge r b with w|w
        · have q := v.2 b w e3.1
          have := e3.1; have := e3.2.1
          rcases u.eq_or_lt with rfl|u
          · omega
          · have := h5 r u w; omega
        · exact e5 r w v

theorem Fo.of_su (h : Su e n a i) (ne : a < i) : Fo e n (a+1) (e a+1) i := ⟨ne,h.2.1,fun r u v => h.2.2 r (by omega) v⟩
theorem Su.of_fo (h : Fo e n (a+1) (e a+1) i) : Su e n a i := ⟨by have := h.1; omega,h.2.1,fun r u v => h.2.2 r (by omega) v⟩

theorem Fo.tail (h2 : d ≤ e a) (h3 : a < b) (h5 : ∀ r, a < r → r < b → e a < e r) (h : Fo e n b d x) : Fo e n a d x :=
  ⟨by have := h.1; omega,h.2.1,fun r u v => by
    rcases Nat.lt_or_ge r b with w|w
    · rcases u.eq_or_lt with rfl|u
      · exact h2
      · have := h5 r u w; omega
    · exact h.2.2 r w v⟩
/-- No row before the next tree is above a row of the later trees. -/
theorem no_up (h5 : ∀ r, a < r → r < b → e a < e r) (h6 : n < b ∨ e b ≤ e a) (h : b ≤ x) (hx : x ≤ n) (u : a ≤ r) (v : r < b) : ¬ Up e r x := fun w => by
  have := w.2 b v h
  rcases u.eq_or_lt with rfl|u
  · omega
  · have := h5 r u v; omega

/-- **Trees to rows.** -/
theorem trees_map (g1 : ∀ i, 3 ≤ i → i+1 ≤ n → e (i+1) ≤ e i+1) : ∀ N,
    (∀ a b (u v : Fin K) cs ds, n+1-a+(m+1-b) ≤ N → 3 ≤ a → a ≤ n → b ≤ m → (u : ℕ) = l a → (v : ℕ) = l' b → Fr e l n (a+1) (e a+1) cs → Fr e' l' m (b+1) (e' b+1) ds →
      Em (.node u cs) (.node v ds) → ∃ f, PM e l e' l' (Su e n a) (Su e' m b) (· = a) b f) ∧
    (∀ a b d d' ts ss, n+1-a+(m+1-b) ≤ N → 3 ≤ a → Fr e l n a d ts → Fr e' l' m b d' ss → (a ≤ n → e a ≤ d) → List.SublistForall₂ (Em (K:=K)) ts ss →
      ∃ f, PM e l e' l' (Fo e n a d) (Fo e' m b d') (fun i => e i = d) b f) := by
  have emp : ∀ {a b d d'}, (n < a ∨ e a < d) → PM e l e' l' (Fo e n a d) (Fo e' m b d') (fun i => e i = d) b id := fun {a b d d'} h => by
    have no : ∀ i, ¬ Fo e n a d i := fun i q => by have := q.1; have := q.2.1; have := q.2.2 a le_rfl q.1; omega
    exact ⟨fun i q => (no i q).elim,fun i _ q => (no i q).elim,fun i q => (no i q).elim,fun i _ q => (no i q).elim,fun i _ q => (no i q).elim,fun i q => (no i q).elim⟩
  intro N
  induction N with
  | zero =>
    exact ⟨fun a b u v cs ds h _ h1 => by omega,fun a b d d' ts ss h _ h1 h2 _ _ => ⟨id,emp (.inl (by omega))⟩⟩
  | succ N ih =>
    have T : ∀ a b (u v : Fin K) cs ds, n+1-a+(m+1-b) ≤ N+1 → 3 ≤ a → a ≤ n → b ≤ m → (u : ℕ) = l a → (v : ℕ) = l' b → Fr e l n (a+1) (e a+1) cs → Fr e' l' m (b+1) (e' b+1) ds →
        Em (.node u cs) (.node v ds) → ∃ f, PM e l e' l' (Su e n a) (Su e' m b) (· = a) b f := by
      intro a b u v cs ds h a3 an bm hu hv Fa Fb G
      cases G with
      | @diveNode _ _ _ _ c g mm G =>
        obtain ⟨x,w,es,rfl,hw,X,Fx,nu⟩ := Fb.mem mm
        have x1 := X.1; have x2 := X.2.1
        obtain ⟨f,M⟩ := ih.1 a x u w cs es (by omega) a3 an x2 hu hw Fa Fx G
        have sx : Su e' m b x := .of_fo X
        refine ⟨f,fun i q => sx.sub (M.into i q),M.mono,M.num,M.anc,M.gap,?_⟩
        rintro i q rfl r br U
        rcases Nat.lt_or_ge r x with w1|w1
        · rcases br.eq_or_lt with rfl|br
          · have : (u : ℕ) ≤ v := g
            omega
          · exact (nu r br ⟨w1,fun r' a1 a2 => U.2 r' a1 (a2.trans (M.into i q).1)⟩).elim
        · exact M.top i q rfl r w1 U
      | matchNode G =>
        obtain ⟨f,M⟩ := ih.2 (a+1) (b+1) _ _ cs ds (by omega) (by omega) Fa Fb (fun q => g1 a a3 q) G
        have sp : ∀ i, Su e n a i → i = a ∨ a < i ∧ Fo e n (a+1) (e a+1) i := fun i q => by
          rcases q.1.eq_or_lt with c|c
          · exact .inl c.symm
          · exact .inr ⟨c,.of_su q c⟩
        obtain ⟨F,fa,fn⟩ : ∃ F : ℕ → ℕ, F a = b ∧ ∀ i, a < i → F i = f i := ⟨fun i => if i = a then b else f i,if_pos rfl,fun i q => if_neg (by omega)⟩
        refine ⟨F,fun i q => ?_,fun i j q q' ij => ?_,fun i q => ?_,fun z i q q' P => ?_,fun z i q q' P r r1 U => ?_,fun i q e1 r r1 U => ?_⟩
        · rcases sp i q with rfl|⟨c,q⟩
          · rw [fa]; exact ⟨le_rfl,bm,fun r _ _ => by omega⟩
          · rw [fn i c]; exact .of_fo (M.into i q)
        · have := q.1
          rcases sp j q' with rfl|⟨c',q'⟩
          · omega
          rw [fn j c']
          rcases sp i q with rfl|⟨c,q⟩
          · rw [fa]; exact (M.into j q').1
          · rw [fn i c]; exact M.mono i j q q' ij
        · rcases sp i q with rfl|⟨c,q⟩
          · rw [fa]; omega
          · rw [fn i c]; exact M.num i q
        · have := q.1; have := P.1
          rcases sp i q' with rfl|⟨c',q'⟩
          · omega
          rw [fn i c']
          rcases sp z q with rfl|⟨c,q⟩
          · rw [fa]
            have B := M.into i q'
            exact ⟨B.1,fun r u v => B.2.2 r u v⟩
          · rw [fn z c]; exact M.anc z i q q' P
        · have := q.1; have := P.1
          rcases sp i q' with rfl|⟨c',q'⟩
          · omega
          rw [fn i c'] at U
          rcases sp z q with rfl|⟨c,q⟩
          · rw [fa] at r1
            exact M.top i q' P.2.1 r r1 U
          · rw [fn z c] at r1; exact M.gap z i q q' P r r1 U
        · subst e1; rw [fa] at U; have := U.1; omega
    refine ⟨T,?_⟩
    intro a b d d' ts ss h a3 Fa Fb ad G
    cases G with
    | nil =>
      cases Fa with
      | nil c => exact ⟨id,emp c⟩
    | cons_right G =>
      cases Fb with
      | @cons _ b2 _ v ds ss k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
        obtain ⟨f,M⟩ := ih.2 a b2 d d' _ _ (by omega) a3 Fa k9 ad G
        refine ⟨f,fun i q => (M.into i q).tail k2 k3 k5,M.mono,M.num,M.anc,M.gap,fun i q e1 r r1 U => ?_⟩
        rcases Nat.lt_or_ge r b2 with w|w
        · exact (no_up k5 k6 (M.into i q).1 (M.into i q).2.1 r1 w U).elim
        · exact M.top i q e1 r w U
    | cons G G' =>
      cases Fb with
      | @cons _ b2 _ v ds ss k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
      cases Fa with
      | @cons _ a2 _ u cs ts h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        have ed := ad h1
        obtain ⟨f1,M1⟩ := T a b u v cs ds h a3 h1 k1 h7 k7 h8 k8 G
        obtain ⟨f2,M2⟩ := ih.2 a2 b2 d d' _ _ (by omega) (by omega) h9 k9 (fun q => by rcases h6 with h6|h6 <;> omega) G'
        have p1 : ∀ i, Fo e n a d i → i < a2 → Su e n a i := fun i q c => ⟨q.1,q.2.1,fun r u v => h5 r u (by omega)⟩
        have p2 : ∀ i, Fo e n a d i → a2 ≤ i → Fo e n a2 d i := fun i q c => ⟨c,q.2.1,fun r u v => q.2.2 r (by omega) v⟩
        have q1 : ∀ x, Su e' m b x → x < b2 := fun x q => by
          by_contra c
          have := q.2.1
          rcases k6 with k6|k6
          · omega
          · have := q.2.2 b2 k3 (by omega); omega
        have r1 : ∀ x, Su e' m b x → Fo e' m b d' x := fun x q => ⟨q.1,q.2.1,fun r u v => by
          rcases u.eq_or_lt with rfl|u
          · exact k2
          · have := q.2.2 r u v; omega⟩
        obtain ⟨F,fa,fn⟩ : ∃ F : ℕ → ℕ, (∀ i, i < a2 → F i = f1 i) ∧ ∀ i, a2 ≤ i → F i = f2 i :=
          ⟨fun i => if i < a2 then f1 i else f2 i,fun i q => if_pos q,fun i q => if_neg (by omega)⟩
        have no : ∀ z i, Fo e n a d z → Fo e n a d i → Par e z i → z < a2 → a2 ≤ i → False := fun z i qz qi P c c' => by
          have := P.2.2 a2 c c'; have := qi.2.1
          rcases qz.1.eq_or_lt with rfl|w
          · omega
          · have := h5 z w c; omega
        refine ⟨F,fun i q => ?_,fun i j q q' ij => ?_,fun i q => ?_,fun z i q q' P => ?_,fun z i q q' P r r1 U => ?_,fun i q e1 r r1 U => ?_⟩
        · rcases Nat.lt_or_ge i a2 with c|c
          · rw [fa i c]; exact r1 _ (M1.into i (p1 i q c))
          · rw [fn i c]; exact (M2.into i (p2 i q c)).tail k2 k3 k5
        · rcases Nat.lt_or_ge i a2 with c|c <;> rcases Nat.lt_or_ge j a2 with c'|c'
          · rw [fa i c,fa j c']; exact M1.mono i j (p1 i q c) (p1 j q' c') ij
          · rw [fa i c,fn j c']; exact (q1 _ (M1.into i (p1 i q c))).trans_le (M2.into j (p2 j q' c')).1
          · omega
          · rw [fn i c,fn j c']; exact M2.mono i j (p2 i q c) (p2 j q' c') ij
        · rcases Nat.lt_or_ge i a2 with c|c
          · rw [fa i c]; exact M1.num i (p1 i q c)
          · rw [fn i c]; exact M2.num i (p2 i q c)
        · have := P.1
          rcases Nat.lt_or_ge i a2 with c|c
          · rw [fa i c,fa z (by omega)]; exact M1.anc z i (p1 z q (by omega)) (p1 i q' c) P
          · rcases Nat.lt_or_ge z a2 with c'|c'
            · exact (no z i q q' P c' c).elim
            · rw [fn i c,fn z c']; exact M2.anc z i (p2 z q c') (p2 i q' c) P
        · have := P.1
          rcases Nat.lt_or_ge i a2 with c|c
          · rw [fa z (by omega)] at r1; rw [fa i c] at U
            exact M1.gap z i (p1 z q (by omega)) (p1 i q' c) P r r1 U
          · rcases Nat.lt_or_ge z a2 with c'|c'
            · exact (no z i q q' P c' c).elim
            · rw [fn z c'] at r1; rw [fn i c] at U
              exact M2.gap z i (p2 z q c') (p2 i q' c) P r r1 U
        · rcases Nat.lt_or_ge i a2 with c|c
          · rw [fa i c] at U
            refine M1.top i (p1 i q c) ?_ r r1 U
            by_contra w
            have := q.1
            have := h5 i (by omega) c; omega
          · rw [fn i c] at U
            have B := M2.into i (p2 i q c)
            rcases Nat.lt_or_ge r b2 with w|w
            · exact (no_up k5 k6 B.1 B.2.1 r1 w U).elim
            · exact M2.top i (p2 i q c) e1 r w U

/-- **Kruskal's theorem for rows.** In every sequence of row sequences with numbers below `K` an earlier one maps into a later one. -/
theorem rmap_wqo (e l : ℕ → ℕ → ℕ) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) (B : ∀ i r, 3 ≤ r → r ≤ n i → l i r < K) :
    ∃ i j f, i < j ∧ RMap (e i) (l i) (n i) (e j) (l j) (n j) f ∧ 2 ≤ n j ∨ ∃ i, n i < 2 := by
  by_cases sm : ∃ i, n i < 2
  · exact ⟨0,0,id,.inr sm⟩
  have two : ∀ i, 2 ≤ n i := fun i => by by_contra c; exact sm ⟨i,by omega⟩
  choose ts hts using fun i => Fr.ex (B i) _ 3 (e i 2+1) rfl le_rfl
  obtain ⟨i,j,ij,H⟩ := gForest_wqo K ts
  obtain ⟨f,M⟩ := (trees_map (K:=K) (fun r a b => (G i).one r (by omega) b) _).2 3 3 _ _ _ _ le_rfl le_rfl (hts i) (hts j) (fun q => (G i).one 2 le_rfl q) H
  have I : ∀ r, 3 ≤ r → r ≤ n i → Fo (e i) (n i) 3 (e i 2+1) r := fun r a b => ⟨a,b,fun r' u v => (G i).root r' u (by omega)⟩
  obtain ⟨F,f2,fn⟩ : ∃ F : ℕ → ℕ, F 2 = 2 ∧ ∀ r, 3 ≤ r → F r = f r := ⟨fun r => if r = 2 then 2 else f r,if_pos rfl,fun r q => if_neg (by omega)⟩
  refine ⟨i,j,F,.inl ⟨ij,⟨f2,fun r s a b c => ?_,fun r a b => ?_,fun r a b => ?_,fun z r a b P => ?_,fun z r a b P x x1 U => ?_⟩,two j⟩⟩
  · rw [fn s (by omega)]
    rcases a.eq_or_lt with rfl|a
    · rw [f2]; exact (M.into s (I s (by omega) c)).1
    · rw [fn r a]; exact M.mono r s (I r a (by omega)) (I s (by omega) c) b
  · rcases a.eq_or_lt with rfl|a
    · rw [f2]; exact two j
    · rw [fn r a]; exact (M.into r (I r a b)).2.1
  · rw [fn r a]; exact M.num r (I r a b)
  · have := P.1
    rw [fn r (by omega)]
    have Q := M.into r (I r (by omega) b)
    rcases a.eq_or_lt with rfl|a
    · rw [f2]; exact ⟨Q.1,fun x u v => (G j).root x u (v.trans Q.2.1)⟩
    · rw [fn z a]; exact M.anc z r (I z a (by omega)) (I r (by omega) b) P
  · have := P.1
    rw [fn r (by omega)] at U
    rcases a.eq_or_lt with rfl|a
    · rw [f2] at x1; exact M.top r (I r (by omega) b) P.2.1 x x1 U
    · rw [fn z a] at x1; exact M.gap z r (I z a (by omega)) (I r (by omega) b) P x x1 U
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest.rmap_wqo
