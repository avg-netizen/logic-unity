import LogicUnity.CrossRepo.RoadFootTermMap

/-!
# A normal term, read as a word, has itself as its term

`fo t`: the term as a forest of the copying system, `D_k a` = a point of kind `k` (jump `k + 1`) with contents `a`. `self`: if `D_j t` is normal in Buchholz's
sense, then the value of `fo t` on level `j` (`RoadFootRowAll.v`) is taken back to `t` by `ph j`.
-/

namespace LogicUnity.CrossRepo.RoadFootTermSelf
open RoadFootRowOrder (T Ch ch ch_lt Mem nil_le nil_lt not_lt_nil sz add put later later_fst add_nil add_lt add_ge mem_add cn lt_add nil_lt)
open RoadFootRowOrder.T RoadFootTermMap
open RoadFootRowAll (Gp Nd N Nc n_part nd_mem v s m e good nm v_pt s_pt e_le e_gt m_lt m_eq m_gt nd_add)
open RoadFootReachMono (F)

/-! ## The values have bounded kinds -/
theorem kr_iff : ∀ {R}, Kr R ↔ ∀ k X, Mem (ch k X) R → Kc k X
  | nil => ⟨fun _ _ _ h => h.elim, fun _ => trivial⟩
  | cons k X R => ⟨fun h _ _ m => kr_mem h m, fun h => ⟨h k X (.inl rfl), kr_iff.2 fun k X m => h k X (.inr m)⟩⟩
theorem kc_nil (j) : Kc j nil := ⟨fun _ _ h => h.elim, trivial⟩
theorem kc_iff {j X} : Kc j X ↔ ∀ k Z, Mem (ch k Z) X → k ≤ j + 1 ∧ Kc k Z :=
  ⟨fun h k Z m => ⟨h.1 k Z m, kr_mem h.2 m⟩, fun h => ⟨fun k Z m => (h k Z m).1, kr_iff.2 fun k Z m => (h k Z m).2⟩⟩
theorem kc_add {j V k Z} (h : Kc j V) (hk : k ≤ j + 1) (hZ : Kc k Z) : Kc j (add V (ch k Z)) := kc_iff.2 fun k' Z' m => by
  rcases mem_add m with m | m
  · exact kc_iff.1 h k' Z' m
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ toLex_inj.1 m; exact ⟨hk, hZ⟩
theorem kc_put {j V k Z} {a : T × Bool} (h : Kc j V) (hk : k ≤ j + 1) (hZ : Kc k Z) (ha : Kc j a.1) : Kc j (put V (ch k Z) a) := by
  unfold put; split_ifs
  exacts [kc_add h hk hZ, ha, kc_add ha hk hZ]
theorem kc_vs (X : F) : (∀ j, Kc j (v j X)) ∧ ∀ j, Kc j (s j X).1 := by
  induction X with
  | nil => exact ⟨kc_nil, kc_nil⟩
  | pt S k X i1 i2 =>
    have hm : ∀ j, Kc j (m j k X).1 := fun j => by
      rcases lt_trichotomy k j with q | rfl | q
      · rw [m_lt q]; exact kc_nil j
      · rw [m_eq]; exact i2.1 k
      · rw [m_gt q]; exact i2.2 j
    refine ⟨RoadFootRowAll.lev k (fun j q => ?_) (fun j q ih => ?_), fun j => ?_⟩
    · rw [v_pt, e_le q]; exact kc_put (i1.1 j) q (i2.1 k) (hm j)
    · rw [v_pt, e_gt q]; exact kc_put (i1.1 j) le_rfl ih (hm j)
    · rw [s_pt, later_fst]
      rcases max_choice (s j S).1 (m j k X).1 with q | q <;> rw [q]
      exacts [i1.2 j, hm j]
theorem c_v (j X) : C j (v j X) := ⟨(good X).n j, (kc_vs X).1 j⟩
theorem c_m (j k X) : C j (m j k X).1 := ⟨nm (good X) j k, by
  rcases lt_trichotomy k j with q | rfl | q
  · rw [m_lt q]; exact kc_nil j
  · rw [m_eq]; exact (kc_vs X).1 k
  · rw [m_gt q]; exact (kc_vs X).2 j⟩

/-! ## Rows by their last child -/
abbrev one (k : ℕ) (Z : T) : T := cons k Z nil
theorem snoc : ∀ t : T, t = nil ∨ ∃ P k Z, t = ap P (one k Z)
  | nil => .inl rfl
  | cons k X R => .inr <| by
    rcases snoc R with rfl | ⟨P, k', Z, rfl⟩
    exacts [⟨nil, k, X, rfl⟩, ⟨cons k X P, k', Z, rfl⟩]
theorem ap_one_ne (P k Z) : ap P (one k Z) ≠ nil := by cases P <;> exact fun h => T.noConfusion h
theorem fa_snoc {k Z} : ∀ {P}, Fa (ap P (one k Z)) → Fa P ∧ ∀ k' X, Mem (ch k' X) P → k < k' ∨ k = k' ∧ Z ≤ X
  | nil, _ => ⟨trivial, fun _ _ h => h.elim⟩
  | cons a X R, h => by
    obtain ⟨h1, h2⟩ := fa_snoc h.2
    refine ⟨⟨fun k' X' m => h.1 k' X' (mem_ap.2 (.inl m)), h1⟩, fun k' X' m => ?_⟩
    rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
    · exact h.1 k Z (mem_ap.2 (.inr (.inl rfl)))
    · exact h2 k' X' m
theorem ka_of {i} : ∀ {t}, (∀ k X, Mem (ch k X) t → i ≤ k) → Ka i t
  | nil, _ => trivial
  | cons k X R, h => ⟨h k X (.inl rfl), ka_of fun k X m => h k X (.inr m)⟩
theorem big_ka {i t} (h : Ka i t) : big i t = t := by
  have := big_eq (B := nil) h trivial
  rwa [ap_nil] at this
/-- A beginning of a normal term is normal. -/
theorem b_pre {j P Q} (h : B j (ap P Q)) : B j P := by
  refine ⟨?_, fun y g => ?_⟩
  · have : ∀ {P}, Nb (ap P Q) → Nb P := fun {P} => by
      induction P with
      | nil => exact fun _ => trivial
      | cons k X R _ ih => exact fun h => ⟨h.1, fun k' X' m => h.2.1 k' X' (mem_ap.2 (.inl m)), ih h.2.2⟩
    exact this h.1
  · by_contra c
    obtain ⟨l', rfl, _⟩ := between (not_lt.1 c) (h.2 y (gb_ap.2 (.inl g)))
    exact lt_irrefl _ (gb_sz (gb_ap.2 (.inl g) : Gb j _ (ap _ l')))
theorem b_up {j t} (h : B j t) : B (j + 1) t := ⟨h.1, fun y g => h.2 y (gb_down (by omega) g)⟩
theorem add_ap {k Z} : ∀ {P}, (∀ k' X, Mem (ch k' X) P → k < k' ∨ k = k' ∧ Z ≤ X) → add P (ch k Z) = ap P (one k Z)
  | nil, _ => rfl
  | cons a X R, h => by
    have : ch k Z ≤ ch a X := le_ch.2 (h a X (.inl rfl))
    change add (cn (ch a X) R) _ = _
    rw [add_ge R this, add_ap fun k' X m => h k' X (.inr m)]; rfl

/-! ## Adding a child, on both sides -/
theorem mp_add {k z} (hz : C k z) : ∀ {V}, Nd V → Kr V → mp (add V (ch k z)) = add (mp V) (ch k (ph k z))
  | nil, _, _ => rfl
  | cons a X R, h, h' => by
    have q : ch a X < ch k z ↔ ch a (ph a X) < ch k (ph k z) := by
      rw [ch_lt, ch_lt]
      refine or_congr Iff.rfl (and_congr_right fun e => ?_)
      subst e
      exact (ph_iff' h.1.1 h'.1 hz.1.1 hz.2).symm
    change mp (add (cn (ch a X) R) _) = add (cn (ch a (ph a X)) (mp R)) _
    by_cases c : ch a X < ch k z
    · rw [add_lt R c, add_lt _ (q.1 c)]; rfl
    · rw [add_ge R (not_lt.1 c), add_ge _ (not_lt.1 fun d => c (q.2 d)), ← mp_add hz h.2.2 h'.2]; rfl
theorem ap_assoc {b c} : ∀ {a}, ap (ap a b) c = ap a (ap b c)
  | nil => rfl
  | cons _ _ R => by simp only [ap, ap_assoc (a := R)]
theorem fx_ap {j x E} (h : x ≠ nil) : fx j (ap x E) = ap (fx j x) E := by
  cases x with
  | nil => exact absurd rfl h
  | cons a z R =>
    change fx j (cons a z (ap R E)) = _
    by_cases e : a = j + 1
    · subst e
      by_cases b : z ≠ nil ∧ big (j + 2) z = z
      · rw [fx_full b.1 b.2, fx_full b.1 b.2, ap_assoc]
      · rw [fx_keep b, fx_keep b, ap_assoc]; rfl
    · rw [fx_ne e, fx_ne e]; rfl
theorem kh_lt_one {j l Z} (h : l < one (j + 1) Z) : Kh (j + 2) l := by
  cases l with
  | nil => trivial
  | cons k _ _ => change k < j + 2; rcases cons_lt.1 h with s | s <;> omega
theorem fx_one {j Z} (h : ¬ (Z ≠ nil ∧ big (j + 2) Z = Z)) (h' : big (j + 2) Z = nil) : fx j (one (j + 1) Z) = one (j + 1) Z := by
  rw [fx_keep h, h']; rfl
/-- One more child of kind at most `j + 1`. -/
theorem fx_snoc {j x k Z} (hx : Nb x) (hP : B j (ap (fx j x) (one k Z))) (hk : k ≤ j + 1) :
    fx j (add x (ch k Z)) = ap (fx j x) (one k Z) := by
  have ge := (fa_snoc (nb_fa hP.1)).2
  have hZ : k = j + 1 → Z < ap (fx j x) (one k Z) := fun e => hP.2 Z (gb_ap.2 (.inr (.inl ⟨by omega, .inl rfl⟩)))
  cases x with
  | nil =>
    change fx j (one k Z) = one k Z
    by_cases e : k = j + 1
    · subst e
      have hb : big (j + 2) Z = nil := by
        have a := kh_lt_one (hZ rfl)
        cases Z with
        | nil => rfl
        | cons k' _ _ => exact if_neg (not_le.2 a)
      exact fx_one (fun c => c.1 (c.2 ▸ hb)) hb
    · exact fx_ne e
  | cons a z R =>
    rcases lt_or_ge (ch a z) (ch k Z) with c | c
    · have lost : ¬ Mem (ch a z) (fx j (cons a z R)) := fun m => not_le.2 c (le_ch.2 (ge a z m))
      by_cases e : a = j + 1
      · subst e
        by_cases b : z ≠ nil ∧ big (j + 2) z = z
        · rw [fx_full b.1 b.2] at ge hZ hP ⊢
          rcases ch_lt.1 c with c' | ⟨rfl, l⟩
          · omega
          have hR : R = nil := by
            cases R with
            | nil => rfl
            | cons k' X R' =>
              exfalso
              have h1 := ge k' X (mem_ap.2 (.inr (.inl rfl)))
              rcases hx.2.1 k' X (.inl rfl) with h2 | ⟨rfl, h2⟩
              · omega
              · rcases h1 with h1 | ⟨_, h1⟩
                · omega
                · exact absurd (h1.trans h2) (not_le.2 l)
          subst hR
          rw [ap_nil] at hZ ⊢
          change fx j (add (cn (ch (j + 1) z) nil) _) = _
          rw [add_lt nil c]
          change fx j (one (j + 1) Z) = _
          obtain ⟨l', e, g⟩ := between l.le (hZ rfl)
          have hb : big (j + 2) Z = z := by rw [e]; exact big_eq (b.2 ▸ ka_big _ _) (kh_lt_one g)
          rw [fx_keep (fun c => l.ne' (c.2.symm.trans hb)), hb]
        · exact absurd (by rw [fx_keep b]; exact mem_ap.2 (.inr (.inl rfl))) lost
      · exact absurd (by rw [fx_ne e]; exact .inl rfl) lost
    · rw [← fx_ap (fun h => T.noConfusion h), add_ap]
      intro k' X m0
      rcases mem_cons'.1 m0 with ⟨rfl, rfl⟩ | m
      · exact le_ch.1 c
      · clear m0
        refine ge k' X ?_
        by_cases e : a = j + 1
        · subst e
          by_cases b : z ≠ nil ∧ big (j + 2) z = z
          · rw [fx_full b.1 b.2]; exact mem_ap.2 (.inr m)
          · rw [fx_keep b]; exact mem_ap.2 (.inr (.inr m))
        · rw [fx_ne e]; exact .inr m
/-- One more child of greater kind: the whole row, closed one level higher. -/
theorem fx_close {j x P} (hP : Ka (j + 2) P) (h0 : P ≠ nil) (kx : Kl j x) (h : fx j x < P) : fx j (add x (ch (j + 1) P)) = P := by
  have : add x (ch (j + 1) P) = one (j + 1) P := by
    cases x with
    | nil => rfl
    | cons a z R =>
      refine add_lt (f := ch a z) R (ch_lt.2 ?_)
      have := kx a z (.inl rfl)
      by_cases e : a = j + 1
      · subst e
        refine .inr ⟨rfl, ?_⟩
        by_cases b : z ≠ nil ∧ big (j + 2) z = z
        · rw [fx_full b.1 b.2] at h; exact (le_ap _ _).trans_lt h
        · rw [fx_keep b] at h
          by_contra c
          rcases (not_lt.1 c).eq_or_lt with c | c
          · subst c; exact b ⟨h0, big_ka hP⟩
          · have := big_mono (i := j + 2) c
            rw [big_ka hP] at this
            exact lt_irrefl _ (this.trans_lt ((le_ap _ _).trans_lt h))
      · exact .inl (by omega)
  rw [this, fx_full h0 (big_ka hP), ap_nil]
theorem put_eq {j V e} {a : T × Bool} {t : T} (hV : Nd V) (he : Nc e) (hK : Kc j (add V e)) (ha : C j a.1) (h : ph j (add V e) = t)
    (g : a.1 = nil ∨ ph j a.1 < t) : put V e a = add V e := by
  refine if_pos ?_
  rcases g with g | g
  · rw [g]; exact (nil_le V).trans_lt (lt_add V e)
  · rw [← h] at g; exact (ph_iff' ha.1.1 ha.2 (nd_add hV he) hK).1 g

/-! ## The forest of a term -/
def fo : T → F → F | nil => id | cons k X R => fun S => fo R (F.pt S k (fo X F.nil))
theorem fo_ap {B} : ∀ {A S}, fo (ap A B) S = fo B (fo A S)
  | nil, _ => rfl
  | cons _ _ R, _ => fo_ap (A := R)
theorem sz_ap (A B) : sz (ap A B) = sz A + sz B := by
  induction A with
  | nil => simp [ap, sz]
  | cons _ _ _ _ i => simp only [ap, sz, i]; omega
/-- What is seen in the forest of `t` is seen in `t`. -/
def See (i : ℕ) (x t : T) : Prop := x = nil ∨ Gp i (ph i x) t
/-- **The value of a normal term, read as a word, belongs to this term.** -/
theorem self : ∀ n j t, sz t ≤ n → B j t → ph j (v j (fo t F.nil)) = t ∧ ∀ i ≤ j, See i (s i (fo t F.nil)).1 t := by
  intro n
  induction n with
  | zero =>
    intro j t h _
    cases t with
    | nil => exact ⟨rfl, fun _ _ => .inl rfl⟩
    | cons _ _ _ => simp [sz] at h
  | succ n ih =>
    intro j t h ht
    rcases snoc t with rfl | ⟨P, k, Z, rfl⟩
    · exact ⟨rfl, fun _ _ => .inl rfl⟩
    have hs : sz P ≤ n ∧ sz Z ≤ n := by rw [sz_ap] at h; simp only [sz] at h; omega
    have hZ : B k Z := nb_mem ht.1 (mem_ap.2 (.inr (.inl rfl)))
    obtain ⟨z1, z2⟩ := ih k Z hs.2 hZ
    have e : fo (ap P (one k Z)) F.nil = F.pt (fo P F.nil) k (fo Z F.nil) := by rw [fo_ap]; rfl
    rw [e]
    have hm : ∀ i, See i (m i k (fo Z F.nil)).1 (ap P (one k Z)) := fun i => by
      rcases lt_trichotomy k i with q | rfl | q
      · rw [m_lt q]; exact .inl rfl
      · rw [m_eq]; refine .inr (gp_ap.2 (.inr (.inl (.inl ⟨rfl, ?_⟩)))); exact z1
      · rw [m_gt q]; exact (z2 i q.le).imp id fun g => gp_ap.2 (.inr (.inl (.inr ⟨q, g⟩)))
    constructor
    · have low : ∀ i, k ≤ i + 1 → B i (ap P (one k Z)) → ph i (v i (F.pt (fo P F.nil) k (fo Z F.nil))) = ap P (one k Z) := by
        intro i q hi
        have p := (ih i P hs.1 (b_pre hi)).1
        have cV := c_v i (fo P F.nil)
        have cZ := c_v k (fo Z F.nil)
        have E : ph i (add (v i (fo P F.nil)) (ch k (v k (fo Z F.nil)))) = ap P (one k Z) := by
          unfold ph at p ⊢
          rw [mp_add cZ cV.1.1 cV.2.2, z1, fx_snoc ?_ ?_ q, p]
          · exact nb_iff.2 ⟨falling cV.1.1 cV.2.2, fun k y m => by
              obtain ⟨Y, a, rfl⟩ := mem_mp.1 m
              exact ph_b _ k Y le_rfl ⟨nd_mem cV.1.1 a, kr_mem cV.2.2 a⟩⟩
          · rw [p]; exact hi
        rw [v_pt, e_le q, put_eq (e := ch k (v k (fo Z F.nil))) cV.1.1 cZ.1 (kc_add cV.2 q cZ.2) (c_m i k _) E ((hm i).imp id fun g => hi.2 _ (gp_gb le_rfl g)), E]
      have all : ∀ i, B i (ap P (one k Z)) → ph i (v i (F.pt (fo P F.nil) k (fo Z F.nil))) = ap P (one k Z) := by
        refine RoadFootRowAll.lev k low fun i q H hi => ?_
        have H := H (b_up hi)
        have p := (ih i P hs.1 (b_pre hi)).1
        have cV := c_v i (fo P F.nil)
        have cW := c_v (i + 1) (F.pt (fo P F.nil) k (fo Z F.nil))
        have fa := nb_fa hi.1
        have ka : Ka (i + 2) (ap P (one k Z)) := ka_of fun k' X m => by
          rcases mem_ap.1 m with m | m
          · have := (fa_snoc fa).2 k' X m; omega
          · rcases mem_cons'.1 m with m | m
            · omega
            · exact m.elim
        have E : ph i (add (v i (fo P F.nil)) (ch (i + 1) (v (i + 1) (F.pt (fo P F.nil) k (fo Z F.nil))))) = ap P (one k Z) := by
          unfold ph at p ⊢
          rw [mp_add cW cV.1.1 cV.2.2, H]
          exact fx_close ka (ap_one_ne _ _ _) (kl_mp cV.2.1) (by rw [p]; exact lt_ap P fun h => T.noConfusion h)
        rw [v_pt, e_gt q, put_eq (e := ch (i + 1) (v (i + 1) (F.pt (fo P F.nil) k (fo Z F.nil)))) cV.1.1 cW.1 (kc_add cV.2 le_rfl cW.2) (c_m i k _) E ((hm i).imp id fun g => hi.2 _ (gp_gb le_rfl g)), E]
      exact all j ht
    · intro i q
      rw [s_pt, later_fst]
      rcases max_choice (s i (fo P F.nil)).1 (m i k (fo Z F.nil)).1 with r | r <;> rw [r]
      · exact ((ih j P hs.1 (b_pre ht)).2 i q).imp id fun g => gp_ap.2 (.inl g)
      · exact hm i
end LogicUnity.CrossRepo.RoadFootTermSelf
