import UnifM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The notions of the layer are uniformly definable**: stages, allowed tasks, steps, runs. Everything is stated for families with one number as index. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- A family of structures. -/
structure U3 (S : ∀ P : Pt, Num P.M → Sr (Num P.M)) : Prop where
  E : Un₂ fun P q x => (S P q).E x
  lt : Un₃ fun P q x y => (S P q).lt x y
  R1 : Un₃ fun P q x y => (S P q).R1 x y
  R2 : Un₃ fun P q x y => (S P q).R2 x y
  G : Un₂ fun P q x => (S P q).G x

variable {S N K A B : ∀ P : Pt, Num P.M → Sr (Num P.M)} {r : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop} {e X : ∀ P : Pt, Num P.M → Num P.M → Prop} {V d t f : ∀ P : Pt, Num P.M → Num P.M}

theorem u3_LL (h : Un₃ r) : Un₃ fun P q l l' => LL (r P q) l l' := by unfold LL; un
theorem u3_LE (h : Un₃ r) : Un₃ fun P q l l' => Pat.LE (r P q) l l' := by
  have a := u3_LL h
  unfold Pat.LE; exact .or (.eq (Ut.last _).wk (Ut.last _)) a
theorem u3_PT (h : U3 S) : Un₂ fun P q l => PT (S P q) l := by
  have h1 := h.E; have h2 := h.lt
  unfold PT; un
theorem U3.comp (h : U3 S) (hf : Ut₁ f) : U3 fun P q => S P (f P q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> un

theorem U3.hi (h : U3 S) : Un₂ fun P q x => Hi (S P q) x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Hi; un
theorem un_hd : Un₂ fun P => hd (M := P.M) := by show Un₂ fun P (l x : Num P.M) => hd l x; unfold hd; un
theorem U3.top (h : U3 S) (hX : Un₂ X) (hd' : Ut₁ d) : U3 fun P q => topS (S P q) (X P q) (d P q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k := un_hd
  have L : Un₃ fun P q x y => (S P q).lt x y ∨ ((S P q).E x ∧ y = d P q) := by un
  have LL := u3_LL L
  unfold topS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> un
theorem U3.del (h : U3 S) (hd' : Ut₁ d) : U3 fun P q => del (S P q) (d P q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold QiOutside.del
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> un

section task
variable (h : U3 S) (hV : Ut₁ V)
include h hV
theorem u3_InsL : Un₃ fun P q x y => InsL (S P q) (V P q) x y := by
  have h2 := h.lt; have a := un_nw; have b := un_ql
  unfold InsL; un
theorem u3_InsP : Un₂ fun P q l => InsP (S P q) (V P q) l := by
  have L := u3_InsL h hV; have h1 := h.E; have a := un_nw
  unfold InsP InsE; un
theorem u3_vi : Un₃ fun P q x i => vi (S P q) (V P q) x i := by
  have h2 := h.R2; have a := un_px
  unfold vi; un
theorem U3.ins : U3 fun P q => Ins (S P q) (V P q) := by
  have L := u3_InsL h hV; have I := u3_InsP h hV; have v := u3_vi h hV; have LL := u3_LL L; have LE := u3_LE L
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a1 := un_nw; have a2 := un_p1; have a3 := un_p2; have a4 := un_mu
  unfold Ins InsE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> un
theorem u3_ok : Un₁ fun P q => Ok (S P q) (V P q) := by
  have L := u3_InsL h hV; have I := u3_InsP h hV; have v := u3_vi h hV; have LL := u3_LL L; have LE := u3_LE L
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a1 := un_nw; have a2 := un_p1; have a3 := un_p2; have a4 := un_mu; have a5 := un_ql; have a6 := un_px
  have f1 : Un₁ fun P q => (S P q).E (Ops.cp 0 (V P q)) := by un
  have f2 : Un₁ fun P q => ∀ x, nw (V P q) x → ¬ (S P q).E x := by un
  have f3 : Un₁ fun P q => ∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 (V P q))) → ¬ Ops.gt (Ops.cp 1 (V P q)) i = Ops.gt (Ops.cp 1 (V P q)) j := by un
  have f4 : Un₁ fun P q => ∀ x t, p1 (V P q) x t → nw (V P q) x ∧ InsP (S P q) (V P q) t ∧ Pat.LL (InsL (S P q) (V P q)) (Ops.sg x) t := by un
  have f5 : Un₁ fun P q => ∀ x t i, p1 (V P q) x t → Ops.lt i (Ops.ln t) → nw (V P q) (Ops.gt t i) ∨ (S P q).lt (Ops.gt t i) (Ops.cp 0 (V P q)) := by un
  have f6 : Un₁ fun P q => ∀ x y, p2 (V P q) x y → ql (V P q) x y ∧ ∃ t, p1 (V P q) x t ∧ Pat.LE (InsL (S P q) (V P q)) (Ops.sg y) t := by un
  have f7 : Un₁ fun P q => ∀ x y, px (V P q) x y → nw (V P q) y ∧ (S P q).R2 x (Ops.cp 0 (V P q)) := by un
  have f8 : Un₁ fun P q => ∀ x, mu (V P q) x → nw (V P q) x := by un
  have f9 : Un₁ fun P q => ∀ x y t t', p1 (V P q) x t → p1 (V P q) y t' → ql (V P q) x y → Pat.LE (InsL (S P q) (V P q)) (Ops.sg y) t → ∃ w, p1 (V P q) x w ∧ Pat.LE (InsL (S P q) (V P q)) t' w := by un
  have f10 : Un₁ fun P q => ∀ x y z, p2 (V P q) x y → p2 (V P q) y z → p2 (V P q) x z := by un
  have f11 : Un₁ fun P q => ∀ x y z t, p2 (V P q) x z → ql (V P q) x y → ql (V P q) y z → p1 (V P q) y t → Pat.LE (InsL (S P q) (V P q)) (Ops.sg z) t → p2 (V P q) x y := by un
  have f12 : Un₁ fun P q => ∀ x y z, px (V P q) x y → p2 (V P q) y z → vi (S P q) (V P q) x z := by un
  have f13 : Un₁ fun P q => ∀ x y z t, px (V P q) x z → ql (V P q) y z → p1 (V P q) y t → Pat.LE (InsL (S P q) (V P q)) (Ops.sg z) t → vi (S P q) (V P q) x y := by un
  have f14 : Un₁ fun P q => ∀ x y t, mu (V P q) y → ql (V P q) x y → p1 (V P q) x t → Pat.LE (InsL (S P q) (V P q)) (Ops.sg y) t → mu (V P q) x := by un
  have f15 : Un₁ fun P q => ∀ x y, mu (V P q) y → (S P q).R2 x (Ops.cp 0 (V P q)) → vi (S P q) (V P q) x y := by un
  have f16 : Un₁ fun P q => ∀ x y z, p2 (V P q) x z → ql (V P q) x y → ql (V P q) y z → mu (V P q) y → p2 (V P q) x y := by un
  exact Un.congr (.and f1 (.and f2 (.and f3 (.and f4 (.and f5 (.and f6 (.and f7 (.and f8 (.and f9 (.and f10 (.and f11 (.and f12 (.and f13 (.and f14 (.and f15 f16))))))))))))))) fun d =>
    ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩⟩
theorem u3_c0 : Ut₁ fun P q => Ops.cp 0 (V P q) := by un
theorem U3.st : U3 fun P q => stS (S P q) (V P q) := ((h.top h.hi (u3_c0 h hV)).ins hV).del (u3_c0 h hV)
theorem u3_sta : Un₁ fun P q => StaM (S P q) (V P q) := by
  have h1 := h.E; have a4 := un_mu
  have k := u3_ok (h.top h.hi (u3_c0 h hV)) hV
  exact Un.congr (show Un₁ fun P q => ¬ (S P q).E (Ops.cp 0 (V P q)) ∧ Ok (topS (S P q) (Hi (S P q)) (Ops.cp 0 (V P q))) (V P q) ∧ ∀ x, ¬ mu (V P q) x from
    .and (by un) (.and k (by un))) fun d => ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
end task

/-! ### Steps -/

theorem un_rn : Un₃ fun P => Rn (M := P.M) := by show Un₃ fun P (τ x y : Num P.M) => Rn τ x y; unfold Rn; un
theorem un_img : Un₃ fun P => Img (M := P.M) := by have r := un_rn; show Un₃ fun P (τ x y : Num P.M) => Img τ x y; unfold Img; un
theorem un_cmp : Un₂ fun P => Cmp (M := P.M) := by show Un₂ fun P (t τ : Num P.M) => Cmp t τ; unfold Cmp; un
theorem un_inj : Un₁ fun P => Inj (M := P.M) := by show Un₁ fun P (G : Num P.M) => Inj G; unfold Inj; un
theorem un_le : Un₂ fun P => Le (M := P.M) := by show Un₂ fun P (a b : Num P.M) => Le a b; unfold Le; un

theorem u3_TR (h : U3 S) : Un₃ fun P q τ Q => TR (S P q) τ Q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have r := un_rn; have r' := un_img; have a2 := un_p1; have a3 := un_p2; have a4 := un_mu; have a6 := un_px
  unfold TR; un
theorem u3_Fr (h : U3 S) : Un₃ fun P q e τ => Fr (S P q) e τ := by
  have h1 := h.E; have i := un_inj
  unfold Fr; un
theorem u3_Cm (h : U3 N) (h' : U3 K) : Un₂ fun P q t => Cm (N P q) (K P q) t := by
  have h1 := h.E; have k1 := h'.E; have k2 := h'.lt
  unfold Cm; un
theorem u3_Md1 (h : U3 K) : Un₂ fun P q t => Md1 (K P q) t := by
  have h3 := h.R1; have h2 := h.lt; have L := u3_LL h2
  unfold Md1; un
theorem u3_Md2 (h : U3 K) : Un₂ fun P q t => Md2 (K P q) t := by
  have h3 := h.R1; have h2 := h.lt; have h4 := h.R2
  unfold Md2; un
theorem u3_Mu (h : U3 N) (h' : U3 A) (h'' : U3 K) : Un₂ fun P q t => Mu' (N P q) (A P q) (K P q) t := by
  have h1 := h.E; have k1 := h'.E; have k2 := h''.lt; have k3 := h''.R2
  unfold Mu'; un
theorem u3_Kp (h : U3 N) : Un₂ fun P q τ => KpR (N P q) τ := by
  have h3 := h.R1; have h2 := h.lt; have h4 := h.R2; have r' := un_img
  unfold KpR; un
theorem u3_Cof (h : U3 N) : Un₃ fun P q c t => CofD (N P q) c t := by
  have h2 := h.lt; have k := u3_Kp h; have c := un_cmp
  unfold CofD; un
theorem u3_Mv' (h : U3 N) (h' : U3 K) : Un₂ fun P q t => Mv' (N P q) (K P q) t := by
  have h1 := h.E; have h2 := h.lt; have h4 := h.R2; have h5 := h.G; have k4 := h'.R2; have k := u3_Cof h
  unfold Mv'; un
theorem u3_his (h : U3 A) (h' : U3 B) : Un₁ fun P q => HisM (A P q) (B P q).E := by
  have h1 := h.E; have h2 := h.lt; have h3 := h.R1; have h4 := h.R2; have k1 := h'.E
  unfold HisM; un
theorem u3_eq (h : U3 A) (h' : U3 B) : Un₁ fun P q => A P q = B P q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  refine Un.congr (show Un₁ fun P q => (∀ x, (A P q).E x ↔ (B P q).E x) ∧ (∀ x y, (A P q).lt x y ↔ (B P q).lt x y) ∧ (∀ x y, (A P q).R1 x y ↔ (B P q).R1 x y) ∧
    (∀ x y, (A P q).R2 x y ↔ (B P q).R2 x y) ∧ ∀ x, (A P q).G x ↔ (B P q).G x by un) fun d => ⟨fun ⟨a, b, c, d, e⟩ => sr_ext a b c d e, fun k => ?_⟩
  have k : A d.1 d.2 = B d.1 d.2 := k
  beta_reduce; rw [k]; exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

#print axioms u3_sta
#print axioms u3_Mv'
#print axioms u3_eq
end QiOutside
