-- Origin: alexander-open-problems-results, module Alexander313.Carlson.FiniteDerivationNormalization; 45 of 160 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.FiniteFrame
import Alexander313.Carlson.FiniteRecognition
import Alexander313.Carlson.GeneratingRelabeling

/-! # FiniteDerivationNormalization

3 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite:
`checkGeneration_sound_of_labels`, `generates_finite_complete`.
-/

noncomputable section

namespace Alexander313.Carlson.Finite

variable {α : Type*} [LinearOrder α]

/-- A finite frame yields a common increasing presentation of both endpoints
and any property known to survive relabeling that frame. -/
private theorem normalize_supported [Nonempty α] {P Q : Str α} {S : Finset α}
    (hP : P.U ⊆ S) (hQ : Q.U ⊆ S)
    (R : ∀ n : ℕ, Str (Fin n) → Str (Fin n) → Prop)
    (hR : ∀ (n : ℕ) (F : FiniteRelabeling S (Fin n)),
      R n (P.map F.toFun) (Q.map F.toFun)) :
    ∃ n : ℕ, 0 < n ∧ ∃ (labels : Fin n → α) (C D : PatternCode n),
      StrictMono labels ∧ Str.IsIso C.toStr P labels ∧
        Str.IsIso D.toStr Q labels ∧ R n C.toStr D.toStr := by
  let a : α := Classical.choice inferInstance
  let T : Finset α := insert a S
  have hST : S ⊆ T := Finset.subset_insert a S
  have hT : T.Nonempty := Finset.insert_nonempty a S
  let F := FiniteRelabeling.toFinOfNonempty T hT
  refine ⟨T.card, Finset.card_pos.mpr hT, F.invFun,
    PatternCode.encode (P.map F.toFun), PatternCode.encode (Q.map F.toFun),
    FiniteRelabeling.toFinOfNonempty_invFun_strictMono T hT, ?_, ?_, ?_⟩
  · simpa only [PatternCode.toStr_encode] using F.inverse_isIso (hP.trans hST)
  · simpa only [PatternCode.toStr_encode] using F.inverse_isIso (hQ.trans hST)
  · simpa only [PatternCode.toStr_encode, FiniteRelabeling.restrict] using
      hR T.card (F.restrict hST)

/-- An accepted generation certificate on a common increasing grid proves
ambient generation, including its larger exact-chain witness. -/
theorem checkGeneration_sound_of_labels {n : ℕ} (hn : 0 < n)
    {labels : Fin n → α} (hmono : StrictMono labels) {C D : PatternCode n}
    {P Q : Str α} (eP : Str.IsIso C.toStr P labels) (eQ : Str.IsIso D.toStr Q labels)
    {code : ℕ} (hc : checkGeneration C D code = true) : Str.Generates P Q := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have d := (checkGeneration_sound hc).map_of_strictMono hmono
  have iP := (C.toStr.map_isIso labels (fun _ _ _ _ h => hmono h)).id_of_same_map eP
  have iQ := (D.toStr.map_isIso labels (fun _ _ _ _ h => hmono h)).id_of_same_map eQ
  exact d.of_identity_isos iP iQ

/-- Every ambient generation witness has an accepted finite certificate. -/
theorem generates_finite_complete [Nonempty α] {P Q : Str α}
    (d : Str.Generates P Q) :
    ∃ n : ℕ, 0 < n ∧ ∃ (labels : Fin n → α) (C D : PatternCode n) (code : ℕ),
      StrictMono labels ∧ Str.IsIso C.toStr P labels ∧
        Str.IsIso D.toStr Q labels ∧ checkGeneration C D code = true := by
  obtain ⟨S, hP, hQ, hS⟩ := d.exists_relabeling_support
  obtain ⟨n, hn, labels, C, D, hm, eP, eQ, hd⟩ :=
    normalize_supported hP hQ (fun _ => Str.Generates)
      (fun n F => hS (Fin n) F)
  obtain ⟨code, hc⟩ := checkGeneration_complete hd
  exact ⟨n, hn, labels, C, D, code, hm, eP, eQ, hc⟩

end Alexander313.Carlson.Finite

end
