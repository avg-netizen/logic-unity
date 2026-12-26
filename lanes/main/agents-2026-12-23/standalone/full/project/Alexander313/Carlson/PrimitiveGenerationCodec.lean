-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PrimitiveGenerationCodec; 133 of 233 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.PrimitiveRecursiveCertificates

/-! # PrimitiveGenerationCodec

15 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PrimitiveGenerationCodec:
`pack`, `parse`, `parse_primrec`, `normalize`, `normalize_primrec`, `encode_generation`, `normalize_eq`.
-/

namespace Alexander313.Carlson.PrimitiveGenerationCodec

open Encodable Finite

set_option maxHeartbeats 400000

/-- Pack the two scalar fields in the original derived record format. -/
def pack (chain target : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair (Nat.pair 0 chain + 1)
    (Nat.pair (Nat.pair 0 target + 1) 0))

/-- Parse the original tag, two atom fields and exact empty terminator. -/
def parse (code : ℕ) : Option (ℕ × ℕ) :=
  (PrimitiveRationalPresentation.decodeField code).bind fun tagged =>
    if tagged.1 = 0 then
      (PrimitiveRationalPresentation.decodeField tagged.2).bind fun chain =>
        (PrimitiveRationalPresentation.decodeField chain.2).bind fun target =>
          if target.2 = 0 then some (chain.1, target.1) else none
    else none

theorem pack_primrec : Primrec₂ pack := by
  apply Primrec₂.mk
  exact Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.fst))
      (Primrec₂.natPair.comp
        (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))
        (Primrec.const 0)))

theorem parse_primrec : Primrec parse := by
  unfold parse
  refine Primrec.option_bind PrimitiveRationalPresentation.decodeField_primrec ?_
  apply Primrec₂.mk
  refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    ?_ (Primrec.const none)
  refine Primrec.option_bind
    (PrimitiveRationalPresentation.decodeField_primrec.comp
      (Primrec.snd.comp Primrec.snd)) ?_
  apply Primrec₂.mk
  refine Primrec.option_bind
    (PrimitiveRationalPresentation.decodeField_primrec.comp
      (Primrec.snd.comp Primrec.snd)) ?_
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (Primrec.option_some.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.fst.comp Primrec.snd)))
    (Primrec.const none)

/-- Validate both scalar fields and re-encode with the unchanged record codec. -/
def normalize (n code : ℕ) : Option ℕ :=
  (parse code).bind fun fields =>
    (PrimitiveRecursiveCertificates.normalizeChain n fields.1).bind fun chain =>
      (PrimitivePatternCode.normalize n fields.2).map fun target => pack chain target

theorem normalize_primrec : Primrec₂ normalize := by
  apply Primrec₂.mk
  unfold normalize
  refine Primrec.option_bind (parse_primrec.comp Primrec.snd) ?_
  apply Primrec₂.mk
  refine Primrec.option_bind
    (PrimitiveRecursiveCertificates.normalizeChain_primrec.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) ?_
  apply Primrec₂.mk
  refine Primrec.option_map
    (PrimitivePatternCode.normalize_primrec.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) ?_
  exact (pack_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

section OriginalDerivedCodec

open private S S.nat S.cons S.encode S.decode S_equiv
  from Mathlib.Tactic.DeriveEncodable

run_cmd do
  let env ← Lean.getEnv
  let auxiliaryNames := env.constants.toList.filter fun (name, _) =>
    name.eraseMacroScopes.toString.endsWith
      "instEncodableGenerationCertificate.encodable_toS"
  let [(name, _)] := auxiliaryNames | throwError "expected unique original generation encoder"
  Lean.Elab.Command.modifyScope fun scope =>
    { scope with openDecls := Lean.OpenDecl.explicit `originalToS name :: scope.openDecls }
  let equationName := Lean.Name.str name "eq_def"
  Lean.Elab.Command.liftCoreM (Lean.executeReservedNameAction equationName)
  unless (← Lean.getEnv).contains equationName do
    throwError "original generation encoder equation not found"
  Lean.Elab.Command.modifyScope fun scope =>
    { scope with openDecls := Lean.OpenDecl.explicit `originalToSEq equationName :: scope.openDecls }

private theorem encodeS_eq (s : S) : encode s = S.encode s := rfl

private theorem encodeGeneration_toS {n : ℕ} (c : GenerationCertificate n) :
    encode c = S.encode (@originalToS n c) := by
  delta encode instEncodableGenerationCertificate
  dsimp only [Encodable.ofLeftInjection]
  exact encodeS_eq (@originalToS n c)

/-- This is the existing record encoder, including its scalar chain field. -/
theorem encode_generation {n : ℕ} (c : GenerationCertificate n) :
    encode c = pack (encode c.chain) (encode c.target) := by
  rw [encodeGeneration_toS, originalToSEq]
  cases c
  simp only [S.encode, pack, show Nat.pair 0 0 = 0 from rfl]

private def fromS (n : ℕ) : S → Option (GenerationCertificate n)
  | S.cons (S.nat 0) (S.cons (S.nat chain) (S.cons (S.nat target) (S.nat 0))) =>
    match decode chain, decode target with
    | some chain, some target => some ⟨chain, target⟩
    | _, _ => none
  | _ => none

private theorem decode_fromS (n code : ℕ) :
    decode (α := GenerationCertificate n) code = fromS n (S.decode code) := rfl

private theorem decodeField_encode (s : S) :
    PrimitiveRationalPresentation.decodeField (S.encode s) =
      match s with
      | S.cons (S.nat a) b => some (a, S.encode b)
      | _ => none := by
  cases s with
  | nat n => simp [PrimitiveRationalPresentation.decodeField, S.encode]
  | cons a b => cases a <;> simp [PrimitiveRationalPresentation.decodeField, S.encode]

private theorem sEncode_eq_zero (s : S) :
    S.encode s = 0 ↔ s = S.nat 0 := by
  change S_equiv s = S_equiv (S.nat 0) ↔ _
  exact S_equiv.injective.eq_iff

private theorem normalize_encode_tree (n : ℕ) (s : S) :
    normalize n (S.encode s) = (fromS n s).map encode := by
  cases s with
  | nat a => simp [normalize, parse, decodeField_encode, fromS]
  | cons tag rest =>
    cases tag with
    | cons a b => simp [normalize, parse, decodeField_encode, fromS]
    | nat tag =>
      cases tag with
      | succ tag => simp [normalize, parse, decodeField_encode, fromS]
      | zero =>
        cases rest with
        | nat a => simp [normalize, parse, decodeField_encode, fromS]
        | cons chain rest =>
          cases chain with
          | cons a b => simp [normalize, parse, decodeField_encode, fromS]
          | nat chain =>
            cases rest with
            | nat a => simp [normalize, parse, decodeField_encode, fromS]
            | cons target rest =>
              cases target with
              | cons a b => simp [normalize, parse, decodeField_encode, fromS]
              | nat target =>
                cases rest with
                | cons a b =>
                  simp [normalize, parse, decodeField_encode, sEncode_eq_zero, fromS]
                | nat z =>
                  cases z with
                  | succ z =>
                    simp [normalize, parse, decodeField_encode, sEncode_eq_zero, fromS]
                  | zero =>
                    simp only [normalize, parse, decodeField_encode,
                      sEncode_eq_zero, Option.bind_some,
                      ↓reduceIte, PrimitiveRecursiveCertificates.normalizeChain_eq,
                      PrimitivePatternCode.normalize_eq]
                    cases hc : decode (α := ChainCertificate n) chain <;>
                      cases ht : decode (α := PatternCode n) target <;>
                      simp [fromS, hc, ht, encode_generation]

/-- Exact decoding and canonicalization for all raw inputs and finite bounds. -/
theorem normalize_eq (n code : ℕ) :
    normalize n code = (decode (α := GenerationCertificate n) code).map encode := by
  rw [decode_fromS, ← normalize_encode_tree]
  rw [show S.encode (S.decode code) = code from S_equiv.right_inv code]

end OriginalDerivedCodec

end Alexander313.Carlson.PrimitiveGenerationCodec
