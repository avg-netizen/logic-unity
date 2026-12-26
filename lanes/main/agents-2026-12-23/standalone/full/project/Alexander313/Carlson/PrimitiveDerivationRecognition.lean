-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PrimitiveDerivationRecognition; 9 of 107 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.PrimitiveGenerationChecks

/-! # PrimitiveDerivationRecognition

2 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PrimitiveDerivationRecognition:
`rational_generation_check_primrec`.
-/

namespace Alexander313.Carlson.PrimitiveDerivationRecognition

open Encodable Finite PrimitiveRationalCertificate

theorem finite_generation_check_primrec : Primrec (fun c : RationalCertificate =>
    Finite.checkGeneration c.2.source c.2.target c.2.derivation) :=
  (PrimitiveGenerationChecks.checkGeneration_primrec size_primrec sourceCode_primrec
    targetCode_primrec derivation_primrec).of_eq fun c =>
      PrimitiveGenerationChecks.checkGeneration_encode_endpoints c.2.source c.2.target c.2.derivation

theorem rational_generation_check_primrec :
    Primrec (fun x : (RationalPresentation × RationalPresentation) × ℕ =>
      RationalPresentation.checkGeneration x.1.1 x.1.2 x.2) :=
  PrimitiveEndpointIso.checkGeneration_primrec_of_finite finite_generation_check_primrec

end Alexander313.Carlson.PrimitiveDerivationRecognition
