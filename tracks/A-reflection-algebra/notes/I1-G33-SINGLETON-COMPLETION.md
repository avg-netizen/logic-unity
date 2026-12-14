# G33: singleton interpolation along the literal completion chain

Kernel checked in `CrossRepo/ReflectionInterpolation.lean` and
`CrossRepo/ReflectionCompletion.lean`. No existence of a general
certificate or its supplier is asserted.

* `ImageSys.singleInterp` restricts the image axiom to a singleton.
* `Along.iterate` extends the current odd fact by one point of the
  input chain and one ordered image, collecting each even intermediate
  fact along the way. The final odd fact keeps exactly the old top.
  `ImageSys.ofSingleInterp` recovers the unrestricted image axiom.
  This is an **equivalence** for unrestricted requests, not a strict
  weakening in logical strength.
* `ChainSingleInterp` asks for interpolation only on the actual
  nonempty `inserted` list for a suitable row of a valid certified
  pattern. Its callback sees exactly the old prefixes and the images
  already chosen. The completion fold consumes only these requests;
  no interpolation of unrelated points is needed. The previous
  `ImageSys` API is preserved as a special case.
* `ranked_of_chainSingleInterp` gives the same conditional rank
  conclusion using the scoped supply. It does not use an assumption
  that the full system reflects arbitrary image requests. We do not
  show a separating model for the two supply interfaces.

Also kernel checked: `ForestOrbit.cert_of_orbit` turns arithmetic
triples on an abstract increasing orbit into a Clean certificate for
every forest. Its theorem speaks about a supplied reflection system;
the virtual construction in the G31 note remains a hand proof.

Target dependency closure: 593 local modules current, zero failures.
`lean/verification/i1/Dec14ReflectionHandoffAudit.lean` checks 15
endpoints across G31–G33; only propext, Classical.choice, and Quot.sound
occur. This is not a whole-repository audit. The remaining hard problem
is building or replacing the required reflector/certificates for
arbitrary valid rows. The chain restriction narrows completion, not
the first-row realization or arbitrary reflection obligations.
