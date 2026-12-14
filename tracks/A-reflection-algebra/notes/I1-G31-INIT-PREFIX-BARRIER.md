# G31: the last p_init row cannot arise from an affine ancestor

Lean checked in `ReflectionInitWidth.lean` (standard axioms only).
This complements, and does not contradict, the six-row construction
of 54989b4. It is a restriction on a realization method, not
a verdict about the rank or virtual realizability of `Named.init`.

**Backward prefix theorem.** Suppose a valid literal pattern has a
descendant with the seven-row `Named.init` as a prefix. Then the source
already had that prefix. The stronger `call_or_prefix_back` permits
any interleaving of valid raw calls and arbitrary prefix cuts.

* A copy keeps the input prefix below the last row. If the seven-row
  prefix does not already fit there, its first width-eight row would
  have to be a copied row, whose donor has the same width but lies in
  the retained part. Every earlier row of the seven-row prefix has
  width less than eight. This argument handles each inner round of E.
* A nonempty completion cannot first change one of the seven rows
  except row 5: its first written row has even length twice its step,
  and step at least 3. Two or more insertions at row 5 make the second
  intermediate row step 4, whereas the target row 6 is step 3. Just
  one insertion makes name 6 new; retained later rows cannot contain
  that name, whereas the target row 7 does. This applies to the actual
  completion fold in M.
* The deletion and successor cases only take a prefix.

`no_affine_ancestor` combines this with the index equation
obstruction at the beginning of `Named.init`: no affine seed can
acquire this prefix by these operations. Any virtual construction of
the full named pattern now needs new input (for example a virtual map
with a nonuniform set of pinned critical jumps), rather than a longer
search of raw moves starting from an ordinary critical orbit. The
theorem places no restriction on seeds obtained by other constructions
and does not settle general I-1.
