# I-1 results since A-R2266

This continues the [19 December review](../i1-review-2026-12-19/REPORT.md) and [previous progress report](../i1-review-2026-12-19/PROGRESS.md). The scope remains the [full programme](../../../I1-PROGRAMME.md). Source files are linked from each numbered proof note. The Check files in this folder audit the declarations of the modules used for each result.

## Moving patterns and the first closure stage

For the joint-pin relation E, S is the first stage obtained from finite positive diagrams without parameters and C the least core point. The aim here is to decide S = C. This question matters for recognition with parameters and for the conjectured identification of the core by ranks. Even an affirmative decision would leave rank cofinality and computation as further tasks.

* [A-R2271](../../../tracks/A-reflection-algebra/notes/A-R2271.md)–[A-R2274](../../../tracks/A-reflection-algebra/notes/A-R2274.md) establish a restoration argument at a common terminal, show how to work with a cofinal set of guards and remove a uniform bound on pinned children.
* [A-R2275](../../../tracks/A-reflection-algebra/notes/A-R2275.md)–[A-R2276](../../../tracks/A-reflection-algebra/notes/A-R2276.md) allow arbitrary finite nesting. A strict gap requires a single moving origin b with infinitely many strict direct inputs.
* [A-R2279](../../../tracks/A-reflection-algebra/notes/A-R2279.md) shows the first accumulation j of such inputs is itself moving and pinned from b. Its roof is quiet. [A-R2280](../../../tracks/A-reflection-algebra/notes/A-R2280.md) locates the precise failure of tests through its immediate successor. The failure occurs when inputs with no immediate predecessor are cofinal in j. In this case the proof gives a finite copy of the whole tested pair into j fixing lower points. This rules out relying on short tests alone. The [combined check](Check1744.lean) covers 40 modules and 750 declarations.

## Non-moving comparison

Dot's contributions in [A-R2267](../../../tracks/A-reflection-algebra/notes/A-R2267.md)–[A-R2270](../../../tracks/A-reflection-algebra/notes/A-R2270.md) and [A-R2277](../../../tracks/A-reflection-algebra/notes/A-R2277.md)–[A-R2278](../../../tracks/A-reflection-algebra/notes/A-R2278.md) give agreement between the native two-row construction and the repaired Wilken comparison **through φ(2,0,0,0)**. This includes the actual terminal wall and the ν domain at epsilon hosts. Each incoming module was built in the project and checked before archiving. The numerical agreement is a benchmark for the non-moving part. It does not provide moving least representatives, iteration or a strength calibration.

### Further closure results

[A-R2282](../../../tracks/A-reflection-algebra/notes/A-R2282.md) first recovers the finite test using a longer horizon and fixing an entire lower prefix. [A-R2286](../../../tracks/A-reflection-algebra/notes/A-R2286.md) removes the extra fixing requirement. [A-R2287](../../../tracks/A-reflection-algebra/notes/A-R2287.md) integrates these tests into the main path argument. In a strict gap one now needs a moving limit j with a pin from some b above the moving base d, with reach predecessors cofinal in j. All sufficiently late such predecessors are pinned from that same b. This removes the entire case of limits with reach parents. [Combined audit](Check1804.lean) covers 1,061 declarations in 59 modules. S = C remains open.

### Comparison within a grade

Antigravity's [A-R2285](../../../tracks/A-reflection-algebra/notes/A-R2285.md) gives a terminating exact comparison at all grades of the recursive Mixed calculus. I rebuilt and [checked](Check1807.lean) the module independently. This settles the comparison left open at [A-R2266](../../../tracks/A-reflection-algebra/notes/A-R2266.md) on the generated domain, including its interpretation for legal raw compilations. It assumes the two source diagrams are provided. Recognition from the raw tapes alone is a separate problem.

### Signed leading coefficients

Dot's [A-R2281](../../../tracks/A-reflection-algebra/notes/A-R2281.md), [A-R2283](../../../tracks/A-reflection-algebra/notes/A-R2283.md) and [A-R2284](../../../tracks/A-reflection-algebra/notes/A-R2284.md) extend the native grid calculation to arbitrary positive leading coefficients and realize a joint signed word for the leading and positive outer positions. The threshold and anchor constraints apply in every admitted bar under the specified domain and guard hypotheses.

### Raw recognition, depth and transport

[A-R2289](../../../tracks/A-reflection-algebra/notes/A-R2289.md) and [A-R2291](../../../tracks/A-reflection-algebra/notes/A-R2291.md) solve exact recognition **in the full recursive Mixed language**. The finite input consists of the raw tape and one base block. At the default base the tape suffices. The parser checks each placement, recovers a legal source which recompiles to the input, and decides rank comparison without receiving a source or any ordinal witnesses. See the [move](Check1817.lean) and [recursion](Check1823.lean) checks.

[A-R2292](../../../tracks/A-reflection-algebra/notes/A-R2292.md) returns a realization of *minimum depth*, counting nested changes of base on every branch even in unused slots. A source of the same or larger rank always needs at least this much depth. This proves a minimum for that cost, leaving the pointwise least embedding problem open. The [check](Check1828.lean) covers the proof and the crossed example. [A-R2293](../../../tracks/A-reflection-algebra/notes/A-R2293.md) gives a structural WQO on these actual inputs and computable transport between bases, preserving and reflecting the exact order. Composites agree modulo rank.

### All proper quaternary modes

Dot's [A-R2288](../../../tracks/A-reflection-algebra/notes/A-R2288.md), [A-R2290](../../../tracks/A-reflection-algebra/notes/A-R2290.md) and [A-R2294](../../../tracks/A-reflection-algebra/notes/A-R2294.md) prove the native test, its equivalence with arithmetic admission, and the numerical comparison on the whole open interval below φ(1,0,0,0,0). See the independent [marker](Check1815.lean), [location](Check1821.lean) and [joint](Check1830.lean) audits. The last also checks [A-R2293](../../../tracks/A-reflection-algebra/notes/A-R2293.md).

### A decidable order of exact type

[A-R2295](../../../tracks/A-reflection-algebra/notes/A-R2295.md) and [A-R2297](../../../tracks/A-reflection-algebra/notes/A-R2297.md) characterize the reduced expressions and reconstruct sources. [A-R2298](../../../tracks/A-reflection-algebra/notes/A-R2298.md) gives an executable representative of minimum depth, identical tapes exactly for equal ranks, and compositional change of base on standard tapes. See [reduction](Check1835.lean), [reconstruction](Check1841.lean) and [standard tapes](Check1843.lean).

[A-R2300](../../../tracks/A-reflection-algebra/notes/A-R2300.md) proves a Veblen [lower bound](Check1851.lean) by closure of *positions* under moving sections and promotion. [A-R2302](../../../tracks/A-reflection-algebra/notes/A-R2302.md) gives a matching [upper bound](Check1901.lean) by an order-preserving compression. The exact type of the standard literal tapes is the **least fixed point of ξ ↦ φ(1,0,0,ξ)** at each supported base. Counting positions eliminates gaps between raw ranks. This result concerns the decidable Mixed language.

### Uniform finite lists on the Wilken side

Dot's [A-R2296](../../../tracks/A-reflection-algebra/notes/A-R2296.md) [includes the endpoint](Check1837.lean) of the preceding interval. [A-R2299](../../../tracks/A-reflection-algebra/notes/A-R2299.md) gives the [first degree hosts](Check1846.lean), with one direction of location. [A-R2301](../../../tracks/A-reflection-algebra/notes/A-R2301.md) and [A-R2303](../../../tracks/A-reflection-algebra/notes/A-R2303.md) construct and read [shifted words](Check1853.lean) and [their finite compositions](Check1903.lean) over qualifying decreasing polynomial lists, including the unshifted first word.

### The exact operation and the finite-depth filtration

[A-R2304](../../../tracks/A-reflection-algebra/notes/A-R2304.md) shows that promotion fixes 0 and sends 1+ξ to G(ξ), where G(ξ) = φ(1,0,0,ξ). The [operation check](Check1908.lean) covers the generalization of the sum comparison proof used in [A-R2302](../../../tracks/A-reflection-algebra/notes/A-R2302.md). [A-R2306](../../../tracks/A-reflection-algebra/notes/A-R2306.md) computes the [bounded-depth initial segments](Check1914.lean) at every base. Their least excluded tapes are obtained from the tape at position 1 by repeated promotion. Depth ≤ n has type G iterated n+1 times on 0. Their supremum is the full type.

[A-R2305](../../../tracks/A-reflection-algebra/notes/A-R2305.md) integrates the [verified finite-list bounds](Check1911.lean) from Dot’s last Wilken checkpoint. The exact terminal transfer remains open.

## Full moving Image relation

**[A-R2312](../../../tracks/A-reflection-algebra/notes/A-R2312.md) proves the first positive stage is exactly the least positive core.** This applies to the unrestricted Image calculus, including the pointer and completion rules. The positive diagram bound with no parameters already allows copies fixing all lower parameters. In particular D≤S_I. The [stage audit](Check1950.lean) covers the result and its more general version for arbitrary countable cuts.

* [A-R2307](../../../tracks/A-reflection-algebra/notes/A-R2307.md)–[A-R2308](../../../tracks/A-reflection-algebra/notes/A-R2308.md) locate the first loss crossing and give descent through intervals of cuts. See [crossing](Check1929.lean) and [descent](Check1934.lean).
* [A-R2309](../../../tracks/A-reflection-algebra/notes/A-R2309.md)–[A-R2310](../../../tracks/A-reflection-algebra/notes/A-R2310.md) give a [local upgrade](Check1940.lean) and show that failure above an interior cut needs a [fixed new fact](Check1944.lean) missing just before a limit.
* [A-R2311](../../../tracks/A-reflection-algebra/notes/A-R2311.md) rules this out. For a fixed prefix below a cut the positive facts decrease as the roof moves up, with no restriction on the intervening points. The [proof](Check1948.lean) traces the first points crossing back through a finite response until the upper part can be restored. Induction on output roofs handles all mixed facts.

The unresolved signed question requires reflecting false facts as well. Also, an equality of semantic bounds does not provide a decision procedure for the finite age or a calibration of its strength.

### Signed closure and ordinal constraints

* [A-R2313](../../../tracks/A-reflection-algebra/notes/A-R2313.md) gives an independent [checked connection](Check2003.lean) from canonical moving codes to a ranked β-calculus with an explicit cut-elimination height and a consistency reversal.
* [A-R2314](../../../tracks/A-reflection-algebra/notes/A-R2314.md) gives the [exact signed split](Check2001.lean). Equality D = C_I requires cofinal signed copies of upper diagrams and no recurring completion problem whose answers escape at D. If S_I = D the first condition already holds.
* [A-R2315](../../../tracks/A-reflection-algebra/notes/A-R2315.md) computes the [positive diagram bound](Check2006.lean) for every initial segment using the least point reaching its endpoint. New diagrams first occur exactly at the immediate predecessors of stopped points.
* [A-R2316](../../../tracks/A-reflection-algebra/notes/A-R2316.md) shows that a triple persisting through a sequence of losses of type α requires [at least ω^α](Check2010.lean) in every final interval below its head. The same bound is necessary for any escape at D.

### The cut below the first signed stage

[A-R2317](../../../tracks/A-reflection-algebra/notes/A-R2317.md) completes the Wilken terminal transfer question left by [A-R2305](../../../tracks/A-reflection-algebra/notes/A-R2305.md). I rebuilt and [checked the three modules](Check2021.lean) independently. The two-way recurrence requires the stated host and tag hypotheses. Locating all hosts remains a separate question.

[A-R2318](../../../tracks/A-reflection-algebra/notes/A-R2318.md) shows that the [last cut strictly below S_I](Check2028.lean), if it exists, is a positive core that permits fixing all earlier parameters in signed copies below S_I. If there is no last cut, [A-R2319](../../../tracks/A-reflection-algebra/notes/A-R2319.md) proves that [S_I itself is a positive core](Check2032.lean) and that S_I = C_I exactly when completions do not escape there. Thus the supremum of all cuts strictly below S_I is always a positive core. This leaves the completion problem in the limit case and the copies at and beyond the last cut in the other case.

### The first changes in the possible replies

[A-R2320](../../../tracks/A-reflection-algebra/notes/A-R2320.md) supplies an independent E-side [origin calculation](Check2042.lean) for the marker and anchor criteria. A finite origin set forces the relevant monotone origins to be fixed under the stated hypotheses.

On I, [A-R2321](../../../tracks/A-reflection-algebra/notes/A-R2321.md) shows that [every cut between an escaping head and its roof](Check2047.lean) forces positive unit losses cofinal in that roof. At a positive core the next positive stage starting at that cut is the roof itself. [A-R2322](../../../tracks/A-reflection-algebra/notes/A-R2322.md) gives [the first change and limiting answer](Check2057.lean). Least replies to one fixed request are monotone, never settle, and at the least escaping roof beyond a cut all their changes are at successors. The limit of the replies is an answer to the lower test, even for the pointer. Its higher extension still has to fail recurrence.

### Fixing one additional parameter

* [A-R2323](../../../tracks/A-reflection-algebra/notes/A-R2323.md) gives uniform exact finite-arity native location below SVO. I [rebuilt and audited the two modules](Check2111.lean), including the tower-step criterion. The diagonal limit remains a further question in that note.
* [A-R2324](../../../tracks/A-reflection-algebra/notes/A-R2324.md) reduces [one more signed parameter](Check2112.lean) at a positive cut to the choice of the first image and the adjacency of required pins.
* [A-R2325](../../../tracks/A-reflection-algebra/notes/A-R2325.md) bounds the [motion forced by a failure](Check2124.lean) at the last strict cut a below S_I. Every copy of one finite diagram in [a,S_I) must then start at least at a+ω². A start outside the pins lies above a+ω^ω. Throughout the reached interval to a+ω^ω, every intermediate reach to a limit is exactly a pin.

### One order for countable comparison

* [A-R2326](../../../tracks/A-reflection-algebra/notes/A-R2326.md) gives a [single well-order](Check2226.lean) on the levels of any moving rank map. Its two-coordinate image is well-founded exactly when the simultaneous comparison test is solvable at this stage. This implies Critical and Tables. The construction uses the least assignments of countably many strict and action constraints. It gives a criterion for the chosen embedding, with no effective recognition claim for this well-order itself.
* [A-R2328](../../../tracks/A-reflection-algebra/notes/A-R2328.md) identifies that image with the [union of images](Check2231.lean) of the bounded pieces of one class in the membership hierarchy. Well-foundedness on the whole rank space is equivalent to the test on levels. Preservation by an arbitrary rank map remains open.
* [A-R2327](../../../tracks/A-reflection-algebra/notes/A-R2327.md) is Antigravity's independent continuation of the initial depth lemma after I released the Image claim. I [rebuilt and audited](Check2232.lean) the four modules. The bound for the Image stages and the initial interval of exact pins advances to ζ₀. The signed equality is still open.

### Iteration in transitive sets

* [A-R2329](../../../tracks/A-reflection-algebra/notes/A-R2329.md) gives the [comparison embeddings](Check2241.lean) using two maps from each successor step into a common final order.
* [A-R2330](../../../tracks/A-reflection-algebra/notes/A-R2330.md) [derives the required squares](Check2252.lean) from actual graph membership in transitive sets. The order of the stages can have any countable order type. Even different starting ranks and maps for different order types suffice for Critical and Tables. The note spells out the connection to standard α-iterability and distinguishes that paper application from the Lean hypothesis.

### The full membership limit

* [A-R2331](../../../tracks/A-reflection-algebra/notes/A-R2331.md) [constructs the membership model](Check2302.lean) over any linear order. Support enlargement uses only finite application words. Well-foundedness is equivalent to comparison of finite supports carrying arbitrary original rank levels.
* [A-R2332](../../../tracks/A-reflection-algebra/notes/A-R2332.md) gives the [converse and uniqueness](Check2306.lean). Every membership iteration contains that model, and a continuous iteration over a well-order has exactly those objects.
* [A-R2333](../../../tracks/A-reflection-algebra/notes/A-R2333.md) [collapses the models to transitive sets](Check2310.lean) with actual bounded-graph membership. For the same mover the all-level test over the first uncountable order is equivalent to the existence of these iterations over every countable well-order. This leaves the gap between the all-level and the critical or table tests.

### Elementary maps and the first cut at a limit

* [A-R2334](../../../tracks/A-reflection-algebra/notes/A-R2334.md) [builds the elementary actions](Check2317.lean), checks the graph definition of application on the transitive collapse and realizes the critical calculus. [A-R2335](../../../tracks/A-reflection-algebra/notes/A-R2335.md) [includes all completed table arrows](Check2321.lean).
* [A-R2336](../../../tracks/A-reflection-algebra/notes/A-R2336.md) [separates the table order and its gaps](Check2328.lean). At a limit, well-foundedness below the first threshold tests exactly the preceding iterations.
* [A-R2337](../../../tracks/A-reflection-algebra/notes/A-R2337.md) [recovers the previous model](Check2332.lean) as an elementary rank segment after appending ω. [A-R2338](../../../tracks/A-reflection-algebra/notes/A-R2338.md) [proves the obstruction](Check2336.lean). All bounded restrictions have codes and eventually exact approximations. No code can work on all the old levels.

### Extensions beyond the graph obstruction

* [A-R2339](../../../tracks/A-reflection-algebra/notes/A-R2339.md) [extends all mixed words](Check2344.lean) on arbitrary finite supports. The extensions are elementary maps of the later model. When the two models are transitive, the restriction to the earlier model has no graph in the later one.
* [A-R2340](../../../tracks/A-reflection-algebra/notes/A-R2340.md) [extends every increasing reindexing](Check2351.lean) of the natural numbers. [A-R2341](../../../tracks/A-reflection-algebra/notes/A-R2341.md) [characterizes the exact closure](Check2353.lean) of compositions of omissions by agreement on finite sets. These results do not require or establish well-foundedness of the iteration.

### Generating demands in the membership limit

* [A-R2342](../../../tracks/A-reflection-algebra/notes/A-R2342.md) [assigns bounds separately](Check0009.lean) to the actual support positions. Every countable family meeting the bounds embeds into the starting rank. [A-R2343](../../../tracks/A-reflection-algebra/notes/A-R2343.md) [identifies each depth](Check0017.lean) with generation under a single shifted embedding.
* [A-R2344](../../../tracks/A-reflection-algebra/notes/A-R2344.md) [leaves any fixed finite set unrestricted](Check0022.lean). [A-R2345](../../../tracks/A-reflection-algebra/notes/A-R2345.md) [allows the exceptions to move](Check0025.lean) as long as their number stays bounded. A descent has one subsequence whose demands eventually exceed any prescribed bounds on every finite subset of one infinite set of fixed positions.

* [A-R2346](../../../tracks/A-reflection-algebra/notes/A-R2346.md) [allows arbitrary exceptional depths](Check0029.lean) in successive gaps of a weak copy of the critical labels. [A-R2347](../../../tracks/A-reflection-algebra/notes/A-R2347.md) [finds finite sets](Check0033.lean) of positions detecting all sufficiently late intervals of a descent. For every fixed list size, sufficiently late gaps need only supply a witness for each particular list. This remains a criterion, with no proof of sufficiency of bare I3.
* [A-R2348](../../../tracks/A-reflection-algebra/notes/A-R2348.md) [pulls witnesses back](Check0040.lean) through a repeated first shift. On the original critical labels late consecutive tests are equivalent to bounded width in all the original gaps.

### Normal dilators under the moving rank hypothesis

* [A-R2349](../../../tracks/A-reflection-algebra/notes/A-R2349.md) [restricts the original critical predilator](Check0047.lean) by demand at the actual support positions. Each critical bound and exception count gives a normal dilator and well-founded Ψ orders. [A-R2350](../../../tracks/A-reflection-algebra/notes/A-R2350.md) [proves stabilization at finite arities](Check0051.lean). With cap κₘ and k exceptions every arity through m+k is present.
* [A-R2351](../../../tracks/A-reflection-algebra/notes/A-R2351.md) [numbers every fragment on ω₁](Check0056.lean) by ω₁. The consecutive inclusions induce strictly increasing self-maps. One-sided upper comparisons into the same order suffice for the all-orders test, and then one can achieve equality throughout. Existence of the simultaneous comparisons remains open.

### E handoff and the action on critical names

* [A-R2352](../../../tracks/A-reflection-algebra/notes/A-R2352.md) [checked](Check0101.lean) integrates the full Dot delivery. A strict E gap forces the transfinite and local obstructions together. No proof of E equality or a gap model was delivered.
* [A-R2353](../../../tracks/A-reflection-algebra/notes/A-R2353.md) [checked](Check0115.lean) gives exact tests on the ranks of layers at ω₁. Any cut without a least name must simultaneously violate arbitrarily many position bounds on a fixed finite set once m+k is sufficiently large.
* [A-R2354](../../../tracks/A-reflection-algebra/notes/A-R2354.md) [checked](Check0119.lean) decodes critical names at ℕ and identifies the image on all linear inputs. Closure under partial inverse shifts also gives closure under the completed active arrows. The original critical points may still be a proper subset.

### From critical names to membership comparison

* [A-R2355](../../../tracks/A-reflection-algebra/notes/A-R2355.md) [checked](Check0127.lean) gives finite presentations of all natural-number names, with a computable procedure to put two presentations over a common omission word. [A-R2356](../../../tracks/A-reflection-algebra/notes/A-R2356.md) [checked](Check0132.lean) shows how the completed arrows act on them. Decoding commutes with these actions.
* [A-R2357](../../../tracks/A-reflection-algebra/notes/A-R2357.md) [checked](Check0140.lean) recovers the exact support of every set from adjacent shifts. [A-R2358](../../../tracks/A-reflection-algebra/notes/A-R2358.md) [checked](Check0147.lean) shows the objects supported on an arbitrary subset of the input form an elementary substructure below the first threshold. Even an arbitrary intersection remains elementary.
* [A-R2359](../../../tracks/A-reflection-algebra/notes/A-R2359.md) [checked](Check0200.lean) classifies membership comparison into any well-founded target below the threshold. The full models have the same comparison up to appending ω on both sides. This applies to all components of the reindexing family at ℕ. Well-foundedness at ω₁ is equivalent to iterability of the fixed map.

### Division and reindexing for movers

* [A-R2360](../../../tracks/A-reflection-algebra/notes/A-R2360.md) [checked](Check0207.lean) decides left divisibility by an equation in the original algebra and every iteration. One sufficiently high bounded graph recovers the entire support of a mover under the finite-support action in that iteration.
* [A-R2361](../../../tracks/A-reflection-algebra/notes/A-R2361.md) [checked](Check0213.lean) proves the unique decomposition for the external action on the original universe. Each mover has an infinite set of essential positions. Its increasing enumeration and an embedding with all positions essential recover that mover uniquely. The all-orders test under a bare rank embedding remains open.

### E · resumed from Dot’s handoff

* [A-R2362](../../../tracks/A-reflection-algebra/notes/A-R2362.md) [checked](Check0238.lean) the relative level theorem for reach children. In the moving branch a finite test forces the parent to rise strictly. This excludes the terminal high move where the parent reaches the region top. The cofinal interior branch remains separate.

* [A-R2363](../../../tracks/A-reflection-algebra/notes/A-R2363.md) [checked](Check0253.lean) eliminates both high and low ActualMove. [A-R2364](../../../tracks/A-reflection-algebra/notes/A-R2364.md) [checked](Check0255.lean) reduces a gap to a cofinally pinned interior failure on the first unpassed path. The least possible upper bound of a rising origin's image gives a compatible source whose maximum reach is simultaneously protected and lowered.

### The two-step roof in Dot’s interior

* [A-R2365](../../../tracks/A-reflection-algebra/notes/A-R2365.md) [checked](Check0411.lean) extends compression to the successor for all widths and proves that only the exact roof w+2 survives. Both the pin and reach extend to that roof.
* [A-R2366](../../../tracks/A-reflection-algebra/notes/A-R2366.md) [checked](Check0424.lean) identifies this roof as the least roof of a positive two-pin diagram, obtains its prefix test, and puts it strictly below every high movement. This restricts the obstruction at the same first unpassed path.

### The landing inside the exceptional interval

* [A-R2367](../../../tracks/A-reflection-algebra/notes/A-R2367.md) [checked](Check0349.lean) covers every higher roof with d fixed. A proper marked drop from a row above c can land in [d,c] only at an inactive point strictly between a and w. A reply can be required to take d and the entire interval into (a,w), with f(d) inactive and reaching the output. This leaves the problem of an inactive branch inside the long pin.

### Inside the long pin

* [A-R2368](../../../tracks/A-reflection-algebra/notes/A-R2368.md) [checked](Check0404.lean) reflects long motions to earlier sources and recovers all source marks at inactive inputs.
* [A-R2369](../../../tracks/A-reflection-algebra/notes/A-R2369.md) [checked](Check0407.lean) shows that any remaining marked landing forces a failed relative test and an ActualMove at an inactive child with the whole new row below w. The unrestricted A-R2363 needs earlier rows even at the exceptional roof.

### Repair strictly below the exceptional roof

* [A-R2370](../../../tracks/A-reflection-algebra/notes/A-R2370.md) [checked](Check0416.lean) separates the ceiling on the source rows from the height of the ambient obstruction. The repair works for every horizon below that ceiling.
* [A-R2371](../../../tracks/A-reflection-algebra/notes/A-R2371.md) [checked](Check0418.lean) gives a direct pin at a first mark for every cofinal source, using compatible predecessors. Under the immediate-motion property, earlier geometry now implies the active source rows below the ceiling, independently of the set of pin origins.

* [A-R2372](../../../tracks/A-reflection-algebra/notes/A-R2372.md) [checked](Check0422.lean) proves A-R2363 using earlier rows only below a prescribed height κ. [A-R2373](../../../tracks/A-reflection-algebra/notes/A-R2373.md) [checked](Check0424b.lean) constructs that bounded geometry and rules out the second movement of A-R2369. Every marked landing in [d,c] from a higher roof is fixed. Passing beyond the interval remains open.

* [A-R2374](../../../tracks/A-reflection-algebra/notes/A-R2374.md) [checked](Check0432.lean) supplies the missing stops at every inactive point, then proves that a repair beyond the first interval requires no row inside it. The first unpassed path of a strict gap would have its target child strictly above the interval.

## What remains at the 21 December pause

**E.** Decide whether the first bound S_E already admits every finite positive demand with lower parameters fixed. The next question is whether the entire proof excluding movement works after omitting a protected interval. Only the repair and the tests on the old interval have that extension so far. The [handoff in A-R2374](../../../tracks/A-reflection-algebra/notes/A-R2374.md) gives the precise hypotheses. Even a successful extension past one interval would leave the case of intervals accumulating at a limit.

**I.** Positive closure is proved in [A-R2312](../../../tracks/A-reflection-algebra/notes/A-R2312.md). Full signed copies must preserve the absence of facts too. When cuts accumulate at S_I, [A-R2319](../../../tracks/A-reflection-algebra/notes/A-R2319.md) reduces S_I = C_I to ruling out a recurring completion request with no recurring answer below that bound. If a is the last cut below S_I, [A-R2318](../../../tracks/A-reflection-algebra/notes/A-R2318.md) permits fixing everything below a. One still needs to fix a itself and subsequent parameters, or exhibit an obstruction. [A-R2327](../../../tracks/A-reflection-algebra/notes/A-R2327.md) raises the initial bound to ζ₀. Neither signed case is settled by the E argument.

**After the closure decisions.** A strict gap rules out the corresponding proposed rank equality under the normal-measure bounds of [A-R1565](../../../tracks/A-reflection-algebra/notes/A-R1565.md). If the stages equal their cores, it remains to prove that actual ranks approach those bounds. Further requirements of the [full programme](../../../I1-PROGRAMME.md) include the following.

* Extend recognition, pointwise least realizations, effective comparison and rank-preserving coverings to the unrestricted moving class. [A-R2291](../../../tracks/A-reflection-algebra/notes/A-R2291.md) and [A-R2302](../../../tracks/A-reflection-algebra/notes/A-R2302.md) concern the recursive Mixed language. The global well-quasi-order and its intended independence consequences still need proof.
* Complete the global ordinal comparisons and effective translations. [A-R1800](../../../tracks/A-reflection-algebra/notes/A-R1800.md) already proves B = O for the designated BO pattern. [A-R2323](../../../tracks/A-reflection-algebra/notes/A-R2323.md) gives the finite-arity location below SVO. A match on that pattern cannot by itself calibrate all tapes.
* Recover the intended embeddings and operations from finite data and establish well-founded comparison under the proposed hypotheses. [A-R2330](../../../tracks/A-reflection-algebra/notes/A-R2330.md) supplies a sufficient iteration hypothesis and [A-R2361](../../../tracks/A-reflection-algebra/notes/A-R2361.md) gives a canonical decomposition. The implication from a bare moving rank embedding to the all-orders test is open.
* Extend across the higher non-moving orders, measure and extender levels, prove two-sided strength bounds and proof-theoretic applications at the resulting strength, and connect the families through a common construction.

The useful unit for estimating the next E or I proof attempt is several focused days in one thread. That is a review interval. The unresolved implications leave no defensible overall completion date or percentage.

### 21 December · Image core signed closure resumed

Dot holds the E accumulation claim. This continuation concerns I and the programme work independent of E.

* [A-R2376](../../../tracks/A-reflection-algebra/notes/A-R2376.md) [checked](Check1338.lean) gives every finite upper diagram positive room before a pin of the last cut. If fixing that cut fails, any signed upper diagram can move past every bound still missing some positive diagram. A single positive diagram can be placed on both sides of the new start at once.
* [A-R2377](../../../tracks/A-reflection-algebra/notes/A-R2377.md) [checked](Check1345.lean) supplies the finite ζ₀ witness and a general depth transfer to the signed comparison. The obstruction bound now includes stretched successors.

* [A-R2378](../../../tracks/A-reflection-algebra/notes/A-R2378.md) [checked](Check1352.lean) the least signed upper bound b on starts at the last cut a. If fixing a fails, b is a limit. If b < S there is a guarded d in [b,S), arbitrary signed copies moving [a,d) into any tail below b and preserving the split at d, and positive reach from b through d.
* [A-R2379](../../../tracks/A-reflection-algebra/notes/A-R2379.md) [checked](Check1406.lean) a finite positive certificate for a chain of proper crossings and the supremum p of the minimum starts. If the extra parameter fails, p is a limit with Reach p S and every positive upper diagram in every tail below p. If p < S, signed starts approaching p can themselves be chosen to reach all of S. A pin from a into [p,S] forces stretching. Without one, a fixed inner triple holds on [p,S].
* [A-R2380](../../../tracks/A-reflection-algebra/notes/A-R2380.md) [checked](Check1418.lean) the first cofinally movable coordinate b over all parameters below a. When cuts are cofinal in S, b is a cut. If fixing a fails and a < b < S, then posNext b = S and one signed prefix type changes arbitrarily late strictly below S.

* [A-R2381](../../../tracks/A-reflection-algebra/notes/A-R2381.md) [checked](Check1433.lean) gives the greatest countable cut and a fixed countable point pinning arbitrarily high countable points. It also extends the stride-two left triple through the first point of the right half.
* [A-R2382](../../../tracks/A-reflection-algebra/notes/A-R2382.md) [checked](Check1445.lean) raises the unconditional bound on tails of D, S, K and obstructed start peaks to φ(3,0). A pinned endpoint of depth β multiplies a finitely witnessed step by ω^β. Signed closure and a single finite depth witness at the endpoint are separate questions.

* [A-R2383](../../../tracks/A-reflection-algebra/notes/A-R2383.md) [checked](Check1457.lean) A bounded signed copy can simultaneously avoid prescribed finite images at every flexible coordinate. A single idempotent witnesses this and translates recurring failures into fresh losses.
* [A-R2384](../../../tracks/A-reflection-algebra/notes/A-R2384.md) [checked](Check1507.lean) Every signed limit acts trivially on the ordered range of a minimal idempotent after projecting back. Strict comparisons give finite witnesses even without an image bound.

* [A-R2385](../../../tracks/A-reflection-algebra/notes/A-R2385.md) [checked](Check1515.lean) A jump in one inverse boundary map characterizes extension by one signed parameter. At a last cut the upper start bound reaches the entire stage.
* [A-R2386](../../../tracks/A-reflection-algebra/notes/A-R2386.md) [checked](Check1528.lean) With cofinal cuts, closure is equivalent to existence of a maximal reply in every interior comparison. A gap gives a cofinal matrix with one varying proper label.
* [A-R2387](../../../tracks/A-reflection-algebra/notes/A-R2387.md) [checked](Check1542.lean) At the last cut, any later parameter failure produces arbitrarily long arrays reversing the same sign under every ordered splice. The initial failure already uses a triple. [Signed I is parked](I-SIGNED-RESIDUAL.md) with the two exact residuals and finite falsifiers. No closure decision yet.

### 21 December · WITNESSES under Leveled

* [A-R2388](../../../tracks/A-reflection-algebra/notes/A-R2388.md) [checked](Check1601.lean) integrates Astra’s finite front and proves the exact projection and fiber theorem. A final-row check decides preservation on a supplied minimal chart. A replacement word gives a minimal lift pointwise below the original. The [single bounded computation](WITNESSES-MIDDLE.md) for the requested middle input was inconclusive. No input with top below 27 was found and no insertion was tested.
* [A-R2389](../../../tracks/A-reflection-algebra/notes/A-R2389.md) [checked](Check1612.lean) reloading agrees with inherited execution on every legal full-completion schedule. For one request the reverse assertion is equivalent to equality of the two finite front sizes.
* [A-R2390](../../../tracks/A-reflection-algebra/notes/A-R2390.md) [checked](Check1619.lean) preselecting a subsequence of the terminal solver words recovers any admitted endpoint and every intermediate projection. This first selection depends on the schedule.
* [A-R2391](../../../tracks/A-reflection-algebra/notes/A-R2391.md) [checked](Check1625.lean) answers the rigidity question negatively. Raising the last image gives arbitrarily many ordered alternatives. This also works for the middle row over a raised, nonminimal input.
* [A-R2392](../../../tracks/A-reflection-algebra/notes/A-R2392.md) [checked](Check1631.lean) replaces the schedule-dependent selection by one bounded pure list chosen from the input. Its run is minimal after every legal history and agrees with the original precisely on histories where the latter is minimal. The original solver’s universal preservation and the converse remain open.

* [A-R2393](../../../tracks/A-reflection-algebra/notes/A-R2393.md) [checked](Check1639.lean) one settled endpoint detects all the initial replies. Over a minimal input, any realized deck succeeds on all histories iff its replies on all initially active rows are minimal.
* [A-R2394](../../../tracks/A-reflection-algebra/notes/A-R2394.md) [checked](Check1642.lean) the projections of the descending sweep front constitute the union of the projected fronts of all histories. A single smaller minimal input must support a simultaneous improvement across the active rows for the converse to hold.
* [A-R2395](../../../tracks/A-reflection-algebra/notes/A-R2395.md) [joint audit](Check1644.lean) supplies one-step failure locators for either direction. All 42 modules passed the build and axiom check, 830 declarations including 597 theorems. [Round summary](WITNESSES.md) collects the algorithms and the open questions. Paused at the user’s request. No second numerical search, changes to E or roadmap edits.

## 21 December evening · A-R2396 through A-R2422

**CROSS-ROOT reached the first deliverable.** The translation from recognized Mixed tapes works at all grades. It computes the first possible root and can choose the least path there. The [handoff](CROSS-ROOT.md) covers the larger raw input class and the finite rule still needed at limits. Exact signed closure and the fixed-width question remain undecided.

| Line | Modules checked | Declarations | Theorems | Remaining question |
|---|---:|---:|---:|---|
| Signed I | 20 | 301 | 234 | Bound the surviving losing replies in the cofinal case and decide the last-cut case |
| RANK, including 17 filed inbox modules | 68 | 1,421 | 1,171 | Decide fixed-width cofinality and find an upper calibration |
| CROSS-ROOT, including the earlier M1 module | 95 | 1,831 | 1,145 | Give an effective rule for the actual remaining limits |

The counts include rechecked work. Each module appears once in [Check2358](Check2358.lean). From the Lean project directory the following commands rebuild its imports and replay the two saved checks.

```bash
checks=../lanes/main/full-i1-2026-12-20
awk '$1 == "import" { print $2 }' "$checks/Check2358.lean" | xargs lake build
lake env lean "$checks/SmokeCrossRoot.lean"
lake env lean "$checks/Check2358.lean"
```

The saved checker and all 15 executable guards passed again under Lake before midnight. Lake reported local changes in nine dependency checkouts. All 183 module results matched the direct Lean run line for line. This verifies the working checkout. Reproduction on a clean dependency tree has not been tested.

### Signed closure and finite tests

* [A-R2396](../../../tracks/A-reflection-algebra/notes/A-R2396.md) [checked](Check2046.lean). A separation forces failure of positive comparison on the right lists. The first escape over all heads below a fixed cut forces earlier reverse losses.
* [A-R2397](../../../tracks/A-reflection-algebra/notes/A-R2397.md) [checked](Check2055.lean). In any escaping matrix, every sufficiently late least reply passes each fixed budget at every lower roof, including arbitrary finite high labels. It also passes bounded reflection at the stage. The index can depend on the budget. See the [updated standalone criterion and falsifier](I-SIGNED-RESIDUAL.md). The decision is open. This round stops here pending a new argument.

### 21 December · RANK

* [A-R2398](../../../tracks/A-reflection-algebra/notes/A-R2398.md) [checked](Check2100.lean). Filed the 17 completed RANK proofs from Dot and Claude with original contents. The linked move law applies to deletion-free blocks. The addition theorem covers the stable supremum under linked rank existence.

* [A-R2399](../../../tracks/A-reflection-algebra/notes/A-R2399.md) [checked](Check2115.lean) handles copy failure in linked placement. At each width n ≥ 6 the linked supremum is fixed by epsilon and all supported bounded-width normal enumerations. Under linked rank existence ε(R) = R iff R = U. Neither that equality nor W follows.

* [A-R2400](../../../tracks/A-reflection-algebra/notes/A-R2400.md) [checked](Check2121.lean) extends the large move law through deletion. At n ≥ 6 the linked supremum L lies in the range of `iter L ε`. With linked rank existence the same applies to narrowSup and U. W and the upper calibration remain open.

* [A-R2401](../../../tracks/A-reflection-algebra/notes/A-R2401.md) [checked](Check2136.lean) proves L₅ = 1 < ε₀ ≤ narrowSup 5 and gives a lower comparison for arbitrary stable prefixes using a marked successor. No display assumptions.

* [A-R2402](../../../tracks/A-reflection-algebra/notes/A-R2402.md) [checked](Check2141.lean) and [checked](Check2149.lean) the uniform weight and one-row compression laws. Width-five rank existence suffices for ε₀^ω ≤ narrowSup 5. W remains open.

* [A-R2403](../../../tracks/A-reflection-algebra/notes/A-R2403.md) [checked](Check2156.lean) and [checked](Check2202.lean) linked exponentiation at every finite level. Either ε₁ ≤ narrowSup 5, or there is an explicit linear family of stable width-five tapes with an unranked tail. W and the requested upper calibration remain open. RANK released at 22:03 CST.

### 21 December · CROSS-ROOT

* [A-R2404](../../../tracks/A-reflection-algebra/notes/A-R2404.md) [checked](Check2213.lean) M1 and the new M2 construction for the full interval of indices in a reading window. All Mixed ranks have linked representatives with initial rows in some chain root. Effective selection is separate.

* [A-R2405](../../../tracks/A-reflection-algebra/notes/A-R2405.md) [checked](Check2218.lean) uniqueness under a common linked block and the code supply for all smaller powers below ε₀.

* [A-R2406](../../../tracks/A-reflection-algebra/notes/A-R2406.md) [checked](Check2225.lean) gives an executable translator from tapes with an exact decidable success test. All position-led moves including arbitrary allowed words, children and crossings, under arbitrary outer raises, pass.

* [A-R2407](../../../tracks/A-reflection-algebra/notes/A-R2407.md) [checked](Check2238.lean) and [A-R2408](../../../tracks/A-reflection-algebra/notes/A-R2408.md) [checked](Check2242.lean) supply a computable moving section with spare instruction under three fixed-point bounds. The feedback loop has no fixed cap on its length.

* [A-R2409](../../../tracks/A-reflection-algebra/notes/A-R2409.md) [checked](Check2250.lean) and [A-R2410](../../../tracks/A-reflection-algebra/notes/A-R2410.md) [checked](Check2255.lean) meet the first CROSS-ROOT deliverable on **all recognized Mixed tapes**. The translator handles all words, legal children and nested stage changes. It realizes the lexicographically least name and compares with every chain name. The order embedding is cofinal at each exact first root. Search costs may be large. Arbitrary valid tapes below H remain open.

* [A-R2411](../../../tracks/A-reflection-algebra/notes/A-R2411.md) [checked](Check2303.lean) gives literal Cantor sums and ordinal addition on the full chain. [A-R2412](../../../tracks/A-reflection-algebra/notes/A-R2412.md) [checked](Check2312.lean) handles every chain endpoint, multiplication by ω, and recursive raw translation from endpoints and Mixed via unary calls, isolated addition and ω pointers. General coverage remains open.

* [A-R2413](../../../tracks/A-reflection-algebra/notes/A-R2413.md) [checked](Check2316.lean) gives conversion between pure tapes, ordinary notes and the first segment of the chain. [A-R2414](../../../tracks/A-reflection-algebra/notes/A-R2414.md) [checked](Check2324.lean) supplies finite logarithm certificates. [A-R2415](../../../tracks/A-reflection-algebra/notes/A-R2415.md) [checked](Check2330.lean) proves the recursive supply below ε_(ω^ω), a literal seven-call endpoint. The power interval has its own computable boundary and is much smaller than H.

* [A-R2416](../../../tracks/A-reflection-algebra/notes/A-R2416.md) [checked](Check2335.lean) and [A-R2417](../../../tracks/A-reflection-algebra/notes/A-R2417.md) [checked](Check2338.lean) give name arithmetic below ε_(ω^ω) and epsilon enumeration and inversion through indices < ω^ω.

* [A-R2418](../../../tracks/A-reflection-algebra/notes/A-R2418.md) [checked](Check2345.lean) and [A-R2419](../../../tracks/A-reflection-algebra/notes/A-R2419.md) [checked](Check2348.lean) translate bounded linked assemblies and combine these with all pure, recognized Mixed and chain-walk leaves under shifted sums, ω-pointers and backwards unary calls.

* [A-R2420](../../../tracks/A-reflection-algebra/notes/A-R2420.md) [checked](Check2350.lean) normalizes arbitrary accepted names and computes their exact root range. The composite translator returns canonical names via `transFirst`. [A-R2421](../../../tracks/A-reflection-algebra/notes/A-R2421.md) [checked](Check2354.lean) supplies a recursive compiler for a finite local rule at remaining limit tapes. [A-R2422](../../../tracks/A-reflection-algebra/notes/A-R2422.md) [checked](Check2356.lean) isolates the first missing limit with its effective strict lower cut and an exact Π₂ criterion. No such general local rule has yet been built.

The [CROSS-ROOT handoff](CROSS-ROOT.md) gives entry points and the residual. The [combined 21 December evening audit](Check2358.lean) checked all 183 modules in [A-R2396](../../../tracks/A-reflection-algebra/notes/A-R2396.md) through [A-R2422](../../../tracks/A-reflection-algebra/notes/A-R2422.md), covering 3,553 declarations including 2,550 theorems, with only standard axioms.

## 22 December · Forward minimality for Qi completions

* [A-R2423](../../../tracks/A-reflection-algebra/notes/A-R2423.md) [checked](../i1-witness-2026-12-22/CheckSplit.lean) orders the two words of A-R2391 in the actual solver and constrains the later rows that could force such a split on a minimal input. The word raising a reply comes first. A third word may still win. For all charts extending `middle`, the first subsequent triple cannot enforce the higher roof.

* [A-R2424](../../../tracks/A-reflection-algebra/notes/A-R2424.md) shortens rows with three or four initial consecutive sources, preserving both individual completion tests on charts starting 0,1,2,4. [A-R2425](../../../tracks/A-reflection-algebra/notes/A-R2425.md) bounds every reply at `middle` by every lower local roof when the next row is covered and there are no further references. [Joint audit](../i1-witness-2026-12-22/CheckRows.lean) passed for 140 declarations including 128 theorems.

* [A-R2426](../../../tracks/A-reflection-algebra/notes/A-R2426.md) forces arbitrarily high values on the minimal front with a suffix of triples. [A-R2427](../../../tracks/A-reflection-algebra/notes/A-R2427.md) proves **unbounded multiplicity on minimal inputs** for every valid tape ending in an active row, on suitable extensions. The two transports and their strict numerical comparison occur on the front. A third word can still affect F. [Audit](../i1-witness-2026-12-22/CheckForce.lean).

* [A-R2428](../../../tracks/A-reflection-algebra/notes/A-R2428.md) fixes the complete minimal extension by one triple test independent of the tape. [A-R2429](../../../tracks/A-reflection-algebra/notes/A-R2429.md) reduces F on these inputs to the original row. With one request, its reply must equal a fixed natural number at every sufficiently high stage. [Audit](../i1-witness-2026-12-22/CheckTowers.lean).

* [A-R2430](../../../tracks/A-reflection-algebra/notes/A-R2430.md) forces a common solver choice across individually varied singleton requests. F would require simultaneous minimization at every power of two strictly between 1 and B, among all maps with only the first two images prescribed. [A-R2431](../../../tracks/A-reflection-algebra/notes/A-R2431.md) gives a two-tape failure criterion on four-point rows. [Audit](../i1-witness-2026-12-22/CheckCommon.lean).

* [A-R2432](../../../tracks/A-reflection-algebra/notes/A-R2432.md) proves that every two later chart entries have a triple from the first entry, at all widths and without Leveled. This rules out all gap contractions. [A-R2433](../../../tracks/A-reflection-algebra/notes/A-R2433.md) bounds every reply and gives forward and reverse tests near equality. [Audit](../i1-witness-2026-12-22/CheckOrigin.lean).

* [A-R2434](../../../tracks/A-reflection-algebra/notes/A-R2434.md) characterizes projection above fixed earlier entries and proves that the tower comparisons detect all local reverse failures for one terminal request. [A-R2435](../../../tracks/A-reflection-algebra/notes/A-R2435.md) recovers the four-point test at B = 4 and the simultaneous minima through B under F and R. [Audit](../i1-witness-2026-12-22/CheckEndpoint.lean).

* [A-R2436](../../../tracks/A-reflection-algebra/notes/A-R2436.md) bounds growth from a positive origin in ordinary and logarithmic coordinates. [A-R2437](../../../tracks/A-reflection-algebra/notes/A-R2437.md) counts all source addresses for completion, including skipped ones, and derives forward and reverse tests from equality. [Audit](../i1-witness-2026-12-22/CheckGrowth.lean).

* [A-R2438](../../../tracks/A-reflection-algebra/notes/A-R2438.md) decides exactly which images are possible for a single input above a positive critical index. [A-R2439](../../../tracks/A-reflection-algebra/notes/A-R2439.md) pulls a missing crossing through the producing row and forces predecessor value at least eight. [Audit](../i1-witness-2026-12-22/CheckCuts.lean).

* [A-R2440](../../../tracks/A-reflection-algebra/notes/A-R2440.md) proves both laws for terminal steps reaching the sharp full interval bound. [A-R2441](../../../tracks/A-reflection-algebra/notes/A-R2441.md) realizes this with arbitrary nonempty subsets of a growing gap. The original choice at roof 65,536 returns 16,384 in the first sparse example. [Audit](../i1-witness-2026-12-22/CheckDyadic.lean).

* **WITNESSES R is false under Leveled.** [A-R2442](../../../tracks/A-reflection-algebra/notes/A-R2442.md) and [A-R2443](../../../tracks/A-reflection-algebra/notes/A-R2443.md) construct two comparable inputs. [A-R2444](../../../tracks/A-reflection-algebra/notes/A-R2444.md) proves that the strictly dominated input is indispensable after one request and on every legal schedule reaching settlement. F remains open. [Audit](../i1-witness-2026-12-22/CheckReverse.lean).

* [A-R2445](../../../tracks/A-reflection-algebra/notes/A-R2445.md) and [A-R2446](../../../tracks/A-reflection-algebra/notes/A-R2446.md) give an optimal label repair after R fails. The minimal charts of the settled tape form a fixed list of labels. Their readings recover the front at every partial history. The same labels preserve suitable word codes and are fewest possible for one chart per label and history. [Audit](../i1-witness-2026-12-22/CheckLabels.lean).

* [A-R2447](../../../tracks/A-reflection-algebra/notes/A-R2447.md)–[A-R2449](../../../tracks/A-reflection-algebra/notes/A-R2449.md) sharpen the fourth-power bound and give least charts before and after completion at higher prescribed endpoints. One finite observation of the actual winning word decides F for every layout at fixed pins. [Audit](../i1-witness-2026-12-22/CheckRaised.lean).

* [A-R2450](../../../tracks/A-reflection-algebra/notes/A-R2450.md) and [A-R2451](../../../tracks/A-reflection-algebra/notes/A-R2451.md) prove F on all raised layouts for n < 4d and reduce the entire family to a minimum in one table column. [Audit](../i1-witness-2026-12-22/CheckRaisedArithmetic.lean).

* [A-R2452](../../../tracks/A-reflection-algebra/notes/A-R2452.md) and [A-R2453](../../../tracks/A-reflection-algebra/notes/A-R2453.md) prove exact interval translation. The last level with a lower-half solution determines the original solver and the forward verdict. [Audit](../i1-witness-2026-12-22/CheckLatest.lean).

* [A-R2454](../../../tracks/A-reflection-algebra/notes/A-R2454.md) and [A-R2455](../../../tracks/A-reflection-algebra/notes/A-R2455.md) give recurrence of each attainable pattern and a single least input with as many strictly ordered oversized replies as desired. [Audit](../i1-witness-2026-12-22/CheckRecurring.lean).

* [A-R2456](../../../tracks/A-reflection-algebra/notes/A-R2456.md) realizes every finite pattern of minimal and dominated completions as a subsequence in solver order after the first match. The first match remains open. [Audit](../i1-witness-2026-12-22/CheckRaisedOrder.lean).

* [A-R2457](../../../tracks/A-reflection-algebra/notes/A-R2457.md) is an exact remaining condition for F on the raised family. It compares only lower-half rows at integer heights in $(P/2,P]$, beginning at $n=4d$. General F remains open. [Audit](../i1-witness-2026-12-22/CheckWindow.lean).

* The [joint WITNESSES audit](../i1-witness-2026-12-22/CheckWitnessRound.lean) for A-R2442–2457 passed over 49 modules and 766 declarations including 587 theorems. [Log](../i1-witness-2026-12-22/CheckWitnessRound.log). The [handoff](WITNESSES.md) distinguishes the negative reverse result, exact label repair and remaining forward problem.
