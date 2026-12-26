# Region U, second climb: copying few points over sums (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean] = library module; [hand], without a second reader; [sketch]; [literature]. κ* = the ordinal of Π¹₁-CA₀.

## 1. What is counted

Base: 0, +, and "is a power of ω". A set is *closed* if it contains the powers of ω in the normal forms of its points. Only closed sets are copied, over any number of points below the cut ("parameters"). Two counts:

- **powers**: α ≤ⁿ β if all closed finite sets below β with at most n *powers of ω* in [α, β) can be copied; sums of these powers and of parameters are free;
- **points**: the same with at most n *points* of any kind in [α, β).

Transitivity, x ≤ⁿ y for x ≤ y ≤ z if x ≤ⁿ z, and "a least covering is exact" (`exactN`) hold as for ≤₁. Only powers of ω reach something. κ_n is the least point that reaches everything.

## 2. Result

| | count: powers | count: points |
|---|---|---|
| n = 1 | **φ(ω, 0)** | ω^ω |
| n = 2 | between Γ₀ and φ(ω⁵, 0, 0) | φ(ω, ω) |
| n | between ϑ(Ω^{n−1}) and ϑ(Ω^{n−1}·ω^{n²+1}) | |
| supremum over n | **ϑ(Ω^ω), the small Veblen ordinal** | the same |
| full copying | κ* [literature] | κ* |

[hand; the main step of the upper bound is `full` in Lean]. For n = 2 with powers a count of events gives φ(ω², 0, 0) [sketch].

**So the gap is there, and it is large.** No finite n is enough; even all n together stay far below the Bachmann–Howard ordinal, and full copying goes to κ*.

*Classes.* Let C₀ be the powers of ω, and for e < ε_{Ω+1} let C_e be the powers z such that for all e′ < e with parameters below z, z is a limit of points of C_{e′}. Then C_a ∋ ω^{ω^a} first; min C_Ω = ε₀; min C_{Ω·a} = φ(a, 0); min C_{Ω²} = Γ₀; in general min C_{Ω·f} is ϑ(f) [standard for such iterated limits; I compared the small cases only]. The table comes from: κ_n lies in C_e for all e < Ωⁿ, and each point of C_o is already a point that reaches everything, where o is the type of the set of pictures in section 3.

## 3. The upper bound: pictures with n places are well-quasi-ordered

A *picture* with m ≤ n powers g₁ < … < g_m says for each i how far gᵢ reaches: gᵢ ≤ⁿ rᵢ, where rᵢ = g_m·k_m + … + g₁·k₁ + a, with a parameter a. So a picture is m entries, each from a well-order of type Ω·ω^m. Smaller entries are a weaker demand. **Q_n is a finite union of finite products of well-orders**, so it is a well-quasi-order, of type at most Ωⁿ·ω^{n²} + (smaller terms), which is below Ωⁿ·ω^{n²+1}.

> **Theorem** (`full`) [Lean, for any base with the five properties listed there]. Suppose the pictures are well-quasi-ordered. Give each lower set D of pictures a class C(D), such that a point of C(D) is a limit of points of C(D′) for all smaller D′ given by parameters below it. Then a point of the last class has seen every picture, below it and beyond each smaller point.

*Proof.* Let S(α) be what α has seen. Show: if α ∈ C(D) has not seen everything, S(α) is not a proper part of D. Suppose it is. The pictures that α has not seen have one common bound ξ < α, beyond which none of their minimal ones occurs below α (`one_bound`; here the well-quasi-order is used). So S(α) is given by parameters ≤ ξ, and α is a limit of points α′ ∈ C(S(α)).
(a) Some such α′ > ξ loses below α. It loses with a picture π that it has not seen; π occurs below α beyond ξ, so π ∈ S(α). Thus S(α′) is a proper part of S(α), and α′ ∈ C(S(α)). This is the same situation with a smaller set. Lower sets of a well-quasi-order do not descend for ever.
(b) All such α′ resemble α. Then they resemble each other, and n of them in a row are the strongest picture. It implies all others, so α has seen everything. ∎

*The five properties for ≤ⁿ over 0, +* [hand]. The one that needs a proof is `lose`. Let a be a power, a ≤ⁿ b false, b least. Take a closed Z below b with at most n powers from a on and without a copy; let rᵢ be the last point of Z that gᵢ reaches. This picture occurs below b. If it occurred below a beyond every point, take ξ above the parameters and above the losses of those parameters that do not reach a. A copy of the picture beyond ξ gives a covering of Z. Parameters that reach a also reach all points of Z, since a ≤ⁿ γ for all γ < b. So the least covering that keeps the parameters is exact, against the choice of Z. The property `chain`: points c₁ < … < c_n that reach the next power c_{n+1} reach all sums c_n·k + ….

*n = 1.* Q₁ is one well-order of type Ω·ω, and conversely g ≤¹ g·(k + 1) + a holds exactly in C_{Ω·k + a}. So κ₁ is the least point that is a limit of C_{Ω·k} for each k: φ(ω, 0).

## 4. The lower bound: n nested places give Ωⁿ

For parameters b₁, b₂, … below g define, with E = a least point:

- W₁(b₁): g ≤ⁿ g + b₁. — E(b₁; g) := u + b₁ + 1 for the least u > g in W₁(b₁).
- W_{j+1}(b₁, …, b_{j+1}): g ≤ⁿ E(b₁, …, b_j; g) + b_{j+1}. — E(b₁, …, b_{j+1}; g) := the least s such that some u > g is in W_{j+1}(b₁, …, b_{j+1}) and E(b₁, …, b_j; u) + b_{j+1} < s.

> **Lemma.** Let j ≤ n, b′ before b in the lexicographic order, all parameters below g, g ∈ W_j(b). Then g is a limit of points of W_j(b′), together with all witnesses for this.

*Proof* by induction on j. If b and b′ differ only at the end, E is the same and the end is smaller. If they differ before, the witness u for b is by induction a limit of witnesses for b′, so E(b′; g) and what is added to it lie below u. In both cases g reaches past the whole configuration for b′. This is a closed set with j powers. Its copy below g has all relations that are needed, and the least points E of the copy can only be smaller. ∎

So W_n(b₁, …, b_n) ⊆ C_e with e = Ω^{n−1}·b₁ + … + b_n. The point κ_n is in all these classes with parameters below it, so κ_n ∈ C_{Ωⁿ}. ∎ With the other count each configuration needs a bounded number of points for each place, so the supremum is the same.

*Points, n = 1, 2.* With one point only {g} can be copied: limits of powers reach everything, ω^ω. With two points the closed sets are {g, g·k + a} and {g, u}. The first kind gives C_{Ω·ω} as above; the pair g ≤ g·ω asks once more for a limit: φ(ω, ω).

## 5. What in the base decides

**Bounded copying gives, roughly, ϑ(type of the pictures with n places), and nothing more.** The base enters only through the number of terms in n generators:

| Base | terms in n generators over Ω | supremum over n | full copying |
|---|---|---|---|
| order alone | finitely many pictures, no parameters are seen | ω^ω | ε₀ |
| 0, + | Ω·ωⁿ | ϑ(Ω^ω) | κ* |
| 0, +, ω^x | ε_{Ω+n} | ϑ(ε_{Ω+ω}) [sketch]; n = 1: the Bachmann–Howard ordinal [hand, as for n = 1 above] | κ* [literature: further arithmetic does not change it] |

The last two lines show the point: with full copying ω^x adds nothing to +, with bounded copying it adds much. *Unbounded copying makes the terms itself; bounded copying has only those that the base gives.* The reach of a point is a term in later points, whose reaches are terms again. For ≤ⁿ this nesting is cut off after n places, and a point that has seen all fillings of n places has nothing left to see. In the lower bound of region L (`tower`) the number of copied points grows with the term.

**Why the systems of lane B behave differently** [comparison, not a theorem]. There a limit bounds how far one climbs from parent to parent, not how many letters are copied: the block is as long as it likes, and it is copied as often as one likes. There is also no last state "everything seen": each call has its own block. In ≤ⁿ the number of places is bounded, and there is such a state. So the matching question for ≤₁ is a bound on the length of ≤₁-chains in the copied sets, with any number of points. Over the order alone this gives for length h a tower of h letters ω (ω, ω^ω, ω^(ω^ω), …) [sketch]. The supremum is then ε₀, the full place, but still no finite h is enough.

## 6. Sharpness over the order alone [Lean: `RoadFoothillsSharp`]

> **Theorem** (`head_all`). For ≤ⁿ over the order alone, a point that begins a chain x <₁ x₁ <₁ … <₁ x_n of n steps resembles every later point.

*Proof.* Below the beginning of a chain of d ≤ n steps there are chains of d points beyond every point (`chains`, induction on d: take such a chain between x and x₁, add x, and copy it below x). A chain of n points covers every picture with n points. A covering beyond every point gives an exact copy that keeps the parameters (`from_covering`). ∎ This proof does not use the numbers s(n) of `NOTE.md`, section 3.

> **Corollary** (`sharp`). A chain of n + 1 points and then a point that its first point does not reach: this picture does not occur.

So "copying n points is exactly right for pictures with n + 1 points" is now in Lean, both halves. The formula ω^{s(n)} is still by hand.

## For the log
- 08:09–08:35. No safeguard stop. Lean: `RoadFoothillsSlots` (`full`, `one_bound`, `lower_wf`), `RoadFoothillsSharp` (`sharp`, `head_all`, `from_covering`).
- By hand only: the five properties for ≤ⁿ over 0, +; the lemma of section 4; the comparison of the classes C_e with ϑ, for which I used the standard rule and small cases.
- Region R or others may use `full`: it is stated for any linear order with a resemblance and any well-quasi-ordered set of pictures with parameters.
