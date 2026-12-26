# Foothills L, seventh climb: a rule strictly between

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l7`. Everything here is [hand], without a second reader, except where a Lean name is given. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Terms as in `NOTE-4.md` and `NOTE-5.md`; κ* = the ordinal of Π¹₁-CA₀; BH = the Bachmann–Howard ordinal ϑ(ε_{Ω+1}); *power* = power of ω, at least ω.

**The class.** p(x, y) = y + t(x) for powers y and x < y, where t(x) is read off the normal form of x: a sum of summands of x, chosen by the type of x alone. Examples: t(x) = x; the last summand; x without its first summand.

**Result.** The guess "small or at least κ*" (outpost 18) is false. In this class occur:

| t | Place | |
|---|---|---|
| t(x) finite for all x | ≤ ε₁ | section 1 |
| **M: t(c·2 + r) = r for a power c and r < c, and t(x) = 0 for all other x** | **= BH** | section 3 |
| x without its first summand; the last summand; x itself | ≥ κ* | section 2, `NOTE-6.md`, `NOTE-4.md` |

**The reason.** Call t(x) the *label* that x carries. A later y shows labels, in their order. What decides is whether ≤₁ can tie labels to *positions*, that is, say by finitely many points "this label is at least as large as that point z". If it can, a point z can lose at a label ≥ z; the loss is then a term with z itself as a parameter, and collapses nest. If it cannot, each point z loses only at labels < z, and there is one collapse only.

## 1. No infinite label: at most ε₁

> **Block lemma.** Let E = {e_λ} be closed and unbounded, its points recognizable by P. Let P join points of different blocks [e_λ, e_{λ+1}) only so that the lower point x counts by one of countably many colours, each present in all later blocks. Suppose that from λ₀ on each block has a set T_λ of *tame* points, e_λ ∈ T_λ, all of the same type τ and isomorphic for P, colours and the relation ≤₁ inside blocks, and that every finite set in a block can be lowered into T_λ (a copy, no point higher, tame points fixed). Let D > λ₀ be the next ε-number after τ. Then e_D ≤₁ ∞.

*Proof.* This is `NOTE-3.md`, section 4, with tame points for positions.
(1) A point inside a block does not reach beyond the end, as e_λ is a parameter.
(2) For ν > 0, whether e_{μ+ν} reaches the κ-th tame point of block μ + ν′ does not depend on μ: take e_μ as a parameter, and lower all other points.
(3) If ω^{τν+κ} divides μ, then e_μ reaches the κ-th tame point of block μ + ν. Induction on τν + κ: lower a finite q before that point; its last point has a number σ < τν + κ; there are μ′ < μ, as large as we like, divisible by ω^σ; shift q from μ to μ′. The relations are right by the induction hypothesis for e_μ and e_{μ′}, and by (2) for the other points.
(4) Call e_λ long if it reaches e_{λ+ν} for all ν < D. All e_{Dη}, η > 0, are long by (3). Every long point is ≤₁ ∞, by the induction in `NOTE-3.md`, section 4, (iii). ∎

*Check:* for the map ω^x the blocks lie between ε-numbers, τ = ε₀·ω, D = ε₁, and the lemma gives ε_{ε₁}, the exact value of `NOTE-2.md`.

> **Theorem 1.** If t(x) is finite for all x, the place is at most ε₁.

*Proof.* Blocks [ω^λ, ω^{λ+1}), colour of x: the number t(x). Inside a block ≤₁ is that of the order alone, since y is a power. Tame: h·k + r with r < ε₀·ω^ω. Lowering: keep the summands < ε₀ of r, and send the finitely many powers ≥ ε₀ that occur, in their order, to ω^{ε₀}, ω^{ε₀+1}, …. This keeps types, so colours; and it keeps multiples of ε₀ and the remainders, so the rule for the order alone (`NOTE-5.md`, 4.1). Here τ < ε₁, λ₀ = ε₀ + ω, D = ε₁, and ω^{ε₁} = ε₁. ∎

**Addition between ε-numbers** (the test case; `NOTE-6.md`, section 3) [hand, sketch]. In a block no power reaches z·2, so each loss is z + x with a parameter x < z. The names of `NOTE-4.md` then use only the parameters in the first piece [e, e·ω). These can be lowered to e + s, s < ε₀·ω, and all names have values in each block from [ε₀, ε₁) on. So τ ≤ ε₁, D ≤ ε₂, and the place is at most ε_{ε₂}. Not checked: that lowering keeps the free points between the values z + x in order; I expect no difficulty.

## 2. Labels tied to positions: at least κ*

> **Theorem 2.** Let t(x) be x without its first summand. Then the place is at least κ*. [`Show.tower_abs` in Lean, the rest by hand]

Neither `tower_show` nor `tower_on` applies: p falls when x passes to the next power, and p(h, y) = y for all powers h.

*Proof.* In the block of h the points h + r, r < h, are values p(x, h): take a power c with c ≤ r < c·ω (or any c < h if r = 0) and x = c + r < h. So they are fixed by parameters and have no relations (h itself aside). Hence
 (∗) *if a is no power and a ≤₁ a + 1, then a ≥ h·2 for its leading power h, so t(a) ≥ h.*
This is the tie. Let Q(x, μ, v) say: there are a power d ≥ x and a point a with d < a, a + 1 < μ, a no power, a ≤₁ a + 1, v = p(a, μ). By (∗) then t(a) ≥ d ≥ x. I check the hypotheses of `tower_abs` for Q.
- *Copies keep Q*: all witnesses are below v, and copies keep "power" (p(0, d) = d) and "no power" (p(0, a) = a does not hold).
- *New*: let x < z, let z reach beyond such a configuration for z, and let v′ = p(a′, μ₂), t(a′) ≥ z. A copy below z, above x, gives d₀, a₀ < z with x < d₀. Now t(a₀) ≤ a₀ < z ≤ t(a′). So p(a₀, μ₂) < v′.
- *Existence*: a = h·2 for any limit power h; and points ≤₁ ∞ exist beyond every point. ∎

## 3. The rule M

p(c·2 + r, h) = h + r for powers c < h and r < c; p(x, h) = h for all other x < h. The points c·2 + r with r > 0 are the *codes*, r is the label.

> **Theorem 3.** The place for M is the Bachmann–Howard ordinal.

**3.1 The points of a block.** Let h be a power, Λ(h) the supremum of the powers below h.
- *Values* h + r, 0 < r < Λ(h). Each has a code below h. So it is fixed by parameters and has no relations.
- *Free points*: all from h + Λ(h) to h·ω. The codes h·2 + r are among them. As no y lies in this zone, ≤₁ there is that of the order alone, cut off at h·ω.

Compare section 2: there the free points carry labels ≥ h. Here the first free points h + s, s ≥ Λ(h), carry none, and a code h·2 + r is free whether its label r is large or small. So nothing seen at a code tells whether r is new.

**3.2 Names.** As in `NOTE-4.md`, section 3, with labels as parameters of a second sort. Over a power c: powers are c, the i-th power after z, or z = ⟨γ, b⟩, the least power above b that reaches γ[z], where γ = ℓ(z) is named over z; further, values g + s with label s; codes g·2 + r with label r; other free points by their position, tame below ε₀·ω. Points below c matter only through the labels that they carry.

> **Lemma.** Order, P and ≤₁ of named points depend only on the names and on the order of the labels (and, for codes in one block, on their relation as positions: remainder below ε₀, order of the multiples of ε₀).

> **Lowering of labels.** Let γ = ℓ(z). Then all labels in the name of γ over z are smaller than z.

*Proof.* Let r ⊂ [z, γ] be finite, γ ∈ r, closed under parts of names. Send the labels ≥ z that occur, in order, to labels below z that lie above all others that occur and above any given parameter. The names stay meaningful: a label is only required to be smaller than the power of its code, and it became smaller. By the lemma for the part above z, the result r̃ is a copy of r. If a label in the name of γ was moved, then γ̃ < γ, since names are monotone in their labels. So z ≤₁ γ copies r̃ below z; as r was arbitrary, z reaches γ + 1. ∎

For y + x this proof breaks down at the one point where it should: there the label z is p(z, y), seen together with the point z, and cannot be moved without z.

*Proof of the lemma.* By the steps (i)–(v) of `NOTE-4.md`, by the same induction, together with the lowering of labels.
(i) Copies are not lower than values: labels in γ are < z, so they have codes below z, which are parameters; the copy of g + s is g′ + s. Powers and free points as before.
(ii) as before.
(iii) z a limit of zⱼ that reach γ[zⱼ]: a finite r ⊂ [z, γ[z]] may contain codes with labels ≥ z; lower them first to labels < zⱼ above those of the parameters.
(iv), (v) as before; they use only the order of the labels. ∎

With the lemma, section 4 of `NOTE-4.md` applies: the points in all K_m are ≤₁ ∞, and the place is the supremum of the named points over ε₀, as they get their names there. (In a finite set over k₁ < … < k_n lower the labels ≥ k₁ first.)

**3.3 The size of the names over z.** Let the labels be ordinals < Ω, and give each name γ over z an ordinal o(γ). For powers g the index I(g): I(z) = 0; the next power after g has the index I(g) + 1; I(⟨γ′, b′⟩) = the least multiple of ω^{o(γ′)} above the index of the power ≤ b′. Not each free point can be a loss: by the closing lemma all free points up to it must lose before it or at it. Let δ ≤ ε₀ be the type of the positions that can (they are below ε₀, `NOTE-5.md`, 4.1 (b)), and τ = Ω + δ:

 o(g + s) = τ·I(g) + s for a label s; o(g, the κ-th such free position) = τ·I(g) + Ω + κ, κ < δ.

> **Claim.** o is increasing, and the indices of names are exactly the ordinals below ε_{Ω+1}.

*Proof.* Increasing: compare z₁ = ⟨γ₁, b₁⟩ and z₂ = ⟨γ₂, b₂⟩ by rule (iv). If b₁ ≥ z₂, then I(z₁) > I(z₂). Otherwise, if b₂ < z₁ too and γ₁ < γ₂, then I(z₂) is a multiple of ω^{o(γ₂)}, so a limit of multiples of ω^{o(γ₁)}, and it lies above b₁; so I(z₁) < I(z₂). If γ₁ = γ₂, the two are equal. *All ordinals occur:* let ν = ω^{x₁} + … + ω^{x_k} < ε_{Ω+1}, and x_k = τ·ν′ + κ with κ < τ. Then ν′ < ν: this is clear if x_k < ν; and if x_k = ν, then ν is an ε-number ≤ Ω, and ν′ = 0. So ν′ has a name by induction, so x_k = o(γ′) for some γ′, and ν is the least multiple of ω^{x_k} above the index of the rest. ∎

(Codes with labels < z in the name add nothing, as the same labels have codes below z. So o need not be given for them.)

**3.4 At most BH.** Translate names over ε₀ by tr(⟨γ, b⟩) = ϑ(Ω·(1 + o(γ)) + tr(b)), with each label s in o(γ) replaced by tr(s); b is chosen at least as large as all labels of γ, b < z. Sums and factors as in `NOTE-4.md`, section 5. The proof there shows that tr is increasing: if z₁ < z₂ and z₁ > b₂, then γ₁ < γ₂, so the first argument is smaller, and its countable components are at most tr(b₁) < tr(z₂). All arguments are below ε_{Ω+1}. So the place is at most ϑ(ε_{Ω+1}).

**3.5 At least BH.** Let α ≤₁ ∞. Then α is an ε-number. For β < ε_{Ω+1} let γ_β be the name with o(γ_β) = β, by 3.3; its labels are the countable components of β, or are built from them. By recursion let v(ϑ(β)) be the least power z above all v(ξ), ξ a component of β, that reaches γ_β[z] with the labels v(ξ). It exists below α: α reaches γ_β[α] + 1, and a copy of the closure of γ_β[α] below α is, by (i), not lower than the value. If ϑ(β₁) < ϑ(β₂) because β₁ < β₂ and the components of β₁ are smaller than ϑ(β₂), rule (iv) gives v(ϑ(β₁)) < v(ϑ(β₂)). If ϑ(β₁) ≤ a component of β₂, it is clear. So v is increasing, and α ≥ BH. ∎

**Added later.** The lowering of labels is in Lean for a variant of M, on named points and with marks at the ends of the free points (`../T/NOTE-2.md`; `lowering`, `lower_labels`). For M itself it remains by hand.

**Added later (third climb of T).** 3.5 has a gap: different γ can have the same least power (if a power g reaches g + s, then who reaches g reaches g + s), so v need not be increasing, and in 3.3 the ordinals are indices of names, not all of losses. The statement of 3.5 stands: `rank_M` proves in Lean that α is at least the rank of the word 0 3 (`../T/NOTE-3.md`, section 1).

**What could be wrong.** The whole weight lies on the lowering of labels, that is, on the statement that ≤₁ gives no tie in M. I looked for ties of the kinds that occur elsewhere: a free point that carries a new label (section 2), a point that reaches the end of its block, a power that loses at a given label (this ties a label from above only: it is < z). The lemma says that there are no others. It is the part to check first.

## 4. A free crossing alone decides nothing

A free crossing is a value p(x, y) that is new against some x′, with y movable away while x and x′ stay.
- **M has free crossings, and so has x without its first summand.** One gives BH, the other at least κ*. So the notion does not separate them; the tie does.
- If p may be undefined, a crossing can even come too late to matter. Let P(c, h + m, h·2) hold for powers c < m < h, and nothing else but the marks P(0, h, h). Then the cut that m makes among the smaller powers is seen only when h·2 is there, and by then for all m at once. No point loses at a single m. I expect a small place by the block lemma [sketch].

**In this class, then:** t finite: ≤ ε₁ [hand]. t infinite for some type: at least BH in all examples, and at least κ* whenever there is a tie. I have no proof that BH and "≥ κ*" are the only possibilities.

## 5. Whether more lies between

In M the label is tied to nothing. One can imagine labels that are tied to positions through a fixed number of steps only. The natural guess for their places would be the ordinals with n collapses, ϑ₀(ε_{Ω_n+1}), n = 1, 2, 3, …, whose supremum is κ*. I have no example for n = 2. (Outpost 20.)

## For the log

26 December 2026, foothills L, seventh climb (lane E). **A uniform rule strictly between** [hand, no second reader]: p(c·2 + r, y) = y + r for powers c < y and r < c, p(x, y) = y for other x. Its least α ≤₁ ∞ is the Bachmann–Howard ordinal. So the dichotomy "small or at least the ordinal of Π¹₁-CA₀" fails for rules read off normal forms. What decides is whether ≤₁ ties the shown label to a position: with a tie (x without its first summand) the place is at least the ordinal of Π¹₁-CA₀ [Lean + hand]. If all labels are finite, it is at most ε₁ [hand]. Region closed with a table in `PROGRAMME.md`. Orders 2 and 3, E and I not treated.
