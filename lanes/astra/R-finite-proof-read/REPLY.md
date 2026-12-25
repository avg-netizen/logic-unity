Reader: OpenAI GPT-6 (Codex).  
Seen before: No prior involvement with this project. I have not seen the formal version or the earlier notes. I read only REQUEST.md and PROOF.md, including all 18 sections of the latter.  
Time spent: Approximately 3 minutes on the reading, reconstruction and computations, before writing this report.

**Overall verdict: complete after the repairs listed below.** I found no counterexample to either theorem. I reconstructed the new argument in section 10, including its four simultaneous assertions. My reservations concern some implicit inductions and the precise presentation of induction with a sequence given as a set in RCA₀.

## Item 1, totality: right

Uses sections 1.1–1.2 and the definitions in sections 2–5.

**Lemma 1.3.** Here is my reconstruction, using a slightly different arrangement of the tables.

Fix \(x\), and put \(N=|x|\), where the bars denote the measure of the lemma. Construct finite sets
\[
C_0=\{x\},\qquad C_{j+1}=C_j\cup\bigcup_{y\in C_j}S(y).
\]
After \(N\) steps \(C_N\) is closed under \(S\). Indeed, every element reached by a path of length \(j\) has measure at most \(N-j\), by induction on \(j\). No path of length \(N+1\) exists.

On this finite set build a table in \(N+1\) rounds, adding in round \(r\) all entries of measure \(r\), starting with \(r=0\). When adding an entry \(y\), all entries needed by \(h\) are already present. Finite-set iteration, table restriction and the construction of each round are primitive recursive. The table entry for \(x\) defines a primitive recursive function \(F(x)\).

For two starting points, induct on \(r\) to show agreement on their common entries of measure at most \(r\). Every dependency of a common entry belongs to both finite sets. This proves the defining equation for \(F\) by comparing the table starting at \(x\) with each table starting at \(y\in S(x)\).

For uniqueness against an arbitrary solution \(G\), use strong induction on \(r\) with the formula
\[
\forall z\,\forall b\,
 ((|z|=r\land G(z,b))\longrightarrow b=F(z)),
\]
where \(G(z,b)\) denotes graph membership. This is a Π⁰₁ formula relative to the graph. Restriction to \(S(z)\) agrees by the induction hypothesis. This establishes uniqueness.

The proof printed in 1.3 works as well. In particular, the fact that a given argument can occur at several levels introduces no problem. Agreement must cover pairs of levels, as the text specifies.

**The recursion table in section 6.** I checked the following rows.

| Function | Check of recursive calls and measure |
|---|---|
| Object recognition, normal form, sortedness | Proper constituents have smaller codes. Syntactic recognition can precede normal-form recognition. The raw comparison procedures do not require the latter tests. |
| Notation order | Both \((e,f)\) and \((r,s)\) have smaller total code. |
| Notation addition | Only \(r\) is recursive for fixed second argument. The insertion procedure is explicit. |
| Comparator | All recursive pairs are accounted for, as detailed below. |
| \(x\oplus y\) | The first argument loses its first term. |
| live, cnf, sel, items, sum_E, base letters | All script calls are on immediate constituents. Other computations use previously defined functions. |
| process | The items construction removes the dependence of a recursive argument on a recursively obtained value. Iteration of step is ordinary primitive recursion. |
| app | The same items construction works, changing the step function. |
| read | The word becomes shorter by one entry, regardless of the increase in \(d\). |
| \(p\langle n\rangle\) | Raise uses its child. A move uses its two operands and each kid. All have smaller source codes. |
| Embedding | The right-hand tree loses its outer constructor in every recursive call. The left-hand tree either stays fixed or becomes a component. |
| tidy | Recursive calls on operands, the sum, its atoms and its rest all decrease the object code. The comparisons of the results are already available. |
| \(v^{(k)}\) | Ordinary recursion on \(k\). |
| pw | The exponent and remainder are smaller notations. Repetition is the preceding recursion. |
| digits | The rest of the sum is smaller regardless of the increase in \(i\). |
| real | Both operands and every atom of the sum are smaller expressions. |
| \(T_k\) | The level decreases. Intermediate row numbers are computed from the previous value. |
| Iterated raise and iterated \(g\) | Ordinary recursion on the iteration count. |
| Symbol occurrence | Recursive calls on tree components. |
| \(R_k\) | Same source calls as expression formation. |
| Blocks of 5.3 | Ordinary left-to-right iteration, storing earlier block lengths. The convention for \(l>r\) makes the operation total even on unscoped words. |
| D | The first argument decreases. The finite call set in 6.2 suffices. |
| St | Every recursive call is on a proper final part of the tape. |
| \(\nu,\varepsilon\) | The first uses \(k-1\), the second the exponent and remainder. |
| \(\tau,\sigma\) | Mutual recursion on the underlying object code. The atom and rest calls in \(\sigma\) decrease that code. |
| legal, sk, skeleton renaming | Proper constituents suffice. |
| orderly, printable, reduced | Proper constituents suffice, with changed stage parameters where indicated. Sortedness and comparison are already available. |

For the comparator, the move/move calls, written out, are
\[
(p,p'),\ (q,q'),\ (c,c'),
\]
and the possible scan calls
\[
(p,v),\ (q,v),\ (a,v),\
(p',u),\ (q',u),\ (a',u).
\]
The atom calls are present only when the relevant first term has an atom. For sums, the calls are on the two first atoms when both exist, and on the two rests. Comparison of exponents uses the earlier notation order. Term comparison can be expanded inline here, as the table does. Every displayed pair has smaller total code. In particular, the identity involving the singleton sum in 2.3 need never be used as a recursive call.

For 6.1, folding a concatenation of two lists of items equals folding the first and then folding the second starting with the first result. Induction on the first list, universally quantifying its starting accumulator, proves this.

For 6.2, deleting initial rows gives a smaller list code, cutting off final rows cannot increase it, and each entry of either undoing map is at most the old entry. Row labels and list lengths are unchanged by the maps. Thus every \(Y'\) in both M and St has code at most \(P\). This remains true through arbitrarily many recursive stream calls since their tapes are successive final parts.

For 6.3, the table can be treated as a fixed parameter during stream evaluation. A link consumes one row. A kid consumes \(\lambda+n\), with \(\lambda\ge2\), and a possible choice has \(\lambda+n\le|V|\). The possible recursive arguments listed in 6.3 therefore suffice even before the individual choices have been evaluated. For a standalone stream on arbitrary \(V\), one can obtain the requisite table by taking the initial bound to be the code of \(V\).

I found no circular definition of a primitive recursive function.

## Item 2, notations: right

Uses item 1 and 2.1.

**7.1.** Lexicographic comparison is linear. For transitivity use the sum of three codes, and for reversal and equality use the sum of two. In the equal-exponent case the coefficient comparison is numerical, followed by the smaller remainder comparison. Normal form is unnecessary for these properties.

**7.2.** Insertion preserves normal form. In the equal-exponent case the existing remainder has leading exponent below the retained exponent. In the greater-exponent case the whole old notation is a permissible remainder. The smaller-exponent case changes nothing.

For the two insertion identities I split according to whether the existing leading exponent is below, equal to, or above the exponent being inserted. The identities also hold with empty existing notation. They give
\[
\operatorname{ins}(e,n,x)+c
=\operatorname{ins}(e,n,x+c).
\]
Induction on the first summand now gives associativity.

The right identity needs normal form, specifically \(\operatorname{ins}(e,n,r)=\omega^e n+r\) for the actual remainder \(r\). Left identity is definitional. Closure under the notation operation \(\odot\) follows from closure of addition.

**7.3.** The remainder is smaller by its leading exponent, using normal form, or because it is zero. For the exponent inequality, if \(e=\omega^g m+s\), the induction hypothesis gives \(g<e\), so comparison of leading exponents gives \(e<\omega^e n+r\). The zero case is immediate. Nonvanishing of addition follows because insertion with a positive coefficient never returns zero.

**7.4.** For zero arguments the identities follow from the clauses and the additive identities. For a nonzero first argument with leading exponent \(h\) and two nonzero subsequent arguments, the associativity identity reduces to
\[
(h+e)+f=h+(e+f).
\]
Nonvanishing of a sum is used here. The other three identities follow directly. There is no additional use of normal form beyond the earlier laws.

**7.5.** Equal-exponent insertion adds coefficients. Appending the actual remainder preserves the leading term because the remainder is zero or has smaller leading exponent. For the repetition calculation one can take the zero-fold sum to be zero.

**7.6.** Structural induction on scripts. The concatenation case uses nonvanishing of addition. The power case uses nonvanishing of \(\odot\), independent of the exponent script's liveness.

## Item 3, comparator: right

Uses items 1–2 and definitions 2.2–2.3.

**8.1.** The reversed comparison has the reversed result, by simultaneous induction for expressions, terms and sums. In a move comparison with unequal keys the same scan occurs on the two sides with opposite signs. Equal keys reduce to the smaller sum comparison. Reflexivity in the sense of \(\equiv\) follows.

**8.2.** I obtain both characterizations (i) and (ii) as stated. In particular the exceptional equality at the second scan requires an empty sum. The exceptional equality at the third scan requires exactly one term with exponent zero. Neither depends on literal equality between the atom and the comparison target.

**8.3.** Write \(H(A,B)\) for the induction hypothesis of the scan lemma at that ordered pair. Its two useful consequences are
\[
A<B\ \Longrightarrow\ s_1(A;B)={<},
\qquad
A\le B\ \Longrightarrow\ s_1(A;B)\ne{>}.
\]
The first argument here is a move.

For a seed target the conclusion follows directly. For two moves I reconstructed the following cases.

### D1

| Reason for \(s_1(u;v)={>}\) | Witness and induction instance | What follows for parts \(z\) of \(v\) |
|---|---|---|
| \(p\not<v\) | \(y=p\), \(H(v,p)\) | \(z\le p\). The first scan of \(u\) against \(z\) is \(>\). |
| \(p<v,\ q>v\) | \(y=q\), \(H(v,q)\) | \(z<q\). The second scan is \(>\). |
| \(p<v,\ q\equiv v,\ c\ne[]\) | \(y=q\), \(H(v,q)\) | \(z\le q\). The second scan is \(>\), including equality because \(c\ne[]\). |
| \(p<v,\ q<v,\ a>v\) | \(y=a\), \(H(v,a)\) | \(z<a\). The third scan is \(>\). The second scan is also \(>\) in all its cases. |
| \(p<v,\ q<v,\ a\equiv v,\ c\ne[(a,0)]\) | \(y=a\), \(H(v,a)\) | \(z\le a\). The third scan is \(>\), including equality. The second scan is again \(>\). |

In every row the first scan against \(z\) is \(>\), including when it stops before reaching the scan mentioned in the table. Apply \(H(u,z)\) for each of \(z=p',q',a'\) that exists. This gives \(z<u\), hence \(s_1(v;u)={<}\) by 8.2(i).

No chaining of two comparator inequalities is involved.

### D2

There are exactly two cases.

* \(p<v,\ q\equiv v,\ c=[]\). Take \(y=q\). For \(z<q\) the second scan is \(>\). For \(z\equiv q\) it is \(\equiv\). Thus the first scan is \(>\) in the former case and non-strictly above or equal in the latter.
* \(p<v,\ q<v,\ c=[(a,0)],\ a\equiv v\). Take \(y=a\). For \(z<a\) the third scan is \(>\). For \(z\equiv a\) it is \(\equiv\). Since \(c\ne[]\), the earlier scans preserve the required conclusions.

Apply \(H(v,q)\) or \(H(v,a)\), respectively, to get 8.2(ii) for \(v,y\). Apply \(H(u,p')\), \(H(u,q')\), and \(H(u,a')\) when applicable. A strict bound against \(y\) becomes a strict bound against \(u\). An equivalence against \(y\) becomes a weak bound against \(u\).

Consequently \(p'<u\). If \(q'\equiv y\) and \(c'=[]\), then \(q'\le u\). If \(q'<y\), then \(q'<u\), and the first atom, when present, is strictly below \(u\) or weakly below it with the singleton-zero exception. This is exactly sufficient for \(s_1(v;u)\ne{>}\).

### Conclusion of 8.3

Put \(r=s_1(u;v)\), with \(r\in\{{>},\equiv\}\).

| Case | Reconstruction |
|---|---|
| \(n<n'\) | The comparator returns \(r\) itself. |
| \(n>n'\) | D1 gives the reversed strict result. D2 excludes the reversed wrong strict result. |
| Equal stages, \(p>p'\) | Apply D1 or D2, then 8.2 to pass from the first to the second reversed scan. |
| Equal stages, \(p<p'\) | \(H(v,p)\) applies because \(s_1(v;p)={>}\). Hence \(p<v\), and the second scan equals \(r\). |
| Equal stages, \(p\equiv p'\) | Again \(H(v,p)\) gives \(p<v\). |
| Previous row and \(q>q'\) | D1 or D2 and 8.2 give the required result for the third reversed scan. |
| Previous equality of first operands and \(q<q'\) | \(H(v,q)\) gives \(q<v\), since \(q'>q\) forces the first scan of \(v\) against \(q\) to be \(>\). The third scan equals \(r\). |
| Equal keys, \(q\equiv q'\) | \(H(v,q)\) gives \(q\le v\), strictly if \(c'\ne[]\). |
| Equal keys and \(q\equiv v\) | Necessarily \(c'=[]\). If \(r={>}\), then \(c\ne[]\). Otherwise \(c\ge[]\) suffices. |
| Equal keys and \(q<v\) | The first term of \(c\) has an atom \(a\ge v\). If \(c'\) is empty or starts without an atom, \(c>c'\). |
| Previous row, \(a>v\), with first atom \(a'\) present | \(H(v,a)\) gives \(s_1(v;a)={<}\). Hence \(a'<a\). |
| Previous nonempty first-atom case, \(a\equiv v\) | \(H(v,a)\) gives \(s_1(v;a)\ne{>}\). Since \(c'\ne[]\), 8.2(ii) gives \(a'<a\), or \(a'\equiv a\) and \(c'=[(a',0)]\). In the latter case \(r={>}\) requires a positive first exponent or a further term in \(c\). If \(r=\equiv\), then \(c=[(a,0)]\). |

All uses of \(H\) decrease the sum of the two argument codes. I found no use of transitivity in this proof.

**8.4.** Apply 8.3 to \((u,u)\), using 8.1. The first scan cannot be \(>\). The two operand inequalities and the equality restriction follow from 8.2(ii). The sum inequality follows from the third scan and the singleton comparison identity.

**8.5.** The induction must include the strict consequences for smaller triples, or derive them using the weak assertion for all permutations of smaller triples. Those permutations have the same smaller total code.

In case 1, the reversed scan supplies a part \(y\) of \(v\) with \(u\le y\). The comparison \(v\le w\) and 8.3 bound \(y\) by \(w\). Apply the hypothesis to \((u,y,w)\).

In case 2, the analogous part belongs to \(w\). Apply the hypothesis to \((u,v,y)\). The resulting \(u\le y\) excludes a strict first scan of \(w\) against \(u\), whence 8.3 excludes \(w<u\).

In case 3, transfer the bounds on the parts of \(u\) from \(v\) to \(w\) using the smaller triples \((p,v,w),(q,v,w),(a,v,w)\). The two exceptional equality conditions are preserved in the weak form needed by 8.2(ii). For equal stages use the smaller triple of first operands and its permutations. If the endpoints are equivalent, all three first operands are equivalent. Repeat for the second operands. If both operand triples tie, use the smaller triple of sums.

For sums the first-term comparison is transitive by the smaller atom triples and 7.1. Ties reduce to the rests. The cases involving absent atoms follow from the fixed precedence of absent atoms.

**8.6.** By 8.4 and transitivity, \(p<v,\ q\le v,\ c\le[(v,0)]\). If \(q\equiv v\), then \(q'\equiv v\), forcing \(c'=[]\) and consequently \(c=[]\). All three forward scans are therefore different from \(>\). The hypotheses on the keys exclude all reversed branches. This proves monotonicity.

## Item 4, sums and trees: right with a gap

Uses items 1–3 and section 1.4.

The gap concerns a small auxiliary induction in 10.3, also used in 13.2. The tree argument itself is right.

**1.4(1).** Induct on the target tree, universally quantifying the source. For descent into a component use the hypothesis there. For a componentwise embedding a root occurrence is matched by the same symbol, and a lower occurrence is handled by the component hypothesis. This works for each symbol.

**1.4(2).** Induct on \(b\), for all \(a\). With no leading target \(g\), retain all \(a\). In the successor case either the source already embeds in the lower target, or the outer \(g\)'s match and one source \(g\) is consumed. In the latter case the hypothesis applied to \(a-1,b\) gives \(a-1\le a'+b\), as required.

**9.1.** For a nonempty sorted sum with a nonempty rest, either the second term is strictly smaller than the first or they tie. In the tie case the result is the induction hypothesis comparing the rest of the rest with the rest.

**9.2.** The right-hand summand's first term and the old second term are the only possible first terms following a retained head. Both are bounded by that head. Multiplication produces either the same sum, the empty sum or a singleton. Script induction gives sortedness of its evaluated sum.

**9.3.** With nonempty second and third summands the first term of their sum is the greater of their two first terms, taking the earlier one on a tie. The first head is discarded on both sides if below this greater term. Otherwise it is retained on both sides, and the induction hypothesis applies to the rest. For successive multiplications the nonzero case is associativity of notation addition, with the zero and empty cases following from the definitions.

**10.1.** Neither numeral trees nor notation trees contain \(g\). Every expression tree contains \(g\), including a move with zero stage difference, because its first operand is itself an expression. A move tree contains \(f\), as does a nonempty sum tree.

**10.2(1).** Induct on \(k\). A source rooted at \(f\) cannot embed in \(c\). In \(\nu(k+1)\) descent into a component can only be into \(\nu(k)\). In a root match the last two source children must be \(c\). If the first is \(\nu(m)\), the earlier numeral assertion gives \(m\le k\). The assertion for entire numeral trees follows by writing a positive numeral as a tree rooted at \(f\).

**10.2(2).** Induct on the target notation. Descent into its coefficient tree forces the source exponent and remainder to be zero, and gives \(n-1<n'-1\). Descent into its exponent or remainder gives the desired strict bound by 7.3. A root match gives the three weak bounds on coefficient, exponent and remainder, sufficient for lexicographic comparison.

**10.2(3).** A present atom is excluded by occurrence of \(g\). Induct on the target notation for the exponent bound. Descent into the numeral tree forces exponent zero. Descent into the exponent or remainder trees uses their strict bound by the target notation. A root match compares the source exponent with the target's leading exponent, again strictly below the whole target.

**10.3.** The stage condition follows immediately by source induction, with weakening from \(n+1\) to \(n\) for raise. Sortedness follows from 9.2.

The assertion that every term of \(x\oplus y\) is a term of \(x\) or \(y\) is used here without a proof or a separate entry in the induction list. I supplied it by strengthening the induction in 9.2 to include
\[
\forall y\ \forall t\in x\oplus y\
       (t\in x\lor t\in y).
\]
For empty \(x\) or \(y\) this is immediate. A discarded head gives exactly \(y\). A retained head belongs to \(x\), and the other terms are covered by the hypothesis on the rest. This assertion holds without sortedness. The script induction in 10.3 then establishes the required provenance of every atom.

### 10.4, simultaneous induction

I used a single induction on the code of the right object. The following are the individual cases. The letters A–D refer to assertions of 10.4.

The general trivial cases are a seed on the left of A and an empty sum on the left of C or D.

| Assertion and target | Embedding case | Induction instance and conclusion |
|---|---|---|
| A, seed | Any remaining case | Impossible since a move tree contains \(f\). |
| C, seed | Any remaining case | Impossible since a nonempty sum tree contains \(f\). |
| B, empty sum | Any case | Impossible since the expression tree contains \(g\). |
| D, empty sum | Any remaining case | Impossible since the nonempty source sum tree contains \(f\). |
| A, move | First component of \(Y\) | A on \(p'\), with stages \(k,n'\), gives \(u\le p'<v\). |
| A, move | Second component | A on \(q'\), with stages \(k,n'\), gives \(u\le q'\le v\). |
| A, move | Third component | B on \(c'\), with stages \(k,n'\), gives \(u\le b\) for its first atom. By 8.4, \(b\le v\). |
| A, move | Root match | A on \(p'\), A on \(q'\), D on \(c'\), all with stages \(n,n'\). Apply 8.6. |
| C, move | First component | C on \(p'\) gives \(s\le[(p',0)]\le[(v,0)]\). |
| C, move | Second component | C on \(q'\) gives \(s\le[(q',0)]\le[(v,0)]\). |
| C, move | Third component | D on \(c'\) gives \(s\le c'\le[(v,0)]\). |
| C, move | Root match | For a present first atom, A on \(p'\) gives \(o\le p'<v\). An absent atom already gives the strict sum inequality. |
| B, nonempty sum | First component | Occurrence of \(g\) forces a present atom \(o'\). A on \(o'\) gives \(u\le o'\). |
| B, nonempty sum | Second component | Impossible by absence of \(g\) in the notation tree. |
| B, nonempty sum | Third component | B on \(r'\) gives a first atom \(b\) with \(u\le b\). Sortedness forces a present \(o'\) with \(b\le o'\). |
| B, nonempty sum | Root match | The source must be a move at stage \(i\). Its second operand tree contains \(g\) and cannot embed in the exponent tree. |
| D, nonempty sum | First component | A nonempty sum tree contains \(f\), so \(o'\) is present. C on \(o'\) gives \(s\le[(o',0)]\le t\). |
| D, nonempty sum | Second component | By 10.2(3), the first source atom is absent and \(e<e'\). Hence \(s<t\). |
| D, nonempty sum | Third component | D on \(r'\) gives \(s\le r'<t\) by 9.1. |
| D, nonempty sum | Root match | An absent source atom and present target atom settle the comparison strictly. For a present source atom, occurrence of \(g\) forces a present target atom, and A on \(o'\) gives \(o\le o'\). For tied atoms or two absent atoms, use 10.2(2) on the exponents. For equal exponents use D on \(r'\). |

In C the induction instances for a move use stages \(i,n'\). In B and D for a nonempty target sum they use stages \(i,j\).

The important stage calculation in A works. Apply 1.4(2) to obtain \(a\) satisfying
\[
a\le n-i,\qquad n-i\le a+n'-j .
\]
Consequently for \(k=n-a\),
\[
i\le k\le n,\qquad k\le i+n'-j\le n'.
\]
Orderliness of \(u\) at \(k\) follows from \(k\le n\) and its unchanged children being orderly at \(n\). The remaining source tree is exactly \(\tau_k(u)\). A root match forces \(a=0\), hence \(n=k\le n'\). In C the same stripping lemma with zero initial source prefix removes the entire target prefix without changing the source.

All right objects used in these induction instances have strictly smaller codes. In particular, changing the source expression or changing its stage in A does not violate the induction measure.

**10.5.** Immediate from 10.3 and A with \(i=j=0\). No legality assumption has entered the argument.

## Item 5, part (b): right with a gap

Uses items 1, 3 and 4, together with KT(c,g,f).

The mathematical argument is right. There is a small formalization issue in the sentence in section 11 saying that the formula of induction on \(m\) is a test in the sequence \((U_n)\).

For an arbitrary sequence given by a set coding its graph, evaluation at a specified index is not literally a primitive recursive operation using a membership oracle for the graph. The search for the unique value has no given primitive recursive bound. It is Δ⁰₁ relative to the total graph.

I closed this as follows. Write \(G(n,x)\) for graph membership, set
\[
E(x)=\operatorname{canon}(\operatorname{src}(x))\langle0\rangle,
\]
and fix \(b\) with \(G(i,b)\). Induct on \(m\) with the formula
\[
\forall x\,
  \bigl(G(i+m+1,x)\longrightarrow E(x)<E(b)\bigr).
\]
This is Π⁰₁ with a test matrix relative to \(G\). The base uses the first descending comparison. In the step take the value at the intervening index by totality and apply strict transitivity from 8.5. Instantiating at \(j-i-1\) gives the contradiction with 10.5.

Equivalently, one can use induction for Δ⁰₁ formulas, which is available in RCA₀.

The only properties required here are that canon and src are total primitive recursive functions producing sources, that expression formation and tree formation are primitive recursive, and that the definition of the order compares the indicated expressions. The parser enters through src. No correctness, legality or inverse property of the parser is used. There is no substantive use of print, even of its behavior on canonical codes.

## Item 6, normal-form identities: right with a gap

Uses items 1–4, chiefly sections 7–9 and the definitions of scripts and words.

**12.1.** Induction on expressions and sums. The move with tidied constituents is equivalent to the original by applying 8.6 twice. Each possible replacement is equivalent to that move by the test selecting it. Transitivity of equivalence completes the step.

**12.2.** The induction hypotheses give reduced operands and reduced atoms throughout the sum. A replacement is already reduced. In the unreplaced case the two additional requirements for reduction are exactly the failed replacement tests.

**12.3.** For equivalent reduced moves an equality outcome from a scan would make the scanning move equivalent to its second operand or its head atom. Reduction excludes each possibility. Thus the keys tie and the sums are equivalent. The smaller-object hypotheses give literal equality of the operands and sums. Sum equivalence gives the same atom-presence status, equivalent atoms where present, equal exponents by 7.1 and equivalent rests. This proves literal equality without any assumption about sortedness.

**12.4.** Tidying replaces each term by an equivalent term, so adjacent ordering is preserved. The operands and present atoms remain printable at the required stage. The two replacements are printable at the inner stage and hence at the outer stage. The fallback seed in hd presents no difficulty.

**12.5.** Structural induction proves that selection retains exactly the indicated base letters, with exponent scripts untouched. In process, the letter being processed either disappears into an exponent or is retained because it differs from the selected letter. In the live-exponent case, the selected part occurs only in an exponent and the remaining base letters come from the complementary selection. For read, induction on the tail with threshold \(d+1\) and removal of \(d\) leaves only letters below \(d\) when the word is scoped.

**12.6.** A skeleton determines the liveness, base letters, cnf and evaluated sum by recursion, since every exponent contributes only its notation. Renaming base letters does not change cnf.

For (1), the nil and say cases are direct. In the concatenation case first transfer process on the left constituent and use the resulting skeleton equality as the accumulator hypothesis on the right constituent. In the power case equality of exponent notations gives equality of exponent liveness. Dead exponents reduce to the base. For live exponents, structural induction on the base scripts gives both selection identities because \(f(q)=j\) exactly when \(q=i\) for occurring base letters. The two selected bases have corresponding liveness and the exponents formed from them have equal cnf. Thus the same branch gives corresponding skeletons.

For (2), after deleting the word head, letters below \(d\) still map below \(j+1\), the letter \(d\) maps to \(j\), and a letter \(p>d\) maps to
\[
(j+1)+(p-(d+1)).
\]
This supplies the induction hypothesis for the tail. Every base letter of the resulting tail script occurs in the original word, so the required correspondence for (1) holds even for words that are not scoped.

**12.7.** The nil and say cases give multiplication by zero and one. Concatenation uses the two associativity identities for \(\odot\). A dead exponent reduces to the underlying script. With live exponent and live base, all base letters being \(i\) makes the selected base the whole base and its complement dead. With dead base the complement is dead and the multiplication exponent has notation zero.

Here I supplied the following omitted auxiliary fact, used explicitly in the proof as “so \(\operatorname{sum}_E(c)=[]\)”:
\[
\text{\(t\) dead}\quad\Longrightarrow\quad
\operatorname{sum}_E(t)=[].
\]
Induct on \(t\) for fixed \(E\). Nil is immediate, say is impossible, concatenation of two dead scripts gives two empty sums, and a power with dead base gives \([]\odot f=[]\). The corresponding cnf fact is 7.6. This closes both live-exponent branches of 12.7 for arbitrary accumulators.

**12.8.** In (1), a missing selected letter makes selection of that letter dead and leaves the complementary selection unchanged. The clauses therefore agree with app. For (2), induction on the appended script pushes process across the append. For a concatenation apply the hypothesis successively to the two constituents. For a live power or a say, use the direct concatenation clause with (1). For (3), the concatenation case uses associativity of both additions, and a dead exponent changes neither value.

For (4), the single-letter case is (1). With a nonempty tail, the induction hypothesis for threshold \(d+1\) applies because the specified base letters are below \(d\), hence also below \(d+1\). Assertion (2) takes process across the resulting append.

**12.9.** The shift fixes letters below \(d\) and sends \(p\ge d\) to \(d+|w|+(p-d)\). Apply 12.6(2) to the second word. Its scopedness means that the resulting base letters are all fixed by the renaming. Thus the two scripts have equal skeletons. For nonempty \(w\), assertions 12.8(4) and (3) give both required equalities. The empty case uses the two left identities. The scopedness inequality follows entry by entry.

**12.10.** The map on letters in tg sends a low letter to \(d\) and a high letter to \(d+1+(p-3)\). Applying 12.6(2) gives the first assertion, including the base-letter and cnf claims. Prepending zero and using 12.7 changes the notation to \(1\odot e=\omega^e\). For (3), the zero notation gives the empty word. For a positive notation, the exponent hypothesis and (2) give one pure block with notation \(\omega^e\). Induction on the repetition count uses 12.9 and 7.5. The remainder hypothesis and another join give the claimed full notation. Each of these constructions preserves purity.

**12.11.** For the first term, \(i<d\), and 12.10 turns its exponent word into a scoped script having only base letter \(d\) and notation \(f\). Thus 12.7 yields
\[
[(E[i],0)]\odot f=[(E[i],f)].
\]
The hypothesis on the rest applies at \(i+1\) with the same \(E,d\). Join gives the addition of this singleton and the rest. Sortedness ensures the singleton survives, including a tie. The empty-rest case is the right identity.

**12.12.** The preliminary induction gives the stage formula for repeated raises. For a printable move, \(j\ge i\), so \(i+(j\mathbin{\dot-}i)=j\). The two real operands evaluate to their original expressions and each kid evaluates to its designated atom. Apply 12.11 with \(d=|s|\) and index zero. This gives literal equality of the move, including its sum.

## Item 7, legality: right

Uses items 1 and 6's base-letter definitions, although the script identities themselves are unnecessary.

Induct on \(m\) for all \(k,P\). The seed case is legal. A successful raise uses the smaller-\(m\) hypothesis at \(k+1\). In M the two decoded operands are legal by the smaller-\(m\) hypothesis.

For the stream, fix these parameters and induct on \(V\), universally quantifying \(xs\). An empty successful stream has no events. A first link satisfies \(l<|xs|\). A first kid is decoded at the smaller \(m\), hence is legal. For a subsequent event with original index \(i+1\), the hypothesis on the smaller tape with length list \(xs++[c]\) gives
\[
l<|xs++[c]|+i=|xs|+i+1
\]
if it is a link, and legality if it is a kid.

At an initially empty length list a link at position \(i\) therefore has \(l<i\). Pack places a legal source at every kid position, including a seed at each link. Its word entry is \(i<d\) or \(d+l<d+i\). This proves scopedness and legality.

The argument requires neither uniquely successful choices nor any assertion that the parser inverts the row construction.

## Item 8, linearity: right

Uses items 1, 3, 4, 6 and 7, including the atom-provenance fact supplied under item 4.

**13.2.** Induct on the legal source for all stages. The raise case uses weakening of printability. In a move, all evaluated kids are printable at the current stage. By 12.5(3), all base letters of the read script are valid kid indices. Script induction gives a present atom from the kid list for every term of its evaluated sum. Addition introduces no new terms, and multiplication retains a present first atom whenever it produces a nonempty new singleton. Sortedness is 9.2.

**13.3.** The expression is printable at zero, and remains so after tidy. Apply 12.12 directly.

**13.4.** Irreflexivity follows from 8.1 and transitivity from 8.5. Incomparability of the two canonical codes forces equivalence of their compared expressions. By 13.1 and 13.3 these are the two tidied expressions. By 12.2 and 12.3 they are literally equal. Applying real at zero gives identical canonical sources. Their printed tapes are therefore identical, and the defining admission test for canonical codes identifies each tape with its respective printed tape. The codes are equal.

There is no assumption of injectivity of print on arbitrary sources.

**14.1.** For a legal source, 13.3 followed by 12.1 gives equivalence with the original expression. Substitution of equivalent expressions is justified by the total preorder of section 8. The embedding assertion then follows from 10.5.

I also checked 14.2. It is the finite version of the strict-transitivity induction in section 11.

## Item 9, induction formulas: right with a gap

Uses items 1–8.

The induction strengths suffice. The inventory in section 18 needs a few additions or more precise formulations.

In the following table, a dash means no additional unbounded universal number variables are needed, with remaining data treated as fixed parameters. Quantification over entries of a coded finite object is bounded. Each matrix is a primitive recursive test, with graph-membership parameters where explicitly indicated.

| Passage | Induction variable | Additional universal variables |
|---|---|---|
| 1.1 | Original list | Replacement list and cut position, or bounded codes of the possible replacements |
| 1.3, depth bound | \(j\) | None, since level entries are bounded by the constructed table |
| 1.3, agreement | Measure \(r\) | Common arguments and both levels, bounded by the two constructions |
| 1.3, uniqueness | Measure \(r\) | Argument \(z\), graph value \(b\), with the solution graph fixed |
| 1.4(1) | Target tree | Source tree |
| 1.4(2) | \(b\) | \(a\), with \(X,Y\) fixed |
| 6.1, including app | First items list | Initial accumulator, with second list fixed |
| 7.1 | Total code of pair or triple | Pair or triple with that total |
| 7.2, closure | First notation | Second notation |
| 7.2, associativity | First notation | Second and third notations |
| 7.2, right identity | First notation | — |
| 7.3, exponent inequality | Exponent \(e\) | Positive coefficient and permitted remainder |
| 7.4, 7.5 | No further induction required | — |
| 7.6 | Script | — |
| 8.1 | Total code of pair | Both objects, for the three kinds simultaneously |
| 8.3 | Total code of pair | Move and target expression |
| 8.5 | Total code of triple | Three objects, with expressions and sums together |
| 9.1 | Sum \(x\) | — |
| 9.2, sorted addition and provenance | Sum \(x\) | \(y\), with membership checks bounded |
| 9.2, script evaluation | Script | \(E\) can be fixed |
| 9.3, addition | Sum \(x\) | \(y,z\) |
| 10.1 | \(k\), notation \(x\), expression \(u\) | Respectively none, none, stage \(i\) |
| 10.2(1) | \(k\) | \(m,x_1,x_2,x_3\) |
| 10.2(2) | Target notation \(y\) | Source notation \(x\) |
| 10.2(3) | Target notation \(x\) | Source sum and stage can be fixed |
| 10.3 | Source | Stage \(n\) |
| 10.3, inner induction | Script | Environment fixed |
| 10.4 | Right-object code | \(u,s,i,j\), with the four guarded assertions conjoined |
| 11 | \(m\) | Graph value \(x\) in the formulation under item 5 |
| 12.1, 12.2 | Expression or sum | — |
| 12.3 | First object \(u\) | Second object \(v\) |
| 12.4 | Expression or sum | Stage |
| 12.5(1) | Script | Selection index fixed |
| 12.5(2) | Script | Accumulator \(x\) |
| 12.5(3) | Word | \(d\) |
| 12.6, skeleton evaluation | Script | None if evaluations are defined directly on skeletons |
| 12.6(1) | Script \(t\) | \(x,x',t'\), with \(f,i,j\) fixed |
| 12.6, selection fact | Base script | Corresponding renamed script, or direct structural identity on skeletons |
| 12.6(2) | Word \(w\) | \(w',d,j\), with \(f\) fixed |
| 12.7 | Script \(t\) | Accumulator \(x\) |
| 12.7, dead-script fact | Script | Environment fixed |
| 12.8(1) | Script | \(x\) can be fixed or universally quantified |
| 12.8(2) | Script | \(y\), with \(x\) fixed |
| 12.8(3) | Script | \(x\) |
| 12.8(4) | Word \(w\) | \(d\), with \(z\) fixed |
| 12.10(3) | Notation | — |
| 12.10(3), repetition | \(k\) | Block fixed |
| 12.11 | Sum | \(i\), with \(E,d\) fixed |
| 12.12, raises | \(m\) | \(i\), with source fixed |
| 12.12, realization | Expression | \(i\) |
| 13.1 | \(m\) | \(k,P\) |
| 13.1, stream | \(V\) | \(xs\) |
| 13.2 | Source | Stage \(n\) |
| 13.2, inner induction | Script | Environment fixed |
| 14.2 | Distance between indices | Initial index and finite sequence can be fixed |
| 17, point 11 | Right-hand tree | Left-hand tree |

The bounds in the table can be expressed by primitive recursive functions even when they are very large.

The following are my specific qualifications to section 18's inventory.

1. The uniqueness induction in 1.3, if performed on measure, should range over all arguments of that measure. A general measure need not bound the numerical code of the argument. The graph formulation under item 1 avoids this issue.
2. The provenance assertion used in 10.3 and 13.2 needs the additional conclusion in the induction on sums described under item 4.
3. The dead-script assertion used in 12.7 needs the short induction described under item 6.
4. For a treatment of skeleton dependence directly as an implication about two scripts, universally quantify the second script in the first induction of 12.6. Alternatively evaluate directly on skeletons and use a one-script induction. In either treatment, renaming of base letters preserves cnf by structural induction.
5. If symbol occurrence in iterated \(g\) is expanded completely, induction on the prefix length verifies preservation of a symbol occurring in the enclosed tree. This elementary auxiliary induction is implicit in 10.1 and 10.4.
6. Section 11 needs the graph qualification already given.
7. Section 14.2 reuses the induction of section 11. Section 17, point 11 explicitly mentions another induction absent from the inventory. That last induction concerns a supplementary assertion outside the theorem. Its component-descent cases work, including descent into the padding constants, since only the constant can embed into such a constant. The fact that \(c\) embeds into every tree also has an immediate tree induction.

I found no need for induction beyond Π⁰₁. The first-order assertions about a fixed primitive recursive renaming function in 12.6 do not require quantification over function sets.

## Item 10, comprehension: right

Uses items 1, 5 and 9.

The set of canonical codes and the graph of the order restricted to those codes are given by primitive recursive tests.

For the tree sequence, let \(G\) be the given graph of the descending sequence and let
\[
T(x)=\tau_0(\operatorname{canon}(\operatorname{src}(x))\langle0\rangle).
\]
The intended graph is defined by
\[
\exists x\,(G(n,x)\land T(x)=t).
\]
An equivalent universal formulation is
\[
\forall x\,(G(n,x)\longrightarrow T(x)=t).
\]
Equivalence follows from totality and uniqueness of \(G\). Thus the graph exists by Δ⁰₁-comprehension relative to \(G\).

The other infinite graphs of primitive recursive functions are covered by the standard facts declared in section 1. The finite tables, finite call sets and finite lists of events require only numerical codes. The sequence provided as an assumption and the pair of indices provided by KT introduce no additional comprehension requirement.

The supplementary translation in section 17 would likewise give a translated tree sequence by Δ⁰₁-comprehension if that assertion were formalized separately.

## Item 11, definitions: right

I found the definitions in sections 2–5 sufficiently complete to implement. I used the ordinary convention that “the seed is … \(<\) each move” specifies both directions of the seed/move comparison, and similarly for zero as least notation and the empty sum as least sum.

I implemented the operations independently in JavaScript in memory, using structural representations of the finite objects. This included notation arithmetic, comparison and scans, script processing, source evaluation, tidy, word generation, real, canon, row transformations, printing, parsing with ordered backtracking, canonical-code recognition and the final comparison.

I ran the six inputs of 5.6, in their given order. Here is my output, with \(s\) and \(M\) as in that section.

| Input | Evaluated sum | Canonical source | Rows | Parsed source |
|---|---|---|---:|---|
| \(M([];[])\) | \([]\) | Input | 24 | Input |
| \(M([s];[0])\) | \([(s,0)]\) | Input | 45 | Input |
| \(M([s];[0,1])\) | \([(s,1)]\) | Input | 46 | \(M([s,s];[0,2])\) |
| \(M([s];[0,0])\) | \([(s,0),(s,0)]\) | \(M([s,s];[0,1])\) | 66 | \(M([s,s];[0,1])\) |
| \(M([s,s];[0,1,2])\) | \([(s,1)]\) | \(M([s];[0,1])\) | 46 | \(M([s,s];[0,2])\) |
| \(\operatorname{move}\ s\ (\operatorname{raise} M([s];[0]))\ []\ []\) | \([]\) | \(\operatorname{raise} M([s];[0])\) | 57 | \(\operatorname{raise} M([s];[0])\) |

All six read scripts also agree with the table, including the fifth script \((\operatorname{say}0;\operatorname{say}1)^{\operatorname{say}0}\).

All six printed tapes passed the canonical-code test. The 16 displayed rows for the first example agree entry by entry, including the row labels. The additional rows and the final link in the 46-row illustrated example also agree.

I compared all 36 ordered pairs of the six resulting tapes. Numbering the examples from 1 to 6, I obtained
\[
U_1\prec U_2\prec U_4\prec U_3=U_5\prec U_6.
\]

The following details were particularly useful in making the definitions executable without guessing.

* The exponent scripts are untouched by selection.
* A missing atom and the seed are distinct in term comparison.
* The subtraction in real is truncated.
* The convention for a forward reference in 5.3 covers even illegal sources.
* The lengths used for undoing the two kinds of relocation are specified separately.
* D's seed test precedes the zero-fuel and minimum-length tests.
* The parser searches for the first successful continuation, so a locally possible choice does not commit the parser.
* Pack gives the link events their own unused kid positions.

I found no input within the stated domains for which I could not determine the intended value. My computations were confined to the examples and their resulting tapes. They do not establish general inverse properties.

## First step that fails or is unclear

No false mathematical step found.

The first place where I would expand the written induction argument is the last sentence of 1.3:

> Two functions with this equation agree at x by strong induction on |x|.

This is valid with the universal quantification over arguments of the given measure, as detailed under item 1. The corresponding entry in the inventory should make that quantification clear.

The first auxiliary fact I found used without its own induction or an explicitly strengthened earlier induction is in 10.3:

> the terms of x⊕y are terms of x or y

The repair is given under item 4.

The first sentence I would qualify specifically on account of the representation of infinite sequences in RCA₀ is in section 11:

> the formula is a test in the sequence (U_n)

The graph formulation under item 5 resolves this.

## Definitions complete

Yes, with the ordinary comparison conventions described under item 11. All values tested in section 5.6 agree.

## Final verdict

**Complete after the listed repairs.**

The repairs consist of making the measure-induction quantifiers explicit, adding the elementary provenance and dead-script inductions, spelling out the sequence-graph induction in section 11, and completing the induction inventory. None changes the definitions, the order, the tree translation or the hypothesis KT(c,g,f).

I found no open step in either (a) or (b).