import re
p='../../finite-paper/PROOF.md'; s=open(p).read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
def block(start,end,new):          # replace from start (kept out) up to end (kept)
    global s
    assert s.count(start)==1 and s.count(end)==1,(start[:60],s.count(start),end[:60],s.count(end))
    i=s.index(start); j=s.index(end); assert i<j; s=s[:i]+new+s[j:]
rep("# KT(Σ) implies that the canonical codes are well-ordered: a proof over RCA₀","# A case of Kruskal's theorem implies that the canonical codes are well-ordered: a proof over RCA₀")
rep(" (b) if KT(Σ), then no infinite sequence of canonical codes descends in ≺; so with KT(Σ) they are a well-order."," (b) if KT(c,g,f), then no infinite sequence of canonical codes descends in ≺; so with KT(c,g,f) they are a well-order.\n\nKT(c,g,f) is Kruskal's theorem for the finite trees that are built from one constant c, a symbol g with one place and a symbol f with three places (1.4).")
rep("2. KT(Σ) is a hypothesis. Nothing is said about its strength, and no implication is reversed.","2. KT(c,g,f) is a hypothesis. Nothing is said about its strength, and no implication is reversed: it is not shown that it is needed.")
rep("Sections 7 to 10: notations, the comparator, sums, values of trees.","Sections 7 to 10: notations, the comparator, sums, the tree of an expression.")
block("**1.4 KT(Σ).**","## 2. Notations, expressions, the comparator","""**1.4 KT(c,g,f).** *Trees* are the closed terms over a constant c, a symbol g with one place and a symbol f with three places. s ⊴ t ("s is embedded in t") is the test
 * c ⊴ c; no other tree is ⊴ c;
 * s ⊴ g(t₁) iff s ⊴ t₁, or s = g(s₁) with s₁ ⊴ t₁;
 * s ⊴ f(t₁,t₂,t₃) iff s ⊴ t_k for some k ("s goes into a component"), or s = f(s₁,s₂,s₃) with s_k ⊴ t_k for k = 1, 2, 3 ("componentwise").
**KT(c,g,f):** for each infinite sequence (t_n) of trees there are i < j with tᵢ ⊴ t_j.
 Two facts. g^a(X) is X with a symbols g in front.
 (1) *If s ⊴ t and g occurs in s, then g occurs in t; the same for f.* Induction on t, for all s.
 (2) *Let X and Y begin with f. If g^a(X) ⊴ g^b(Y), then there is a′ ≤ a with a ≤ a′+b and g^{a′}(X) ⊴ Y.* Induction on b, for all a. b = 0: a′ = a. b+1: if g^a(X) ⊴ g^b(Y), the hypothesis. Else a ≥ 1 and g^{a−1}(X) ⊴ g^b(Y); the hypothesis gives a′ ≤ a−1 with a−1 ≤ a′+b.

""")
rep("## 3. Scripts, sources, trees of sources","## 3. Scripts and sources")
block("**3.4 The tree of a source.**","## 4. The canonical source","")
rep("| A_X(s) | (X,s) | s | (X, parts of s); for s = s′^t also ([],t) |\n","")
rep("| sh | the source | its code | its parts |\n| s ⊴ t | (s,t) | s+t | (s,t_k), (s_k,t_k) for k = 1, 2, 3 |\n","| s ⊴ t | (s,t) | s+t | (s,t_k), (s_k,t_k) for the components |\n")
rep("| lv, ord, Ex, Am, Src, val_n(x) (section 10) | the tree x, or (n,x) | x | parts; for b₃ the pair (n+1,x₃) |\n","| ν(k); ε(x) (section 10) | k; the notation x | k; x | k−1; e, r |\n| τ_i(u), σ_i(s) (section 10), together | (i,u), (i,s) | u, s | (n,p), (n,q), (n,c); (i,o), (i, rest of s) |\n")
rep("| printable at i, reduced (section 12) |","| orderly at i (10.3); printable at i, reduced (section 12) |")
block("**7.3** b ≤ a+b;","**7.5** ω^e·k + ω^e","""**7.3** For x = ω^e·n + r in normal form: r < x and e < x. And a+b ≠ 0 iff a ≠ 0 or b ≠ 0.
 r = 0, or the leading exponent of r is below e. *e < ω^e·n + r for all n, r:* induction on e. For e = ω^g·m + s the hypothesis for g gives g < e; and g is the leading exponent of the left side, e that of the right side. The last claim: ins(e,n,x) is never 0.

**7.4** (a⊙e)⊙f = a⊙(e+f); 1⊙f = ω^f; ω^{e+f} = ω^e⊙f; a⊙f ≠ 0 iff a ≠ 0. These are the clauses, with 7.2.

""")
rep("Induction on the script; a+b ≠ 0 iff a ≠ 0 or b ≠ 0; a⊙f ≠ 0 iff a ≠ 0.","Induction on the script; 7.3, 7.4.")
block("**9.3** x ≤ x⊕y.","**9.6** (x⊕y)⊕z","")
rep("**9.6** (x⊕y)⊕z","**9.3** (x⊕y)⊕z")
block("**9.7** x ≤ x⊙f;","## 11. Part (b) of the theorem","""
## 10. The tree of an expression

This section maps each expression to a tree, so that an embedding of the trees does not lower the expression. Two things need care. A move and a term of a sum are both written with f; they are kept apart by g, which occurs in the tree of every expression, but never in the tree of a notation. And the stage of an expression is counted from the stage of the move around it.

**10.1 The trees.** For numbers k, i, notations x, expressions u and sums s:
 * ν(0) = c; ν(k+1) = f(ν(k), c, c).
 * ε(0) = c; ε(ω^e·n + r) = f(ν(n−1), ε(e), ε(r)).
 * τ_i(seed) = g(c); τ_i(⟨n;p,q;c′⟩) = g^{n∸i}( f(τ_n(p), τ_n(q), σ_n(c′)) ); and τ_i(none) = c.
 * σ_i([]) = c; σ_i((o,e)::r) = f(τ_i(o), ε(e), σ_i(r)).

 So g does not occur in ν(k) or ε(x), and g occurs in τ_i(u) for each expression u (inductions on k, x, u).

**10.2 Notations.**
 (1) *If f(x₁,x₂,x₃) ⊴ ν(k), then x₂ = x₃ = c, and if moreover x₁ = ν(m), then m < k. If ν(m) ⊴ ν(k), then m ≤ k.* Induction on k; for each k the second statement follows from the first, since ν(m) = f(ν(m−1),c,c) for m ≥ 1. k = 0: f(…) is not ⊴ c. k+1: if f(x₁,x₂,x₃) goes into a component, this is ν(k), and the hypothesis applies. Componentwise: x₂ ⊴ c, x₃ ⊴ c, and ν(m) ⊴ ν(k) gives m ≤ k.
 (2) ***ε(x) ⊴ ε(y) ⇒ x ≤ y.*** Induction on y, for all x. x = 0 is clear; if y = 0, then ε(x) = c and x = 0. Let x = ω^e·n + r, y = ω^{e′}·n′ + r′. If ε(x) ⊴ ν(n′−1): by (1) ε(e) = ε(r) = c, so x = ω⁰·n, and n < n′; so x < y. If ε(x) ⊴ ε(e′) or ε(x) ⊴ ε(r′): x ≤ e′ or x ≤ r′ by the hypothesis, and both are < y by 7.3. Componentwise: n ≤ n′ by (1), e ≤ e′ and r ≤ r′ by the hypothesis; so x ≤ y.
 (3) *If s = (o,e)::r and σ_i(s) ⊴ ε(x), then o is none and e < x.* If o were an expression, g would occur in ε(x), by 1.4 (1). The rest by induction on x; x = 0 is impossible. Let x = ω^a·n + b. If σ_i(s) ⊴ ν(n−1): ε(e) = c by (1), so e = 0 < x. If σ_i(s) ⊴ ε(a) or ⊴ ε(b): e < a or e < b, and 7.3. Componentwise: e ≤ a by (2), and a < x.

**10.3 Orderly expressions.** The seed is *orderly at i*; ⟨j;a,b;s⟩ is orderly at i if i ≤ j, and a, b and s are orderly at j. A sum is orderly at j if it is sorted and each of its atoms is orderly at j; terms without an atom are allowed. If something is orderly at j and i ≤ j, it is orderly at i.
 **For each source p, legal or not, and each n: p⟨n⟩ is orderly at n.** *Induction on p, for all n.* seed: clear. raise t: t⟨n+1⟩ is orderly at n+1, so at n. move p q K w: the stage is n; p⟨n⟩, q⟨n⟩ and all K_k⟨n⟩ are orderly at n by the hypothesis. The sum is sorted by 9.2, and each atom in it is one of the K_k⟨n⟩ (for sum_E(s), induction on the script s: the terms of x⊕y are terms of x or y; x⊙f is [], x, or one term with the first atom of x, if there is one).

**10.4 Lemma.** Let i ≤ j, let the expression u and the sum s be orderly at i, and the expression v and the sum t orderly at j. Then
 (A) **τ_i(u) ⊴ τ_j(v) ⇒ u ≤ v;**
 (B) τ_i(u) ⊴ σ_j(t) ⇒ t ≠ [], the first term of t has an atom b, and u ≤ b;
 (C) σ_i(s) ⊴ τ_j(v) ⇒ s ≤ [(v,0)];
 (D) σ_i(s) ⊴ σ_j(t) ⇒ s ≤ t.

 *One induction for all four, on the object at the right side* (v or t), *for all u, s, i, j.* The seed is ≤ each expression, and [] is ≤ each sum; so in (A) let u be a move, and in (C), (D) let s = (o,e)::r. Then f occurs in the tree at the left side; in (B) g occurs in it. In all comparisons 8.5 is used without mention.

 *v = seed.* τ_j(v) = g(c) contains no f; by 1.4 (1) there is nothing to show.

 *v = ⟨n′;p′,q′;c′⟩.* Then i ≤ j ≤ n′; p′, q′, c′ are orderly at n′, and τ_j(v) = g^{n′−j}(Y) with Y = f(τ_{n′}(p′), τ_{n′}(q′), σ_{n′}(c′)).
 (∗) If k ≤ n′, u is orderly at k, and τ_k(u) goes into a component of Y, then u ≤ v. For by the hypothesis (A), (A), (B): u ≤ p′, or u ≤ q′, or u ≤ b for the first atom b of c′. Now p′ < v, q′ ≤ v, c′ ≤ [(v,0)] by 8.4; the last gives b ≤ v.
 (A) Let u = ⟨n;p,q;c⟩, i ≤ n, and X = f(τ_n(p), τ_n(q), σ_n(c)). By 1.4 (2) there is a ≤ n−i with n−i ≤ a+(n′−j) and g^a(X) ⊴ Y. Put k = n−a. Then i ≤ k ≤ n, k ≤ i+(n′−j) ≤ n′, u is orderly at k, and g^a(X) = τ_k(u). If it goes into a component of Y, use (∗). Else a = 0, because Y begins with f; so n = k ≤ n′, and X ⊴ Y componentwise. The hypothesis (A), (A), (D) gives p ≤ p′, q ≤ q′, c ≤ c′. By 8.6 u ≤ v.
 (C) If o is none, s < [(v,0)]. Let o be an expression. By 1.4 (2) with a = 0, σ_i(s) ⊴ Y. Into a component: by the hypothesis (C), (C), (D), s ≤ [(p′,0)], or s ≤ [(q′,0)], or s ≤ c′; and each of these is ≤ [(v,0)] by 8.4. Componentwise: τ_i(o) ⊴ τ_{n′}(p′), so o ≤ p′ < v by the hypothesis (A), and s < [(v,0)].

 *t = [].* σ_j(t) = c contains neither g nor f; nothing to show.

 *t = (o′,e′)::r′.* Then σ_j(t) = f(τ_j(o′), ε(e′), σ_j(r′)); o′ (if it is an atom) and r′ are orderly at j.
 (B) Into the first component: it contains g, so o′ is an atom, and u ≤ o′ by the hypothesis (A). Into the second: impossible, since ε(e′) contains no g. Into the third: by the hypothesis (B) r′ has a first atom b with u ≤ b. Since t is sorted, (o′,e′) is not below the first term of r′; so o′ is an atom and b ≤ o′. Componentwise: then τ_i(u) begins with f, so u = ⟨i;p,q;c⟩, and τ_i(q) ⊴ ε(e′); impossible, since g occurs in τ_i(q).
 (D) Into the first component: o′ is an atom, since f does not occur in c; by the hypothesis (C) s ≤ [(o′,0)] ≤ t. Into the second: by 10.2 (3) o is none and e < e′; so s < t, whether o′ is an atom or not. Into the third: s ≤ r′ < t, by the hypothesis (D) and 9.1. Componentwise: if o is none and o′ an atom, s < t. If o is an atom, g occurs in τ_i(o), so o′ is an atom, and o ≤ o′ by the hypothesis (A); if o < o′, then s < t. There remain the cases o ≡ o′, and o, o′ both none. By 10.2 (2) e ≤ e′; if e < e′, then s < t. If e = e′: r ≤ r′ by the hypothesis (D), so s ≤ t. ∎

**10.5** **τ₀(p⟨0⟩) ⊴ τ₀(q⟨0⟩) ⇒ p⟨0⟩ ≤ q⟨0⟩**, for all sources p, q. By 10.3 and 10.4 (A).

""")
rep("Assume KT(Σ), and let (U_n)","Assume KT(c,g,f), and let (U_n)")
rep("Put p_n = canon(src U_n) and t_n = sh(p_n). The sequence (t_n) exists by Δ⁰₁-comprehension, because sh, canon and src are p.r. KT(Σ) gives i < j with t_i ⊴ t_j. By 10.8,","Put p_n = canon(src U_n) and t_n = τ₀(p_n⟨0⟩). The sequence (t_n) exists by Δ⁰₁-comprehension, because all these functions are p.r. KT(c,g,f) gives i < j with t_i ⊴ t_j. By 10.5,")
rep("s;s₁: 9.6, 7.4 with","s;s₁: 9.3, 7.4 with")
rep("Induction on t, for all x; 9.6, 7.2;","Induction on t, for all x; 9.3, 7.2;")
rep("And if sh(src U) ⊴ sh(src V), then not V ≺ U, by 10.8.","And if τ₀((src U)⟨0⟩) ⊴ τ₀((src V)⟨0⟩), then not V ≺ U, by 10.5.")
rep("If i < j and sh(canon(src U_i)) ⊴ sh(canon(src U_j)), then","If i < j and t_i ⊴ t_j for the trees t_n = τ₀(canon(src U_n)⟨0⟩), then")
rep("This is the argument of section 11, without KT(Σ).","This is the argument of section 11, without KT(c,g,f).")
rep("6. **10.7, second component of b₁:** the only place that needs 9.9, and with it e < ω^e.","6. **10.4:** the four statements are proved together, by one induction on the right side. In (A) check that k ≤ n′: here it matters that the stages are counted from the stage around (with n symbols g instead of n∸i the statement is false [computation]). In (B), third component, \"sorted\" is used. In (D), second component, only terms without an atom can occur (10.2 (3)).")
rep("9. The last law of 7.3 is proved in full; the older text gave the idea.","9. The monotone laws for a+b, a⊙f, x⊕y and x⊙f are gone; no step needs them now.")
rep("\n## 18. Instructions for an independent reader","""11. **The hypothesis is smaller, and section 10 is new.** The older text, and this one until the afternoon of 24 December, assumed KT(Σ), Kruskal's theorem for four constants and four symbols b₀, …, b₃ with three places; it gave each source a tree over Σ and each such tree a value. Now each expression has a tree over c, g, f. KT(Σ) implies KT(c,g,f): read c as one of the constants, g(x) as b₁(x,c,c) and f as b₀; an embedding of the new trees gives one of the old (induction on the right side). The idea of the map is from the project's lane `next-needs-3`, the present form from `wo-kruskal`. This form of section 10 has had no reader but its author.

## 18. Instructions for an independent reader""")
rep("4. *Sums and trees* (sections 9, 10): for 10.7 one line for each symbol and each component.","4. *Sums and trees* (sections 9, 10, and 1.4 (1), (2)): for 10.4 one line for each of (A) to (D), each form of the right side and each component, with the instance of the hypothesis that is used.")
rep("| 1.3 | j; the size of y;","| 1.4 (1); (2) | the tree t; b | s; a | |\n| 1.3 | j; the size of y;")
rep("| 9.1 to 9.7 | the sum x | the other sums | |\n| 9.2 (sum_E), 9.8 | the script | – | |\n| 10.2, 10.5 | the tree x | n | |\n| 10.3 | the script | – | |\n| 10.4 | the source p | n | 10.3 |\n| 10.6, 10.7 | the tree y | x; x and n | |\n","| 9.1 to 9.3 | the sum x | the other sums | |\n| 9.2 (sum_E) | the script | – | |\n| 10.1 (where g occurs) | k; x; u or s | –; –; i | |\n| 10.2 (1); (2); (3) | k; the notation y; the notation x | m, x₁, x₂, x₃; x; – | |\n| 10.3 | the source p | n | on the script |\n| 10.4 | v or t | u, s, i, j | |\n")
open(p,'w').write(s)
