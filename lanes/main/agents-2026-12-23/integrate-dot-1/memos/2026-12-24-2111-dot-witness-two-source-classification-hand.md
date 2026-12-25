# 2026-12-24 21:11 CST — classification of the lower two-source obstruction (HAND)

Let d=2^k≥2, q a multiple of 4d, A=2^q, B=2^(q+d), R=2^(q+2d). The aligned source A always gives Triple A B R. I find that any other positive source c<B for Triple c B R exists **iff** the preceding fork holds, namely Triple 2^(q+d/2) B R. This classifies when the new two-source obstruction could apply, not a converse that the next fork exists.

1. c<A cannot occur. Round down by Triple.back_interval to 2^b (b=log2 c<q), as B≥2^(b+1). Returns R B follows from Scale.divides with step d. Combining the rounded triple and this return chain yields Returns R (2^b). Now b+2d<q+2d, so Returns.exp_dvd forces 4d | q+2d, contradicting 4d | q.

2. A<c<2A cannot occur. General elementary interval lemma: if 2^m|s and s<c<s+2^m, there are s≤a<c<b≤s+2^m with Triple a c b. Induct on m, split at the midpoint; equality uses Slide.divides.jump, lower/upper halves inherit divisibility. Apply with s=A,m=q. A hypothetical word f with crit c→B→R fixes a<c and, because b≤2A<B, maps b strictly between B and R. Transport the interval triple by f to obtain Triple a B f(b). Since A≤a<2A and d≥2, Triple.price at exponent q and index k−1 forces last point at least 2^(q+4*(d/2))=R (the input B≥2^(q+d/2+1)); contradiction.

3. 2A≤c<B. Round c down to 2^b where q+1≤b<q+d. If b<q+d/2, Scale.tripling (Scale q d from divisibility, n=k−1) applies with critical exponent b, middle q+d, final q+2d. Its bound 3(q+d)≤2b+q+2d contradicts b<q+d/2. Otherwise round down by Triple.back_exp to p=q+d/2 (aligned modulo d/2); the upper boundary p+d/2=q+d is exactly the middle exponent. This gives the preceding fork. Conversely that fork itself is the desired second source.
 
Consequences: the two-source obstruction for the next fork is equivalent to prior fork existence. It eliminates d=4 from the known d=2. If d=4 is eliminated, this analysis proves the d=8 lower source is unique, so a successive two-source argument CANNOT simply be asserted for d=8. A new sufficiency or direct carry argument is needed.

The ideas use the native proved shift/price results and the actual critical triples, not numerical searches. Graded hand until formalized. Relevant primary background: Dougherty, Critical points in an algebra of elementary embeddings II, https://arxiv.org/abs/math/9503204, Lemma 7.1 and Theorem 7.2 (paper theorem on tower return chains; it does not assert the present raised/fork classification).
