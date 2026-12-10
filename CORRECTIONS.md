# Corrections, alternative proofs and scope

The comparison uses [arXiv:2110.05406v2](https://arxiv.org/pdf/2110.05406v2), dated 24 April 2022. Page numbers are the article's printed numbers.

## C01 — Real phase in (1), p. 1

The printed exponent uses N(u+π). Use N(π−u) to obtain the real characteristic product. The printed phase introduces an extra exp(iNu). Its derivative adds an imaginary term and does not give (10). At rank one with δ=0 and s=h=1 the printed phase gives moment 5/2, while (10) gives 1/2. The definitions realCharacteristic and lemmas realPhase_characteristic and realCharacteristic_logDerivative implement the corrected product and derivative. This correction determines the joint observable used in the main results.

## C02 — Cayley orientation, §2, p. 6

The increasing branch used here is x=−cot(θ/2). The printed positive-cotangent branch sends the tilt to its conjugate. Reflection recovers the intended tilt and preserves absolute trace moments. The checked raw transport has factor 2^(N+βN(N−1)/2+2N Re τ). The definitions and lemmas cayleyCoordinate, jointObservable_cayley and map_circularJacobiLaw_cayley give the corresponding identities. This representation change preserves (10).

## C03 — Normalization exponent and Barnes constant, (5)–(6), p. 4

The mixed tilt contributes to the exponent. Use (2s²+4s Re δ)/β+2h. With a=1+δ−β/2, b=1+conj δ−β/2, c=1+δ+conj δ−β/2, the constant is the exponential of the real part of Υ(a)+Υ(b)−Υ(c)−Υ(a+s)−Υ(b+s)+Υ(c+2s).
At β=2, δ=s=1, h=0 the exact zero-derivative moment is (N+2)²(N+3)/12. Dividing by the printed power of N diverges. The finite Morris ratio and the declarations morrisRatio_two_one_one, normalizationExponent, proposition2_3 and barnesNormalization establish the corrected normalization.

## C04 — Tilted density domain, Proposition 2.3, pp. 6–7

The separate conditions s, Re δ>−1/3 do not imply integrability of the tilted density. Add s+Re δ>−1/2. The density transport and finite Morris mass evaluation justify the additional hypothesis. The definition Proposition2_3 explicitly includes it. Theorem 1.1 already has the stronger condition s+Re δ>0.

## C05 — Zeroth moments and analytic continuation, (16), (18), (22)–(34), pp. 12–15

An empty positive-rank sum in (16), (33) or (34) gives zero at h=0. Include rank zero or handle the zeroth moment separately, when it is one. The weak-law witnesses exist throughout Re τ>−1/2. The lemma integral_huaPickrellLimit_evenPow_eq_finiteMoments and the finite-sum formulas include this convention.

The denominator of (18) uses τ, and the product indices agree with the range 0,…,N−1 in (17). The literal estimates (30)–(32) cannot give a uniform bound at β=0. Also at N=1 the reciprocal mass is independent of β, whereas the printed right side of (32) decays as β tends to positive infinity. The formal proof uses a uniform bound C(1+abs β)^m exp(A Re β) from inv_analyticHuaPickrellMass_growth. It proves holomorphy in the open half-plane and continuity to the boundary, which suffice for carlsonHalfPlane_eq_zero_of_growth. No holomorphic extension across every boundary point is asserted.

## C06 — Laguerre reciprocal scale and Jack parameter, (36)–(40), pp. 16–18

The inverse-array coordinate is 2/x, while the absolute logarithmic derivative uses 1/x. The native inverse limit is therefore twice the law used in Proposition 5.1. The hook and co-arm parameter is α=2/β. The Gamma shifts retain β/2. The finite reciprocal and limiting formulas have prefactor r!α^r. The native inverse-row formula has the additional factor 2^r. At r=1 the limit is 1/ν, whereas the printed (36) yields 2/(β²ν). The declarations laguerreReciprocalTraceTransport, laguerreFiniteJackMoments, laguerreLimitFormula and proposition5_1 encode these scales.

## C07 — Ordered Laguerre normalization, (35), p. 16

The displayed Gamma product is the labelled positive-box mass. The coefficient 1/l restricted to the ordered chamber integrates to 1/N!. Use N!/l there, or divide the Gamma product by N! to define a chamber normalizer. The inverse density immediately below already uses N!/l. The library uses labelled laws, laguerreNormalization and the checked chamber decomposition, with the factorial cancelling for normalized symmetric observables.

## C08 — Introductory finite-integrability claim after (3), p. 2

The stated interval for h alone permits simultaneous endpoint divergence. Take N=2, β=1/10, δ=0, s=−3/4 and h=−3/10. Both printed inequalities for h hold. On boxes θ₁∈[ε,2ε], θ₂∈[3ε,4ε], the characteristic modulus, derivative modulus and gap factor have orders ε², ε and ε^β. The contribution is comparable to ε^(2+β+4s−2h)=ε^(−3/10), proving divergence along disjoint scales. The extra tilted-law condition in Proposition 2.2 supplies a sufficient integrability range. The library claims finite integrability on that range. A sharp maximal range is outside its scope.

## Alternative proofs

The integer Forrester input needed for Section 4 is obtained from circular Jack coefficients, with its normalizing constant fixed by the degree-zero term. The continuation still follows rationality in τ and the half-plane uniqueness argument in β. The full complex-h Forrester formula is not proved.

For the Laguerre finite moments, regularized integration by parts, a Gamma recurrence and rectangular Jack complementation replace the general Kadell insertion route. The latter remains an explicit conditional reduction in the library. Neither alternative changes the domains or conclusions of the principal results.

## Limitations

The formalised statements do not include the general exchangeable-sequence versions of every intermediate identity, the matrix interpretations in Remarks 3.1, 3.3 and 3.4, or the stochastic-operator, point-process and Painlevé identifications in the introductory and Laguerre remarks. Finite negative real Laguerre moments on the entire note range after (35) are also outside the stated coverage. See [CORRESPONDENCE.md](CORRESPONDENCE.md).
