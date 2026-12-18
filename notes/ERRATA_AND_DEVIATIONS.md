# Errata and deviations

This file compares the formalisation with del Pino, Juneman, Musso, *Solvability for the
Ginzburg–Landau equation linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105,
[doi:10.1016/j.jfa.2025.111105](https://doi.org/10.1016/j.jfa.2025.111105),
[arXiv:2410.12646](https://arxiv.org/abs/2410.12646). It has four parts.

1. **Errata** (E-1 to E-3): places where the paper is wrong as printed.
2. **An expository point**: a place where the paper's intended argument is clear but is not
   written out.
3. **Statements**: where the statements in `Challenge.lean` differ from the paper's.
4. **Proofs**: where the Lean proofs take a different route from the paper, or from the earlier
   literature that the paper cites.

Parts 3 and 4 describe choices made for the formalisation, not corrections. Equation, lemma and
page numbers refer to the published paper, and bracketed numbers to its bibliography (listed at
the end). `BLUEPRINT.md` gives the details node by node.

---

## Part 1: Errata

**Status:** E-1, E-2 and E-3 were approved by the author on 12 Dec 2026. Each was derived by hand
and then re-derived independently in the blueprint audit (`BLUEPRINT.md` §5).

**None of them affects Theorem 1.1, Remark 1.2 or the frozen statements in `Challenge.lean`.**
They change only intermediate asymptotic expansions or a sign. The envelopes that later arguments
use are unchanged.

Notation: `p = w²r`. Near `0`, `w = αr + βr³ + O(r⁵)` with `α > 0`. Near `∞`,
`w = 1 − 1/(2r²) + O(r⁻⁴)` and `w' = r⁻³ + O(r⁻⁵)` (paper (1.4)).

| Id | Location | Printed | Corrected | Blueprint node |
|---|---|---|---|---|
| E-1 | Lemma 3.6, (3.14), second column | `(r + O(r⁻¹), −r⁻¹ + O(r⁻³))` | `(r + 2r⁻¹ log r + O(r⁻¹), −r⁻¹ − 2r⁻³ log r + O(r⁻³))` | T3 |
| E-2 | Lemma 4.5, (4.11), first column, `k = 2` | `(r⁻² + O(1), −r⁻² + O(1))` | `(r⁻² − ½ log r + O(1), −r⁻² + ½ log r + O(1))` | H1 |
| E-3 | Proof of Prop. 2.1, p. 8 | `ψ₂⁰ = z₁,₀ ∫_r^∞ p h₂⁰ z₂,₀ + z₂,₀ ∫₀^r p h₂⁰ z₁,₀` | `ψ₂⁰ = −z₁,₀ ∫_r^∞ p h₂⁰ z₂,₀ − z₂,₀ ∫₀^r p h₂⁰ z₁,₀` | Z6 |


### E-1: Lemma 3.6, growing polynomial column at infinity

**Printed** ((3.14), second column; also the proof on p. 11, and for `z₂,₁` at the end of the
proof of Proposition 3.4, p. 13):
`φ = (r + O(r⁻¹), −r⁻¹ + O(r⁻³))` as `r → ∞`.

**Corrected:**
`φ = (r + 2r⁻¹ log r + O(r⁻¹), −r⁻¹ − 2r⁻³ log r + O(r⁻³))`, so the remainders are
`O(r⁻¹ log r)` and `O(r⁻³ log r)`.

**Derivation.** System (3.9) is
`φ₁'' + (2w'/w + 1/r)φ₁' − r⁻²(φ₁ + 2φ₂) = 0` and
`φ₂'' + (2w'/w + 1/r)φ₂' − r⁻²(2φ₁ + φ₂) − 2w²φ₂ = 0`.
At infinity, `2w'/w = 2r⁻³ + O(r⁻⁵)`.

1. Take `φ₁ = r`. The massive second equation forces `φ₂ = −r⁻¹/w² + … = −r⁻¹ + O(r⁻³)`.
2. Substitute `(r, −r⁻¹)` into the first equation. The Euler part
   `E[φ₁] = φ₁'' + r⁻¹φ₁' − r⁻²φ₁` vanishes on `r`, and two terms remain:
   - `(2w'/w)φ₁' = 2r⁻³ + O(r⁻⁵)`;
   - `−2r⁻²φ₂ = 2r⁻³ + O(r⁻⁵)`.

   The residual is therefore `4r⁻³ + O(r⁻⁵)`.
3. A correction `u₁` must satisfy `E[u₁] = −4r⁻³ + …`. Here `r⁻³ = r^{λ−2}` with `λ = −1`, which
   is a root of the indicial polynomial `λ² − 1` of `E`, so the equation is resonant. Since
   `E[r⁻¹ log r] = (λ² − 1)r⁻³ log r + 2λ r⁻³ |_{λ=−1} = −2r⁻³`, the correction is
   `u₁ = 2r⁻¹ log r`.
4. No other solution can absorb this term: the only other column with polynomial behaviour at
   infinity is `z₁,₁ = (r⁻¹ + O(r⁻³), −r⁻³ + O(r⁻⁵))`, which has no `log`.
5. Feeding `u₁` back into the second equation gives `−2w²δφ₂ = 2r⁻²u₁ + …`, that is
   `δφ₂ = −2r⁻³ log r + O(r⁻³)`. This correction contributes only `O(r⁻⁵ log r)` to the first
   equation.

**Impact.** The envelopes `z₂,₁ = (O(r), O(r⁻¹))` at infinity, used in (3.10), in the proof of
Proposition 3.4 and in §3.2, are unchanged. So are Lagrange pairings computed from leading terms.
For example, `ω(z₁,₁, z₂,₁) → 2`, and the `log` terms contribute only `O(r⁻² log r)`. For
`k ≥ 2`, Lemma 4.6 has no analogous resonance, since `E_k[r^{k−2}] = (4 − 4k) r^{k−4} ≠ 0`.

### E-2: Lemma 4.5 at `k = 2`, first column at the origin

**Printed** ((4.11), first column; also for `z₁,ₖ` in the proof of Proposition 4.4, p. 21):
`(r⁻ᵏ + O(r⁻ᵏ⁺²), −r⁻ᵏ + O(r⁻ᵏ⁺²))` as `r → 0⁺`. For `k = 2` this reads
`(r⁻² + O(1), −r⁻² + O(1))`.

**Corrected for `k = 2`:** `(r⁻² − ½ log r + O(1), −r⁻² + ½ log r + O(1))`, so the remainder is
`O(|log r|)`. For `k ≥ 3` the printed statement is correct.

**Derivation.**

1. *The coefficient `β`.* Compare the coefficients of `r` in (1.3). The left side gives
   `w'' + w'/r − w/r² = (6β + 3β − β) r + O(r³) = 8βr + O(r³)`, and `(1 − w²)w = αr + O(r³)`.
   So `8β + α = 0`, that is `β = −α/8`.
2. *The drift term.* `2w'/w = 2/r + 4(β/α) r + O(r³) = 2/r − r/2 + O(r³)`.
3. *Rewriting (4.9) near `0`.* The equation becomes
   `φ'' + (3/r)φ' − r⁻²M₀φ = (r/2)φ' + O(r³)φ' + 2w²(0, φ₂)ᵀ`, with `M₀ = [[k², 2k], [2k, k²]]`.
4. *Indicial roots.* In the direction `e₋ = (1, −1)` the eigenvalue is `k² − 2k`, and the
   indicial polynomial is `(λ − (k − 2))(λ + k)`. In the direction `e₊ = (1, 1)` it is
   `(λ − k)(λ + k + 2)`.
5. *The resonance.* For the column `r⁻ᵏe₋`, the first correction is forced by
   `(r/2)(r⁻ᵏ)' e₋ = −(k/2) r⁻ᵏ e₋`. Its particular solution has exponent `−k + 2`, which is a root
   of `(λ − (k − 2))(λ + k)` exactly when `k = 2`.
6. *Solving at `k = 2`.* The scalar equation is `y'' + 3y'/r = −r⁻²`. Since
   `(log r)'' + 3(log r)'/r = 2r⁻²`, its solution is `y = −½ log r`.
7. *The other columns at `k = 2`* (`e₋`, `r²e₊`, `r⁻⁴e₊`): their first corrections are
   non-resonant (`O(r⁴)`, `O(r⁴)` and `O(r⁻²)`). The second-level resonance of `r⁻⁴e₊` produces a
   `log r` term, which lies inside the printed `O(r⁻²)`.
8. *`k ≥ 3`.* Resonances first occur at level `k − 1` (for `e₋`) and level `k` (for `e₊`). They
   produce terms `r^{k−2} log r` and `rᵏ log r`, which lie inside the printed remainders.

**Impact.** The envelope `z₁,ₖ = (O(r⁻ᵏ), O(r⁻ᵏ))` at `0`, used in (4.10), Proposition 4.4 and
§4.2, is unchanged. Lagrange pairings computed from leading terms are unchanged: the `log` term
contributes `O(r²)` to `p(u·v' − u'·v)`, because `p ≍ r³`.

### E-3: sign in the variation-of-parameters formula for mode 0 (p. 8)

**Printed** (proof of Proposition 2.1, top of p. 8):
`ψ₂⁰(r) = z₁,₀(r) ∫_r^∞ w²s h₂⁰ z₂,₀ ds + z₂,₀(r) ∫₀^r w²s h₂⁰ z₁,₀ ds`.

**Corrected:**
`ψ₂⁰(r) = −z₁,₀(r) ∫_r^∞ w²s h₂⁰ z₂,₀ ds − z₂,₀(r) ∫₀^r w²s h₂⁰ z₁,₀ ds`.

**Derivation.**

1. *Divergence form.* Multiplying (2.5) by `p = w²r` gives `(pψ')' − 2w²pψ = ph₂⁰`.
2. *The Wronskian.* With `z₁,₀ = z₂,₀ ∫₀^r (p z₂,₀²)⁻¹` (p. 7),
   `p(z₁,₀' z₂,₀ − z₁,₀ z₂,₀') = 1`.
3. *Variation of constants.* Write `ψ = A z₁,₀ + B z₂,₀` with `A' z₁,₀ + B' z₂,₀ = 0`. Then the
   equation requires `A' z₁,₀' + B' z₂,₀' = h₂⁰`. Cramer's rule, with determinant
   `z₁,₀z₂,₀' − z₂,₀z₁,₀' = −1/p`, gives `A' = p z₂,₀ h₂⁰` and `B' = −p z₁,₀ h₂⁰`.
4. *Boundary conditions.* `A(∞) = 0` and `B(0) = 0` give the corrected formula. The printed
   formula is its negative, so it solves (2.5) with `−h₂⁰` in place of `h₂⁰`.

**Impact.** The bound (2.3) is invariant under `h ↦ −h`, so Proposition 2.1 holds as stated.

### Checked, not an erratum: Lemma 3.5

The 24 November blueprint flagged Lemma 3.5 ((3.12), mode `k = 1` at the origin) for possible
resonances. A full check finds that the printed expansions are correct; the author approved
dropping the flag on 12 Dec 2026. `BLUEPRINT.md`, node T2, records the reason.

---

## Part 2: An expository point

**Status:** recorded on 18 Dec 2026. The author classified it as an expository point, not an
erratum: what is intended is clear, although the text does not say it explicitly.

### Propositions 3.4 and 4.4: the choice of `z₂,₁` and `z₂,ₖ`

**What the paper writes.** In the proof of Proposition 4.4 (p. 21), `z₂,ₖ` is a solution from
Lemma 4.5 with the behaviour `(r^{k−2} + O(r^k), −r^{k−2} + O(r^k))` as `r → 0⁺`. The proof
then says that `z₂,ₖ` "must have the remaining behaviour at infinity described in Lemma 4.6",
namely `c(r^k + O(r^{k−2}), −k r^{k−2} + O(r^{k−4}))`. The proof of Proposition 3.4 (p. 13) says
the same of `z₂,₁`, taken from Lemma 3.5 with the behaviour
`(r⁻¹ log r + O(r log r), −r⁻¹ log r + O(r log r))` at `0`, whose stated behaviour at infinity
is `c(r, −r⁻¹)` to leading order.

**What is left implicit.** The behaviour at `0` does not determine `z₂,ₖ`. The regular column
`z₃,ₖ = (r^k + O(r^{k+2}), r^k + O(r^{k+2}))` lies inside the remainder `O(r^k)`, so
`z₂,ₖ + c z₃,ₖ` has the same behaviour at `0` for every `c`. The proof shows that `z₃,ₖ` grows
like `e^{√2 r}` at infinity, with a nonzero coefficient. Exactly one of these solutions therefore
has the polynomial behaviour at infinity that the proof states, and the others grow
exponentially. The same holds for `z₂,₁`, since `z₃,₁ = (r + O(r³), r + O(r³))` lies inside
`O(r log r)`.

**The intended reading.** Take for `z₂,ₖ` (and `z₂,₁`) the solution with the stated behaviour at
`0` that has no exponentially growing component: subtract the multiple of `z₃,ₖ` that cancels
it. The paper makes the corresponding choice explicit for `z₁,ₖ` ("Subtracting a multiple of
`z₄,ₖ(r)`, if necessary", p. 21). The statements of Propositions 3.4 and 4.4 are unaffected.

**In Lean.** Nodes T5 (`Proof/ModeOne/Basis.lean`) and H4 (`Proof/HigherModes/Basis.lean`) make
this choice explicitly.

---

## Part 3: How the statements differ from the paper

The author approved these choices together with `Challenge.lean` (`BLUEPRINT.md`, Decisions 1
and 9). `informal-statements.tex` states the five results in ordinary mathematical language.

1. **The profile.** The paper takes `w` to be the unique solution of (1.3) with `w(0) = 0` and
   `w(r) → 1`, and cites [1, 9] for its existence, uniqueness and the properties `0 < w < 1`,
   `w' > 0` and (1.4). `Challenge.lean` defines `IsVortexProfile w` by exactly these conditions,
   with `w` continuous on `[0, ∞)` and `C²` on `(0, ∞)`, and with no sign condition.
   - Theorem V proves existence and uniqueness, and Corollary V′ proves positivity.
   - Theorems A, B and N hold for every `w` with `IsVortexProfile w`, instead of naming one
     profile. Their proofs derive every property of `w` they use from (1.3), so they rely on the
     positivity of every such `w` (node V6).
2. **Data and solutions.** The paper does not state the regularity of `h` or the notion of
   solution. Here `h` is locally Hölder continuous and `φ ∈ C²(ℝ²)` solves `L_W[φ] = h`
   pointwise. The constant `C` is chosen after `w` and before `h`, independently of the Hölder
   exponent and the Hölder constants of `h`.
3. **Orthogonality (1.12).** The paper writes `⟨h, ∂ⱼW⟩ = Re ∫ h ∂ⱼW̄ = 0`. Here the condition
   is `∫ Re(h ∂ⱼW̄) = 0`, and only the real integrand needs to be integrable.
   - When `‖h‖_** < ∞` the real integrand is `O(r⁻³)` at infinity, but the imaginary part can
     decay only like `r⁻¹` (for example `h = −W cos 3θ` on `r ≥ 3`), so the paper's integral need
     not exist.
   - Whenever it does exist the two conditions agree, so Theorem A covers more data than
     Theorem 1.1.
4. **The norm `‖φ‖_*` (1.15).** The supremum of `|ψ|` near the origin is taken over
   `0 < |x| ≤ 2`, because `ψ = φ/(iW)` is not defined at the origin.
5. **Theorem B (Remark 1.2).** Besides (1.18) for `|x| ≥ 2`, Theorem B states
   `sup_{0<|x|≤2} |ψ| ≤ C‖h‖_**` for the same solution. Remark 1.2 does not state this bound; it
   follows from Remark 3.9 and (4.17).
6. **Theorem N.** The paper cites nondegeneracy from [4, Theorem 1.1] and [14, Theorem 3.2] and
   does not state it. Theorem N states one inclusion: every bounded `φ ∈ C²(ℝ²)` with
   `L_W[φ] = 0` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W` with `a, b, c` real. The reverse inclusion
   (these three functions are bounded solutions) is not stated.

---

## Part 4: How the proofs differ

### From the paper

1. **Nondegeneracy in each Fourier mode.** The proofs of Lemmas 2.2, 3.3 and 4.3 rest on [4] and
   [14]. Here they are proved directly from the mode equations, and neither reference is used.
   - *Mode 0* (Lemma 2.2; node Z4): a maximum principle argument.
   - *Mode 1* (Lemma 3.3; node T4): the bases at `0` and at infinity reduce a solution that is
     `O(r⁻¹)` at `0` and bounded at infinity to `a z₁,₁ + b u`, where `u = r(1, 1) + O(r³)` is the
     regular column. If `b ≠ 0`, then `u` tends to `0` at both ends and is positive near `0`,
     which a positivity lemma for the mode systems (node K5) rules out.
   - *Modes `k ≥ 2`* (Lemma 4.3; node H3): an energy identity for the divergence form
     `(p u')' − (w²/r) M u = 0` of (4.9), whose boundary terms vanish at both ends.

   Proposition 5.6 then needs nondegeneracy only through Lemma 4.3 (`informal-statements.tex`,
   (A1)).
2. **Nondegeneracy on the plane** (Theorem N; node X7). It is derived from the mode results. The
   Fourier coefficients of `φ/(iW)` solve the mode equations and are `O(r⁻¹)` at `0` and bounded
   at infinity. Modes `k ≥ 2` vanish by Lemma 4.3, mode 1 gives the translations by Lemma 3.3, and
   mode 0 gives the phase rotation (node Z8). Uniqueness of Fourier coefficients finishes the
   proof.
3. **The Dirichlet problems of Proposition 5.6.** The paper takes the existence and uniqueness of
   solutions of (5.18) from [4, 11], for data containing all modes `k ≥ 3`. Here the data `H` are
   first replaced by their angular Fejér means `H_N`, which contain only the modes `3 ≤ k ≤ N`
   (`informal-statements.tex`, Section 7(d)).
   - The Fejér kernel is nonnegative, so `‖H_N‖_** ≤ ‖H‖_**` for every `N`; partial Fourier sums
     would not give a bound uniform in `N`. `H_N → H` locally uniformly.
   - The Dirichlet problem for `H_N` on `B_R` is solved mode by mode. In each mode, the map from
     the two regular homogeneous solutions to their values at `R` is invertible by an energy
     identity (nodes D1 and D2).
   - The estimate of Proposition 5.6 is proved uniformly in `R` and `N` (node D9). The solution on
     the plane is a limit as `R, N → ∞` (node D10).
4. **Bounded radii in Proposition 5.6.** The paper's contradiction argument takes radii
   `R_m → ∞`. The Lean proof also treats sequences whose radii stay bounded (node D7): a barrier
   at the boundary circle and uniqueness on the limiting disc (node D3) give the contradiction.
5. **Lemmas 5.2–5.4 and Proposition 5.5** are proved for data that are finite angular Fourier
   sums, which is all that the construction needs, with constants independent of the radii and of
   the number of modes (nodes R3–R8). The annular Dirichlet problems are solved mode by mode by
   shooting, with uniqueness from the maximum principle, so the general existence theory
   (Gilbarg–Trudinger, Theorem 6.13) is not needed (`informal-statements.tex`, (A2)).
6. **Elliptic estimates.** Where the paper uses "standard elliptic estimates" (Propositions 5.1
   and 5.6), the formalisation proves what it needs (chapter E of `BLUEPRINT.md`): a weak maximum
   principle, an interior gradient estimate, barriers at boundary circles, and a regularity result
   that makes locally uniform limits of solutions classical solutions, by way of distributional
   solutions (`informal-statements.tex`, (A2)–(A4)).
7. **Intermediate results** are proved in the form that the main theorems need. For example,
   Propositions 3.4 and 4.4 are proved with upper envelopes only, without the leading
   coefficients. Proposition 5.1 is proved for existence and the bound (5.3), but not for the
   representation of the modes through (4.16).

### From the earlier literature

The paper cites [1, 9] for the profile and [4, 14] for nondegeneracy. For nondegeneracy, see
items 1 and 2 above.

1. **Existence of the profile** (Theorem V; node V4). Chen–Elliott–Qi [1, §2] shoot from the
   origin. They use Bessel functions for small slopes, differentiability in the slope with a
   maximum principle for `∂_α w` for large slopes, and the implicit function theorem for openness.
   The Lean proof also shoots from the origin, but replaces these tools with comparison bounds
   derived from (1.3) alone and with continuous dependence on the slope. It needs `w ∈ C²` only.
2. **Uniqueness of the profile** (Theorem V; node V11). Chen–Elliott–Qi [1, §4] show that the
   set of admissible slopes is an interval, using monotonicity in the slope, and then that it is a
   single point. The Lean proof first shows that every profile is positive (item 3). It then
   compares two positive profiles `w₁, w₂` through a pointwise form of the Picone and
   Brezis–Oswald identity. With `aᵢ = wᵢ'/wᵢ`, the function `F = r(a₁ − a₂)(w₁² − w₂²)` satisfies
   `F' ≥ r(w₁² − w₂²)²` and tends to `0` at both ends, so `w₁ = w₂`. No integrals are needed.
3. **Positivity of every profile** (Corollary V′; node V6). Hervé–Hervé [9, p. 428] prove
   uniqueness among all real solutions, with no sign condition. Here positivity is proved first,
   by the reflection argument of [9, Prop. 3] and [1, Lemma 5.4], applied once, at the last zero of
   `w`.

---

## References

Numbered as in the paper's bibliography.

- [1] X. Chen, C. M. Elliott, T. Qi, Shooting method for vortex solutions of a complex-valued
  Ginzburg–Landau equation, Proc. R. Soc. Edinb., Sect. A 124 (1994) 1075–1088.
- [4] M. del Pino, P. Felmer, M. Kowalczyk, Minimality and non-degeneracy of degree-one
  Ginzburg–Landau vortex as a Hardy's type inequality, Int. Math. Res. Not. 30 (2004) 1511–1527.
- [9] R.-M. Hervé, M. Hervé, Étude qualitative des solutions réelles d'une équation
  différentielle liée à l'équation de Ginzburg–Landau, Ann. Inst. Henri Poincaré, Anal. Non
  Linéaire 11 (1994) 427–440.
- [11] P. Mironescu, On the stability of radial solutions of the Ginzburg–Landau equation,
  J. Funct. Anal. 130 (1995) 334–344.
- [14] F. Pacard, T. Rivière, *Linear and Nonlinear Aspects of Vortices. The Ginzburg–Landau
  Model*, Progress in Nonlinear Differential Equations and Their Applications, vol. 39,
  Birkhäuser, Boston, MA, 2000.
