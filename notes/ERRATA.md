# Errata in the paper

Errata found while blueprinting del Pino, Juneman, Musso, *Solvability for the Ginzburg–Landau
equation linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105,
[doi:10.1016/j.jfa.2025.111105](https://doi.org/10.1016/j.jfa.2025.111105),
[arXiv:2410.12646](https://arxiv.org/abs/2410.12646).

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

---

## E-1: Lemma 3.6, growing polynomial column at infinity

**Printed** ((3.14), second column; also the proof on p. 11):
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

## E-2: Lemma 4.5 at `k = 2`, first column at the origin

**Printed** ((4.11), first column):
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

## E-3: sign in the variation-of-parameters formula for mode 0 (p. 8)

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

---

## Checked, not an erratum: Lemma 3.5

The 24 November blueprint flagged Lemma 3.5 ((3.12), mode `k = 1` at the origin) for possible
resonances. A full check finds that the printed expansions are correct; the author approved
dropping the flag on 12 Dec 2026. `BLUEPRINT.md`, node T2, records the reason.
