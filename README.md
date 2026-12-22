# Local Non-Uniqueness and Finite-Jet Non-Determination of 4D Pure-Vacuum Spacetimes Containing an Extremal Kerr Killing Horizon

Standalone MIT-licensed Lean 4.35.0 formalization over Mathlib resolving in the negative the local vacuum uniqueness question posed by J. Lucietti (*Gen. Relativ. Gravit.* **58**(7), Paper No. 79, July 2026, `doi:10.1007/s10714-026-03584-5`: *"is the extremal Kerr black hole solution the unique vacuum spacetime that contains an extremal Kerr Killing horizon?"*) and establishing the four-dimensional pure-vacuum ($\operatorname{Ric}(g) = 0$, $\Lambda = 0$) failure of finite-order $C^k$ horizon-jet determination across a compact $S^2$ extremal Kerr Killing horizon.

## Formal Statement

The single compared declaration in [`Challenge.lean`](Challenge.lean) (depending exclusively on Lean 4 core and Mathlib) is `ExtremalKerrHorizonNonuniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness`:

For every extremal Kerr rotation scale $a_0 > 0$, jet order $k \in \mathbb{N}$, and family dimension $d \in \mathbb{N}$, there exist a $d$-parameter family of metric tensor fields $g : (\operatorname{Fin} d \to \mathbb{R}) \to \operatorname{Bool} \to \operatorname{Sym2Field4}$ in North (`true`) and South (`false`) stereographic polar charts $(v, r, X, Y)$ covering $\mathbb{R} \times \mathbb{R} \times S^2$ and collar half-widths $r_* : (\operatorname{Fin} d \to \mathbb{R}) \to \mathbb{R}$ with $r_*(p) > 0$ such that:

1. **Two-sided $C^\infty(S^2)$ pure-vacuum collars and degenerate ($\kappa = 0$) Killing horizons**: For every $p \in \mathbb{R}^d$ and both charts $b \in \{\text{true}, \text{false}\}$, on the two-sided open polar collar $\Omega_p = \{z \in \mathbb{R}^4 : |z_1| < r_*(p)\}$ (covering both poles $(v, r, 0, 0)$), $g(p, b)$ satisfies the 4D pure-vacuum Einstein equations (`SatisfiesEinsteinVacuum4`), admits $H = \{z \in \mathbb{R}^4 : z_1 = 0\}$ as a smooth embedded degenerate ($\kappa = 0$) Killing horizon with null generator $\partial_v$ (`IsDegenerateKillingHorizon4`), and glues smoothly between South and North charts on $\{(z_2)^2 + (z_3)^2 \neq 0\}$ via `stereoTransition4`.
2. **Basepoint $p = 0$ is textbook extremal Kerr ($M = a = a_0$)**: On $\{|z_1| < r_*(0)\}$, $g(0, b)$ pulls back the affine-adapted textbook ingoing Eddington–Finkelstein extremal Kerr metric `standardIngoingEFExtremalKerrMetric4 a₀` via `stereoToCylX4 b` (on $\{z_2 \neq 0\}$) and `stereoToCylY4 b` (on $\{z_3 \neq 0\}$), while `standardIngoingEFExtremalKerrMetric4 a₀` pulls back via `blToIngoingEF4 a₀` on `blExtremalKerrDomain4 a₀` to textbook exterior Boyer–Lindquist extremal Kerr `boyerLindquistExtremalKerrMetric4 a₀`.
3. **Exact $C^k$ 4D spacetime horizon-jet agreement across all of $S^2$**: For every $p \in \mathbb{R}^d$, chart $b$, horizon point $z$ with $z_1 = 0$ (including both poles), derivative order $j \le k$, and indices $\mu, \nu \in \operatorname{Fin} 4$,
   $$\operatorname{iteratedFDeriv}\;\mathbb{R}\;j\;(\lambda w \mapsto g(p, b, w)_{\mu\nu})\;z = \operatorname{iteratedFDeriv}\;\mathbb{R}\;j\;(\lambda w \mapsto g(0, b, w)_{\mu\nu})\;z.$$
4. **Unconditional pairwise unmarked local $C^m$ ($2 \le m \le \infty$) non-isometry across $S^2$**: For all distinct $p_1 \neq p_2 \in \mathbb{R}^d$, every $m \in \mathbb{N}_\infty$ with $2 \le m$, any charts $b_1, b_2$, any horizon point $z_0$ ($z_0(1) = 0$, including both poles), any open neighborhoods $U_1 \subseteq \Omega_{p_1}$ ($z_0 \in U_1$) and $U_2 \subseteq \Omega_{p_2}$, and any map $\psi : \mathbb{R}^4 \to \mathbb{R}^4$, $\psi$ is not an unmarked local $C^m$ diffeomorphism-isometry `IsLocalIsometry4 m (g p₁ b₁) (g p₂ b₂) U₁ U₂ ψ` (oriented or unoriented, with no Killing-field or horizon-preservation hypothesis).

## Scope Boundary and Literature Context

- **Contrasting $\Lambda > 0$ rigidity**: Katona and Lucietti (*Lett. Math. Phys.* **114**:18, 2024, `doi:10.1007/s11005-023-01761-0`) and Zhou (`arXiv:2611.11495v2`, Dec 2026) proved local rigidity and finite transverse-jet determination for 4D extremal horizons on the $\Lambda > 0$ branch, while Zhou constructed finite-jet non-determination families only in dimensions $\ge 6$. The formalization here establishes the 4D $\Lambda = 0$ pure-vacuum counterpart.
- **Comparison with formal expansions and exterior distorted Kerr metrics**: Gutowski, Saelim, and Wolf (*Class. Quantum Grav.* **43** (2026) 025002, `doi:10.1088/1361-6382/ae3046`) studied formal axisymmetric Gaussian-null expansions through $O(r^3)$, and Tomimatsu (`doi:10.1016/0375-9601(84)90134-8`), Bretón–Denisova–Manko (`doi:10.1016/S0375-9601(97)00227-2`), Bretón–García–Manko–Denisova (`doi:10.1103/PhysRevD.57.3382`), and Abdolrahimi–Kunz–Nedkova–Tzounis (`doi:10.1088/1475-7516/2015/12/009`) studied exterior Weyl/prolate distorted Kerr metrics whose coordinates degenerate at extremality, the horizon, and the poles.
- **Out of scope**: This theorem constructs local two-sided $C^\infty$ pure-vacuum collars ($\Lambda = 0$) around a compact $S^2$ extremal Kerr horizon; it does not assert global asymptotic flatness (global uniqueness of asymptotically flat stationary extremal black holes is outside scope), does not cover $\Lambda \neq 0$, and does not classify all local vacuum extensions.

## Verification

- **Toolchain**: Lean `v4.35.0`, Mathlib `v4.35.0` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).
- **Comparator target**: [`comparator.json`](comparator.json) compares `ExtremalKerrHorizonNonuniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness` between [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) with permitted axioms `propext`, `Quot.sound`, and `Classical.choice`, zero `sorry` outside `Challenge.lean`, zero `native_decide`, and zero `_private` constants in `Challenge.lean`.
- **Build**: `lake build Challenge Solution` and `lake comparator --config comparator.json`.

## Repository Layout

| Path | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | Self-contained Mathlib-only specification and headline theorem (`sorry` placeholder for Comparator) |
| [`Solution.lean`](Solution.lean) | Sorry-free proof of `ExtremalKerrHorizonNonuniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness` |
| [`ExtremalKerrHorizonNonuniquenessImpl/ChallengeDefs.lean`](ExtremalKerrHorizonNonuniquenessImpl/ChallengeDefs.lean) | Exact definition prefix matching `Challenge.lean` |
| [`ExtremalKerrHorizonNonuniquenessImpl/BlackHoleUniqueness/`](ExtremalKerrHorizonNonuniquenessImpl/BlackHoleUniqueness/) | 18-module transitive proof closure adapted from `tomato414941/truth-mines` commit `5ee8f34b7f5d74dcbf1f24db78ceb82ca61d43db` |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Palomar Registry v0.4 metadata, provenance, and AI-automation disclosure |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |

## Provenance and Attribution

- **Upstream formalization**: Adapted from `TruthMines/BlackHoleUniqueness` in `tomato414941/truth-mines` at commit `5ee8f34b7f5d74dcbf1f24db78ceb82ca61d43db` (2026-12-22), sponsored and maintained by Toru Tanaka (`ORCID: 0009-0000-1892-9641`).
- **Companion manuscript**: `papers/black-hole-uniqueness` in `tomato414941/truth-mines` at commit `0cb06683e527c672dba89e79d06aa287dd3045a2` (2026-12-22).
- **AI automation & review status**: AI agent workflows under human sponsorship contributed across formalization, proof engineering, and standalone packaging (detailed in [`formalization.yaml`](formalization.yaml)); no independent human mathematical peer review has been performed (`review.status: unreviewed`).
- **License**: MIT ([`LICENSE`](LICENSE)).
