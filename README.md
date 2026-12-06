# JSP-000711 (Erdős Problem #858) — Lean 4 Formalization

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **JSP-000711** ([Erdős Problem #858](https://www.erdosproblems.com/858)), proving **all three** `@[category research solved]` theorems in [`FormalConjectures/ErdosProblems/858.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/858.lean):
- the sharp finite-horizon asymptotic formula $M(N) = (c_2 + o(1)) \log N$ (Chojecki and GPT-5.4 Pro, [forum thread 858](https://www.erdosproblems.com/forum/thread/858) / [`erdos858-asymptotic-v2.pdf`](https://www.ulam.ai/research/erdos858-asymptotic-v2.pdf)),
- strict positivity $0 < c_2$ of the limiting constant (`Erdos858.erdos_858.variants.positive`), and
- the infinite admissible-set theorem $\sum_{n \in A \cap [1, N]} \frac{1}{n} = o(\log N)$ of Alexander (`[Al66]`) and Erdős, Sárközy, and Szemerédi (`[ESS68]`, `Erdos858.erdos_858.variants.infinite`).

## Main Theorems

For a finite set $A \subseteq \{1, \dots, N\}$, define admissibility
$$\mathrm{IsAdmissible}(A) \;:\Longleftrightarrow\; \forall a \in A,\ \forall b \in A,\ \forall t \in \mathbb{N},\ a t = b \longrightarrow P^-(t) \le a,$$
and let $M(N) = \sup\left\{ \sum_{n \in A} \frac{1}{n} \;\middle|\; A \subseteq \{1, \dots, N\},\ \mathrm{IsAdmissible}(A) \right\}$, matching `FormalConjectures/ErdosProblems/858.lean` definitionally (`rfl`).

Define on $[1/4, 1/2]$ the continuous, strictly decreasing prime–semiprime weight function
$$\Phi(u) = \log\frac{1 - u}{u} + \mathbf{1}_{u \le 1/3} \int_u^{(1-u)/2} \frac{1}{v} \log\frac{1 - u - v}{v}\,dv,$$
let $\alpha_2 \in (1/4, 1/3)$ be the unique root of $\Phi(\alpha_2) = 1$, and set
$$c_2 = \frac{1}{2} + \int_{\alpha_2}^{1/2} (1 - \Phi(u))\,du > 0.$$

All three target theorems from `FormalConjectures/ErdosProblems/858.lean` are proved in `JSP000711/Main.lean` and re-exported in the `Erdos858` and `JSP000711` namespaces:

1. **`Erdos858.erdos_858`** / **`JSP000711.tendsto_M_div_log_c2`**:
   ```lean
   theorem erdos_858 : ∃ c : ℝ, Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c)
   ```
2. **`Erdos858.erdos_858.variants.positive`** / **`JSP000711.c2_pos`**:
   ```lean
   theorem erdos_858.variants.positive :
       ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c)
   ```
3. **`Erdos858.erdos_858.variants.infinite`** / **`JSP000711.erdos_858_infinite`** (`[Al66]`, `[ESS68]`):
   ```lean
   theorem erdos_858.variants.infinite (A : Set ℕ) (hA : A.Infinite) (h0 : 0 ∉ A)
       (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) :
       (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
         fun N : ℕ ↦ log N
   ```

All three theorems depend only on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` trust extensions.

## Architecture & Reuse of `google-deepmind/formal-papers` (`PaperLib`)

| Module | Contents |
| --- | --- |
| `JSP000711/Defs.lean` | Definitions `IsAdmissible`, `M`, `StrictPrec`, `Prec`; chain-of-ancestors property and universal ancestor tree `parent`; discrete divergence representation `sum_inv_eq_sum_div_upset` and numerical frontier identity `sum_inv_frontier_eq_sum_div_Ioc`; prime and prime–semiprime child characterizations (`parent_mul_prime`, `parent_mul_semiprime`, `mul_inflow_eq_P_add_Q`) above $N^{1/4}$. |
| `JSP000711/AsymptoticConstant.lean` | Analytic properties of $\Phi$ on $[1/4, 1/2]$ (`strictAntiOn_Phi`, explicit $38$-Lipschitz bound `abs_Phi_sub_le`, unique root `alpha2`, explicit constant `c2` and `c2_pos`); uniform interval Mertens estimates via [`PaperLib.NumberTheory.EulerProduct.HarmonicInterval`](https://github.com/google-deepmind/formal-papers) (`EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le`); uniform prime–semiprime asymptotics `exists_uniform_P_add_Q_approx` and harmonic Riemann sum convergence `exists_harmonic_Phi_riemann_approx`. |
| `JSP000711/InfiniteVariant.lean` | Smooth–rough factorization, Mertens Euler-product bound $\prod_{p \le B} (1 - 1/p)^{-1} \le C_M \log B$ from `PaperLib.NumberTheory.EulerProduct.HarmonicInterval`, pairwise disjoint smooth-descendant tree packing across lacunary dyadic shells, and full proof of `erdos_858_infinite` (`[Al66]`, `[ESS68]`). |
| `JSP000711/Main.lean` | Negative divergence below $N^{1/4}$ (`exists_div_lt_zero_le_quarter`), optimal sign-change threshold $K_N \in [\lfloor N^{1/4} \rfloor, \lfloor \sqrt{N} \rfloor]$ and frontier attainment `M_eq_sum_div_Ioc_KN`, threshold exponent convergence $\log K_N / \log N \to \alpha_2$ (`tendsto_log_KN_div_log_N`), main asymptotic `tendsto_M_div_log_c2`, and `Erdos858` namespace exports. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`).
- Pinned dependencies in `lakefile.toml` and `lake-manifest.json`: `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Fast Build (with upstream prebuilt caches)
```bash
lake exe cache get
lake build
```
To bulk-unpack `PaperLib` `.olean` archives upfront as well, run `lake exe cache get --unpack-deps && lake build`. To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Axiom, Linter & Semantic-Bridge Verification
```bash
lake exe axioms --root JSP000711
lake exe runLinter --no-build JSP000711.Main
lake exe module-system JSP000711.Main
lake env lean --trust=0 JSP000711.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000711
#check @Erdos858.erdos_858
#check @Erdos858.erdos_858.variants.positive
#check @Erdos858.erdos_858.variants.infinite
#print axioms Erdos858.erdos_858
#print axioms Erdos858.erdos_858.variants.positive
#print axioms Erdos858.erdos_858.variants.infinite
EOF
```

## License & Attribution
- **Mathematical solvers**: Przemysław Chojecki and GPT-5.4 Pro (finite-horizon asymptotic formula $M(N) = (c_2 + o(1)) \log N$ with $c_2 > 0$); Ralph Alexander (`[Al66]`) and Paul Erdős, András Sárközy, & Endre Szemerédi (`[ESS68]`, infinite admissible-set $o(\log N)$ theorem).
- **Lean 4 formalization**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party dependency notices are recorded in `THIRD_PARTY.md`.
