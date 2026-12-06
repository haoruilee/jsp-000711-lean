# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000711**
(Erdős Problem #858: maximum reciprocal sum of admissible subsets of $\{1, \dots, N\}$ and
$o(\log N)$ reciprocal growth for infinite admissible sets).

## Upstream Lean Libraries (Imported via Lake)

1. **`google-deepmind/formal-papers` (`PaperLib`)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC)
   - Modules imported as library dependencies:
     - `PaperLib.NumberTheory.EulerProduct.HarmonicInterval` (effective Mertens prime-reciprocal interval estimates `EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le` and `EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le`)

2. **`TauCetiProject/TauCeti`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0

3. **`leanprover-community/mathlib4`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/858.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright 2025 The Formal Conjectures Authors)
  - Used as the reference specification for the formal statement shapes (`IsAdmissible`, `M`,
    `erdos_858`, `erdos_858.variants.positive`, and `erdos_858.variants.infinite`).

## Mathematical Sources Credited

- **Przemysław Chojecki and GPT-5.4 Pro**, *The Asymptotic Constant in Erdős Problem #858*
  (2026), https://www.ulam.ai/research/erdos858-asymptotic-v2.pdf and
  https://www.erdosproblems.com/forum/thread/858. Establishes the sharp asymptotic
  $M(N) = (c_2 + o(1)) \log N$ with explicit $c_2 = \frac{1}{2} + \int_{\alpha_2}^{1/2} (1 - \Phi(u))\,du > 0$
  via discrete divergence on the universal ancestor tree.
- **Ralph Alexander**, *Density and multiplicative structure of sets of integers*, Acta Arith.
  12 (1966/67), 321–332 (`[Al66]`). Proves $\sum_{n \in A \cap [1, N]} \frac{1}{n} = o(\log N)$
  for infinite admissible sets $A \subseteq \mathbb{N}_+$.
- **Paul Erdős, András Sárközy, and Endre Szemerédi**, *On the solvability of certain equations
  in sequences of positive upper logarithmic density*, J. London Math. Soc. 43 (1968), 71–78
  (`[ESS68]`). Independently proves the $o(\log N)$ bound for infinite admissible sets and
  multiplicative lower bounds on finite horizons.
- **Felix Behrend**, *On sequences of numbers not divisible by another*, J. London Math. Soc.
  10 (1935), 42–45 (`[Be35]`). Classical $O(\log N / \sqrt{\log \log N})$ upper bound for the
  stronger primitive-set condition.
