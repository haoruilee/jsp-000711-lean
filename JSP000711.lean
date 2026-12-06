/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000711.Defs
public import JSP000711.AsymptoticConstant
public import JSP000711.InfiniteVariant
public import JSP000711.Main

/-!
# JSP-000711: Erdős Problem #858 — Maximum Reciprocal Sum of Admissible Subsets

Root module exporting the complete, `sorry`-free Lean 4 proof of Erdős Problem #858 (`JSP-000711`),
covering all three `@[category research solved]` theorems in `FormalConjectures/ErdosProblems/858.lean`:

1. `Erdos858.erdos_858` — existence of the asymptotic limit
   $\lim_{N \to \infty} M(N) / \log N = c_2$.
2. `Erdos858.erdos_858.variants.positive` — strict positivity $0 < c_2$ of the limiting constant
   $c_2 = \frac{1}{2} + \int_{\alpha_2}^{1/2} (1 - \Phi(u))\,du$, where $\alpha_2 \in (1/4, 1/3)$
   is the unique root of $\Phi(\alpha_2) = 1$.
3. `Erdos858.erdos_858.variants.infinite` — Alexander [Al66] and Erdős–Sárközy–Szemerédi [ESS68]:
   for every infinite admissible set $A \subseteq \mathbb{N}_+$,
   $\sum_{n \in A \cap [1, N]} \frac{1}{n} = o(\log N)$.
-/

@[expose] public section

/-- info: 'Erdos858.erdos_858' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos858.erdos_858

/-- info: 'Erdos858.erdos_858.variants.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos858.erdos_858.variants.positive

/-- info: 'Erdos858.erdos_858.variants.infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos858.erdos_858.variants.infinite
