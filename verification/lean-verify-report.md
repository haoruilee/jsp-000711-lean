# Pre-Submission `lean-verify` Report — JSP-000711 (Erdős Problem #858)

## Verdict

**Verification passed.**

At proof commit **`93e5aa812ed1e168aa4d00cc3337339000b6b782`** (`https://github.com/haoruilee/jsp-000711-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization fully proves **all three** `@[category research solved]` theorems of **JSP-000711** ([Erdős Problem #858](https://www.erdosproblems.com/858)) in [`FormalConjectures/ErdosProblems/858.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/858.lean):
1. **Finite-horizon asymptotic formula** (`Erdos858.erdos_858` / `JSP000711.tendsto_M_div_log_c2`, Chojecki and GPT-5.4 Pro 2026, [`erdos858-asymptotic-v2.pdf`](https://www.ulam.ai/research/erdos858-asymptotic-v2.pdf)),
2. **Strict positivity of the limiting constant** (`Erdos858.erdos_858.variants.positive` / `JSP000711.c2_pos`, $c_2 = \frac{1}{2} + \int_{\alpha_2}^{1/2} (1 - \Phi(u))\,du > 0$), and
3. **Infinite admissible-set $o(\log N)$ theorem** (`Erdos858.erdos_858.variants.infinite` / `JSP000711.erdos_858_infinite`, Alexander 1966 `[Al66]` and Erdős, Sárközy, & Szemerédi 1968 `[ESS68]`).

All modules build cleanly without modification (`lake exe cache get && lake build`), pass `--trust=0` elaboration/import checking, pass `lake exe axioms --root JSP000711` (344 local declarations and 11,472 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass all 19 Mathlib linters (`lake exe runLinter --no-build` on `JSP000711.Defs`, `JSP000711.InfiniteVariant`, `JSP000711.AsymptoticConstant`, `JSP000711.Main`, and `JSP000711`) and `lake exe module-system JSP000711`, pass the `skills/lean-verify/scripts/audit.py` target-scoped check from `TheJustinSunPrize/awards`, pass the standalone classical `Nat.minFac`-free bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `93e5aa812ed1e168aa4d00cc3337339000b6b782` add only `verification/` documentation and semantic-bridge checks; every proof file `JSP000711.lean` and `JSP000711/*.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remain bit-for-bit identical to proof commit `93e5aa812ed1e168aa4d00cc3337339000b6b782`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000711` asks: *"How large can an integer set's reciprocal sum be when the specified pairs linked by large prime factors and divisibility are forbidden?"*, credits `Przemyslaw Chojecki and GPT-5.4 Pro (asymptotic formula)`, and cites `[Al66]` and `[ESS68]` in `Publication details`.
   - `Erdos858.IsAdmissible`, `Erdos858.M`, `Erdos858.erdos_858`, `Erdos858.erdos_858.variants.positive`, and `Erdos858.erdos_858.variants.infinite` in `JSP000711/Main.lean` match `FormalConjectures/ErdosProblems/858.lean` definitionally (`rfl`).
   - In addition, `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0) machine-checks without modifying any proof file that Commit `93e5aa812ed1e168aa4d00cc3337339000b6b782` also establishes the `Nat.minFac`-free classical formulations (`classical_erdos_858_positive` and `classical_erdos_858_infinite`) stated purely via prime divisibility (`¬ ∃ a ∈ A, ∃ b ∈ A, ∃ t > 1, a * t = b ∧ ∀ p, p.Prime → p ∣ t → a < p`).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `93e5aa812ed1e168aa4d00cc3337339000b6b782`.
   - `lake exe cache get && lake build` succeeded across all 18,956 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 JSP000711.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` exited with code 0.
   - `lake exe axioms --root JSP000711` audited all 5 local modules (344 declarations) and 11,472 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe runLinter --no-build` passed across all 5 modules (`Defs`, `InfiniteVariant`, `AsymptoticConstant`, `Main`, `JSP000711`), and `lake exe module-system JSP000711` passed cleanly.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) verified all five exported target declarations (`Erdos858.erdos_858`, `Erdos858.erdos_858.variants.positive`, `Erdos858.erdos_858.variants.infinite`, `JSP000711.tendsto_M_div_log_c2`, `JSP000711.c2_pos`) with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Both the finite-horizon extremal asymptotic with explicit positive limit $c_2 > 0$ and the infinite-set $o(\log N)$ theorem are completely formalized from standard axioms without unproved assumptions.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000711` (`problems/catalog-0701-0800.md`), `[Al66]`, `[ESS68]`, Chojecki's streamlined exposition (`erdos858-asymptotic-v2.pdf`), and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/858.lean`).
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `JSP000711.lean`, standalone classical semantic-bridge check, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external checker note**: `lake env lean --trust=0 JSP000711.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` passed (exit code 0). Note on `leanchecker`: in `leanprover/lean4:v4.36.0`, invoking `leanchecker` directly on downstream `module`-system `.olean` files crashes with signal 11 (exit 139), a toolchain binary limitation on `module` headers rather than a proof error; transitive axiom inspection (`#print axioms`) and `--trust=0` elaboration both pass cleanly.
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were hydrated from Google DeepMind's official `lake exe cache get` release artifacts, and all `JSP000711.*` modules were compiled from clean source.

## Target & File Hashes (Commit `93e5aa812ed1e168aa4d00cc3337339000b6b782`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `b7fe6f9220d784ccb676738be374c9474e4d6f5257ec801b9b088c2033befa6e`
- `lake-manifest.json`: `aef28f2cd3f5930e3c6368a8a2d7828d5133ead0f6aec811aff7e85d22375709`
- `JSP000711/AsymptoticConstant.lean`: `09aa30bd1698ff931249869709814d4e0c3d562b8a7550121b1d7b49504e3583`
- `JSP000711/Main.lean`: `a542976e9bd1f85e406e9a8fb90c025698f4574ffa81638e72a8e77f37a1e951`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos858.erdos_858` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos858.erdos_858.variants.positive` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos858.erdos_858.variants.infinite` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000711.tendsto_M_div_log_c2` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000711.c2_pos` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
