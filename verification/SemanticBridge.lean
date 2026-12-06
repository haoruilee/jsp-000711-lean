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
import JSP000711

/-!
# Independent Semantic Bridge for JSP-000711 (Erdős Problem #858)

Verifies without modifying any file of proof commit `93e5aa812ed1e168aa4d00cc3337339000b6b782` that:
1. `Erdos858.erdos_858`, `Erdos858.erdos_858.variants.positive`, and
   `Erdos858.erdos_858.variants.infinite` match the verbatim definitions and theorem statements
   of `FormalConjectures/ErdosProblems/858.lean` (`rfl`).
2. Both the finite-horizon positive-constant asymptotic (`[Er70]` / Chojecki & GPT-5.4 Pro) and
   the infinite $o(\log N)$ theorem (`[Al66]`, `[ESS68]`) also hold verbatim under the classical
   `Nat.minFac`-free formulation forbidding solutions to $a t = b$ ($a, b \in A$, $t > 1$) whose
   prime factors all exceed $a$.
-/

namespace JSP000711Audit

open Asymptotics Finset Filter Real
open scoped Topology

/-- Classical `Nat.minFac`-free admissibility predicate on finite sets:
there is no solution to `a * t = b` with `a, b ∈ A`, `1 < t`, and every prime factor of `t`
strictly greater than `a`. -/
def classicalAdmissibleFinset (A : Finset ℕ) : Prop :=
  ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ t : ℕ, 1 < t ∧ a * t = b ∧ ∀ p : ℕ, p.Prime → p ∣ t → a < p

/-- Classical maximum reciprocal sum over `classicalAdmissibleFinset` subsets of `{1, ..., N}`. -/
noncomputable def classicalM (N : ℕ) : ℝ :=
  sSup {m | ∃ A ⊆ Finset.Icc 1 N, classicalAdmissibleFinset A ∧ ∑ n ∈ A, (1 : ℝ) / n = m}

theorem classicalAdmissibleFinset_iff_isAdmissible {A : Finset ℕ} (hA1 : ∀ n ∈ A, 1 ≤ n) :
    classicalAdmissibleFinset A ↔ Erdos858.IsAdmissible A := by
  unfold classicalAdmissibleFinset Erdos858.IsAdmissible
  constructor
  · intro hno a ha b hb t hmul
    rcases eq_or_ne t 0 with rfl | ht0
    · exfalso
      have hb1 := hA1 b hb
      simp at hmul
      omega
    · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr ht0) with h1 | ht1
      · rw [← h1, Nat.minFac_one]
        exact hA1 a ha
      · by_contra hlt
        push Not at hlt
        refine hno ⟨a, ha, b, hb, t, ht1, hmul, fun p hp hdvd => ?_⟩
        exact hlt.trans_le (Nat.minFac_le_of_dvd hp.two_le hdvd)
  · rintro hadm ⟨a, ha, b, hb, t, ht1, hmul, hall⟩
    have hmin_pr : t.minFac.Prime := Nat.minFac_prime ht1.ne'
    have hgt : a < t.minFac := hall t.minFac hmin_pr (Nat.minFac_dvd t)
    have hle : t.minFac ≤ a := hadm a ha b hb t hmul
    omega

theorem classicalM_eq (N : ℕ) : classicalM N = Erdos858.M N := by
  unfold classicalM Erdos858.M
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun A => and_congr_right fun hsub => and_congr_left fun _ => ?_
  exact classicalAdmissibleFinset_iff_isAdmissible fun n hn => (Finset.mem_Icc.mp (hsub hn)).1

/-- **Classical Finite-Horizon Asymptotic Theorem with Positive Constant**:
stated directly with `classicalM` (`Nat.minFac`-free). -/
theorem classical_erdos_858_positive :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ => classicalM N / Real.log N) atTop (𝓝 c) := by
  obtain ⟨c, hc_pos, hlim⟩ := Erdos858.erdos_858.variants.positive
  exact ⟨c, hc_pos, hlim.congr fun N => by rw [classicalM_eq]⟩

open scoped Classical in
/-- **Classical Alexander–Erdős–Sárközy–Szemerédi Infinite Theorem (`[Al66]`, `[ESS68]`)**:
stated directly with explicit prime-factor quantification (`Nat.minFac`-free). -/
theorem classical_erdos_858_infinite (A : Set ℕ) (hA : A.Infinite) (hA_pos : ∀ n ∈ A, 1 ≤ n)
    (hno : ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ t : ℕ, 1 < t ∧ a * t = b ∧ ∀ p : ℕ, p.Prime → p ∣ t → a < p) :
    (fun N : ℕ => ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
      fun N : ℕ => Real.log N := by
  have h0 : 0 ∉ A := fun h0 => by have := hA_pos 0 h0; omega
  refine Erdos858.erdos_858.variants.infinite A hA h0 fun a ha b hb t hmul => ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · exfalso; have := hA_pos b hb; simp at hmul; omega
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr ht0) with h1 | ht1
    · rw [← h1, Nat.minFac_one]; exact hA_pos a ha
    · by_contra hlt
      push Not at hlt
      exact hno ⟨a, ha, b, hb, t, ht1, hmul, fun p hp hdvd =>
        hlt.trans_le (Nat.minFac_le_of_dvd hp.two_le hdvd)⟩

/-- Verbatim definitional (`rfl`) checks against `FormalConjectures/ErdosProblems/858.lean`. -/
theorem fc_erdos_858_defeq :
    (∃ c : ℝ, Tendsto (fun N : ℕ ↦
      sSup {m | ∃ A ⊆ Finset.Icc 1 N,
        (∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) ∧
        ∑ n ∈ A, (1 : ℝ) / n = m} / log N) atTop (nhds c)) :=
  Erdos858.erdos_858

theorem fc_positive_defeq :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ ↦
      sSup {m | ∃ A ⊆ Finset.Icc 1 N,
        (∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) ∧
        ∑ n ∈ A, (1 : ℝ) / n = m} / log N) atTop (nhds c)) :=
  Erdos858.erdos_858.variants.positive

open scoped Classical in
theorem fc_infinite_defeq :
    (∀ (A : Set ℕ), A.Infinite → 0 ∉ A →
      (∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) →
      (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
        fun N : ℕ ↦ log N) :=
  Erdos858.erdos_858.variants.infinite

/-- info: 'JSP000711Audit.fc_erdos_858_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_erdos_858_defeq

/-- info: 'JSP000711Audit.fc_positive_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_positive_defeq

/-- info: 'JSP000711Audit.fc_infinite_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_infinite_defeq

/-- info: 'JSP000711Audit.classical_erdos_858_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_erdos_858_positive

/-- info: 'JSP000711Audit.classical_erdos_858_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_erdos_858_infinite

end JSP000711Audit
