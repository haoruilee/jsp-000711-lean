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

public import Mathlib

/-!
# Definitions, Universal Ancestor Tree, and Discrete Divergence Identity for JSP-000711 (Erdős #858)

Develops the combinatorial core for Erdős Problem #858:
* `JSP000711.IsAdmissible` and `JSP000711.M`, matching `FormalConjectures/ErdosProblems/858.lean`
  definitionally (`rfl`).
* The partial order `Prec a b` ($a \preceq b \iff 1 \le a \land (a = b \lor \exists t > 1,\ a t = b \land a < P^-(t))$),
  its chain-of-ancestors property, and the universal parent function `parent n` making $\{1, \dots, N\}$
  a rooted tree at $1$.
* The discrete divergence representation `sum_inv_eq_sum_div_upset` for every admissible subset
  $A \subseteq \{1, \dots, N\}$ and the frontier formula `sum_inv_frontier_eq_sum_div_Ioc`.
* Exact prime and prime-semiprime child characterizations (`parent_mul_prime`,
  `inflow_eq_P_add_Q_div`) above the quarter-power layer $a > N^{1/4}$.
-/

@[expose] public section

namespace JSP000711

open Finset Filter Real
open scoped Topology

/-- `A` has no solution to `a * t = b` with `a, b ∈ A` and `t.minFac > a`.
Matches `Erdos858.IsAdmissible` in `FormalConjectures/ErdosProblems/858.lean` verbatim (`rfl`). -/
def IsAdmissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a

/-- Maximum of `∑ n ∈ A, (1 : ℝ) / n` over all admissible `A ⊆ Finset.Icc 1 N`.
Matches `Erdos858.M` in `FormalConjectures/ErdosProblems/858.lean` verbatim (`rfl`). -/
noncomputable def M (N : ℕ) : ℝ :=
  sSup {m | ∃ A ⊆ Finset.Icc 1 N, IsAdmissible A ∧ ∑ n ∈ A, (1 : ℝ) / n = m}

/-- Strict ancestor relation `a ≺ b`: `1 ≤ a` and `b = a * t` for some `t > 1` with `a < t.minFac`. -/
def StrictPrec (a b : ℕ) : Prop :=
  1 ≤ a ∧ ∃ t : ℕ, 1 < t ∧ a * t = b ∧ a < t.minFac

/-- Weak ancestor relation `a ⪯ b`: `1 ≤ a` and either `a = b` or `StrictPrec a b`. -/
def Prec (a b : ℕ) : Prop :=
  1 ≤ a ∧ (a = b ∨ StrictPrec a b)

lemma StrictPrec.one_le_left {a b : ℕ} (h : StrictPrec a b) : 1 ≤ a := h.1

lemma StrictPrec.lt {a b : ℕ} (h : StrictPrec a b) : a < b := by
  rcases h with ⟨ha, t, ht, rfl, _⟩
  exact lt_mul_of_one_lt_right ha ht

lemma StrictPrec.prec {a b : ℕ} (h : StrictPrec a b) : Prec a b :=
  ⟨h.1, Or.inr h⟩

lemma prec_refl {a : ℕ} (ha : 1 ≤ a) : Prec a a := ⟨ha, Or.inl rfl⟩

lemma Prec.one_le_left {a b : ℕ} (h : Prec a b) : 1 ≤ a := h.1

lemma Prec.le {a b : ℕ} (h : Prec a b) : a ≤ b := by
  rcases h with ⟨_, rfl | hst⟩
  · exact le_rfl
  · exact hst.lt.le

lemma Prec.one_le_right {a b : ℕ} (h : Prec a b) : 1 ≤ b :=
  h.one_le_left.trans h.le

lemma prec_iff_eq_or_strictPrec {a b : ℕ} (ha : 1 ≤ a) :
    Prec a b ↔ a = b ∨ StrictPrec a b :=
  ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

lemma StrictPrec.of_prec_of_ne {a b : ℕ} (h : Prec a b) (hne : a ≠ b) : StrictPrec a b := by
  rcases h with ⟨_, rfl | hst⟩
  · exact (hne rfl).elim
  · exact hst

/-- Every prime dividing `t > 1` is at least `t.minFac`; conversely if all prime divisors of `t > 1`
exceed `a`, then `a < t.minFac`. -/
lemma lt_minFac_iff_forall_prime_dvd {a t : ℕ} (ht : 1 < t) :
    a < t.minFac ↔ ∀ p : ℕ, p.Prime → p ∣ t → a < p := by
  constructor
  · intro hlt p hp hpt
    exact lt_of_lt_of_le hlt (Nat.minFac_le_of_dvd hp.two_le hpt)
  · intro hall
    exact hall t.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd t)

lemma StrictPrec.trans {a b c : ℕ} (hab : StrictPrec a b) (hbc : StrictPrec b c) :
    StrictPrec a c := by
  have hab_lt : a < b := hab.lt
  rcases hab with ⟨ha, t₁, ht₁, rfl, hmin₁⟩
  rcases hbc with ⟨_, t₂, ht₂, rfl, hmin₂⟩
  have ht12 : 1 < t₁ * t₂ := by nlinarith
  refine ⟨ha, t₁ * t₂, ht12, by ring, ?_⟩
  rw [lt_minFac_iff_forall_prime_dvd ht12]
  intro p hp hpt
  rcases hp.dvd_mul.mp hpt with hp₁ | hp₂
  · exact (lt_minFac_iff_forall_prime_dvd ht₁).mp hmin₁ p hp hp₁
  · exact lt_trans hab_lt ((lt_minFac_iff_forall_prime_dvd ht₂).mp hmin₂ p hp hp₂)

lemma Prec.trans {a b c : ℕ} (hab : Prec a b) (hbc : Prec b c) : Prec a c := by
  rcases hab with ⟨ha, rfl | hab'⟩
  · exact hbc
  · rcases hbc with ⟨_, rfl | hbc'⟩
    · exact hab'.prec
    · exact (hab'.trans hbc').prec

lemma Prec.antisymm {a b : ℕ} (hab : Prec a b) (hba : Prec b a) : a = b :=
  le_antisymm hab.le hba.le

/-- `1` is an ancestor of every positive integer `n ≥ 1`. -/
lemma prec_one (n : ℕ) (hn : 1 ≤ n) : Prec 1 n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact prec_refl le_rfl
  · refine ⟨le_rfl, Or.inr ⟨le_rfl, n, hn2, one_mul n, ?_⟩⟩
    exact (Nat.minFac_prime (by omega)).one_lt

/-- **Lemma 2 (Chain of Ancestors)**: if `a₁ ⪯ n` and `a₂ ⪯ n` with `a₁ ≤ a₂`, then `a₁ ⪯ a₂`. -/
theorem prec_of_prec_of_prec_of_le {a₁ a₂ n : ℕ}
    (h₁ : Prec a₁ n) (h₂ : Prec a₂ n) (hle : a₁ ≤ a₂) : Prec a₁ a₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact prec_refl h₁.one_le_left
  rcases h₂ with ⟨ha₂, rfl | ⟨_, t₂, ht₂, rfl, hmin₂⟩⟩
  · exact h₁
  rcases h₁ with ⟨ha₁, heq₁ | ⟨_, t₁, ht₁, heq₁, hmin₁⟩⟩
  · exfalso
    have hlt_mul : a₂ < a₂ * t₂ := lt_mul_of_one_lt_right ha₂ ht₂
    omega
  have hcop : Nat.Coprime a₁ t₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hp : (Nat.gcd a₁ t₂).minFac.Prime := Nat.minFac_prime hne
    have hp_a₁ : (Nat.gcd a₁ t₂).minFac ∣ a₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a₁ t₂)
    have hp_t₂ : (Nat.gcd a₁ t₂).minFac ∣ t₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a₁ t₂)
    have hle_a₁ : (Nat.gcd a₁ t₂).minFac ≤ a₁ := Nat.le_of_dvd (by omega) hp_a₁
    have hgt_a₂ : a₂ < (Nat.gcd a₁ t₂).minFac :=
      (lt_minFac_iff_forall_prime_dvd ht₂).mp hmin₂ _ hp hp_t₂
    omega
  have hdvd : a₁ ∣ a₂ := hcop.dvd_of_dvd_mul_right ⟨t₁, heq₁.symm⟩
  rcases hdvd with ⟨u, rfl⟩
  have hu_gt : 1 < u := by
    by_contra hu1
    have : u ≤ 1 := by omega
    nlinarith
  have hut : t₁ = u * t₂ := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₁)
    linarith
  refine ⟨ha₁, Or.inr ⟨ha₁, u, hu_gt, rfl, ?_⟩⟩
  rw [lt_minFac_iff_forall_prime_dvd hu_gt]
  intro p hp hpu
  have hpt₁ : p ∣ t₁ := hut ▸ dvd_mul_of_dvd_left hpu t₂
  exact (lt_minFac_iff_forall_prime_dvd ht₁).mp hmin₁ p hp hpt₁

/-- Any two ancestors of a common integer `n` are comparable under `Prec`. -/
theorem prec_total_of_common_descendant {a₁ a₂ n : ℕ}
    (h₁ : Prec a₁ n) (h₂ : Prec a₂ n) : Prec a₁ a₂ ∨ Prec a₂ a₁ := by
  rcases le_total a₁ a₂ with hle | hle
  · exact Or.inl (prec_of_prec_of_prec_of_le h₁ h₂ hle)
  · exact Or.inr (prec_of_prec_of_prec_of_le h₂ h₁ hle)

/-- Characterization of `IsAdmissible` on subsets of `Icc 1 N` as antichains under `Prec`. -/
theorem isAdmissible_iff_antichain {A : Finset ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    IsAdmissible A ↔ ∀ a ∈ A, ∀ b ∈ A, Prec a b → a = b := by
  constructor
  · intro hadm a ha b hb hab
    rcases hab with ⟨_, rfl | ⟨_, t, _, rfl, hmin⟩⟩
    · rfl
    · exact absurd (hadm a ha (a * t) hb t rfl) (not_le_of_gt hmin)
  · intro hanti a ha b hb t hmul
    have ha1 : 1 ≤ a := hA a ha
    have hb1 : 1 ≤ b := hA b hb
    rcases le_or_gt t 1 with ht1 | ht_gt
    · interval_cases t
      · simp at hmul; omega
      · norm_num; exact ha1
    · by_contra hgt
      push Not at hgt
      have hprec : Prec a b := ⟨ha1, Or.inr ⟨ha1, t, ht_gt, hmul, hgt⟩⟩
      have heq : a = b := hanti a ha b hb hprec
      have hlt : a < b := hmul ▸ lt_mul_of_one_lt_right ha1 ht_gt
      omega

/-- Proper ancestors of `n` in `Finset.Iio n`. Nonempty for every `n ≥ 2` since `1 ≺ n`. -/
noncomputable def properAncestors (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Iio n).filter (fun a => Prec a n)

lemma one_mem_properAncestors {n : ℕ} (hn : 2 ≤ n) : 1 ∈ properAncestors n := by
  classical
  simp only [properAncestors, Finset.mem_filter, Finset.mem_Iio]
  exact ⟨by omega, prec_one n (by omega)⟩

/-- Universal tree parent `parent n`: largest proper ancestor of `n` for `n ≥ 2`, and `0` for `n ≤ 1`. -/
noncomputable def parent (n : ℕ) : ℕ :=
  if h : 2 ≤ n then (properAncestors n).max' ⟨1, one_mem_properAncestors h⟩ else 0

lemma parent_of_lt_two {n : ℕ} (hn : n < 2) : parent n = 0 := by
  have hnot : ¬ 2 ≤ n := by omega
  simp [parent, hnot]

lemma parent_mem_properAncestors {n : ℕ} (hn : 2 ≤ n) : parent n ∈ properAncestors n := by
  simp only [parent, hn, ↓reduceDIte]
  exact Finset.max'_mem _ _

lemma one_le_parent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ parent n := by
  have hmem := parent_mem_properAncestors hn
  classical
  exact ((Finset.mem_filter.mp hmem).2).one_le_left

lemma parent_lt {n : ℕ} (hn : 2 ≤ n) : parent n < n := by
  have hmem := parent_mem_properAncestors hn
  classical
  exact Finset.mem_Iio.mp (Finset.mem_filter.mp hmem).1

lemma strictPrec_parent {n : ℕ} (hn : 2 ≤ n) : StrictPrec (parent n) n := by
  have hmem := parent_mem_properAncestors hn
  classical
  exact StrictPrec.of_prec_of_ne (Finset.mem_filter.mp hmem).2 (parent_lt hn).ne

lemma prec_parent {n : ℕ} (hn : 2 ≤ n) : Prec (parent n) n :=
  (strictPrec_parent hn).prec

/-- Universal property of `parent n`: proper ancestors of `n` are precisely ancestors of `parent n`. -/
theorem prec_iff_prec_parent_of_lt {a n : ℕ} (hn : 2 ≤ n) (hlt : a < n) :
    Prec a n ↔ Prec a (parent n) := by
  constructor
  · intro han
    have hmem : a ∈ properAncestors n := by
      classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hlt, han⟩
    have hle : a ≤ parent n := by
      simp only [parent, hn, ↓reduceDIte]
      exact Finset.le_max' _ a hmem
    exact prec_of_prec_of_prec_of_le han (prec_parent hn) hle
  · intro hap
    exact hap.trans (prec_parent hn)

/-- Children of `a` in `{1, ..., N}`. -/
noncomputable def children (N a : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => parent n = a)

/-- Inflow `C_N(a) = ∑_{n ∈ children N a} 1 / n`. -/
noncomputable def inflow (N a : ℕ) : ℝ :=
  ∑ n ∈ children N a, (1 : ℝ) / n

/-- Divergence `d_N(a) = 1 / a - C_N(a)`. -/
noncomputable def div (N a : ℕ) : ℝ :=
  (1 : ℝ) / a - inflow N a

/-- Upset generated by `A ⊆ Icc 1 N` in `Icc 1 N`. -/
noncomputable def upset (N : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∃ a ∈ A, Prec a n)

/-- **Proposition 5 (Discrete Divergence Representation of Antichain Weight)**:
for every admissible subset `A ⊆ Icc 1 N`, `∑ a ∈ A, 1 / a = ∑ n ∈ upset N A, div N n`. -/
theorem sum_inv_eq_sum_div_upset {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_adm : IsAdmissible A) :
    ∑ a ∈ A, (1 : ℝ) / a = ∑ n ∈ upset N A, div N n := by
  classical
  have hA1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).1
  have hanti := (isAdmissible_iff_antichain hA1).mp hA_adm
  let Ω := upset N A
  have hA_sub_Ω : A ⊆ Ω := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hA_sub ha, a, ha, prec_refl (hA1 a ha)⟩
  -- Every `n ∈ Ω \ A` has `2 ≤ n` and `parent n ∈ Ω`
  have h_nonmin : ∀ n ∈ Ω \ A, 2 ≤ n ∧ parent n ∈ Ω := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hnΩ, hn_notA⟩
    rcases Finset.mem_filter.mp hnΩ with ⟨hnIcc, a, haA, han⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
    have han_ne : a ≠ n := fun h => hn_notA (h ▸ haA)
    have ha_lt_n : a < n := (StrictPrec.of_prec_of_ne han han_ne).lt
    have hn2 : 2 ≤ n := by have := hA1 a haA; omega
    have hap : Prec a (parent n) := (prec_iff_prec_parent_of_lt hn2 ha_lt_n).mp han
    have hpIcc : parent n ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨one_le_parent hn2, (parent_lt hn2).le.trans hnN⟩
    exact ⟨hn2, Finset.mem_filter.mpr ⟨hpIcc, a, haA, hap⟩⟩
  -- Conversely, if `n ∈ Icc 2 N` has `parent n ∈ Ω`, then `n ∈ Ω \ A`
  have h_child_in : ∀ a ∈ Ω, ∀ n ∈ children N a, n ∈ Ω \ A := by
    intro a haΩ n hnc
    rcases Finset.mem_filter.mp hnc with ⟨hnIcc2, hpar⟩
    rcases Finset.mem_Icc.mp hnIcc2 with ⟨hn2, hnN⟩
    rcases Finset.mem_filter.mp haΩ with ⟨_, b, hbA, hba⟩
    have hbn : Prec b n := hba.trans (hpar ▸ prec_parent hn2)
    have hnΩ : n ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩, b, hbA, hbn⟩
    have hn_notA : n ∉ A := by
      intro hnA
      have hbeq : b = n := hanti b hbA n hnA hbn
      have hblt : b < n := hba.le.trans_lt (hpar ▸ parent_lt hn2)
      omega
    exact Finset.mem_sdiff.mpr ⟨hnΩ, hn_notA⟩
  -- Fiberwise sum of inflows over `a ∈ Ω` equals `∑ n ∈ Ω \ A, 1 / n`
  have hinflow_sum : ∑ a ∈ Ω, inflow N a = ∑ n ∈ Ω \ A, (1 : ℝ) / n := by
    unfold inflow
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨a, haΩ, hnc⟩
        exact h_child_in a haΩ n hnc
      · intro hn_diff
        obtain ⟨hn2, hpΩ⟩ := h_nonmin n hn_diff
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn_diff).1).1).2
        exact ⟨parent n, hpΩ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnN⟩, rfl⟩⟩
    · intro a₁ _ a₂ _ hne
      change Disjoint (children N a₁) (children N a₂)
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      have hp₁ := (Finset.mem_filter.mp hn₁).2
      have hp₂ := (Finset.mem_filter.mp hn₂).2
      exact hne (hp₁.symm.trans hp₂)
  unfold div
  rw [Finset.sum_sub_distrib, hinflow_sum]
  have hsplit : ∑ n ∈ Ω, (1 : ℝ) / n = (∑ n ∈ A, (1 : ℝ) / n) + ∑ n ∈ Ω \ A, (1 : ℝ) / n := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hA_sub_Ω]
  linarith

/-- Numerical frontier `A_N(K) = {n ∈ Icc 1 N | K < n ∧ parent n ≤ K}`. -/
noncomputable def frontier (N K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => K < n ∧ parent n ≤ K)

lemma frontier_subset_Icc (N K : ℕ) : frontier N K ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

theorem isAdmissible_frontier (N K : ℕ) : IsAdmissible (frontier N K) := by
  have h1 : ∀ a ∈ frontier N K, 1 ≤ a := fun a ha => (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [isAdmissible_iff_antichain h1]
  intro a ha b hb hab
  by_contra hne
  have hst : StrictPrec a b := StrictPrec.of_prec_of_ne hab hne
  have haK : K < a := (Finset.mem_filter.mp ha).2.1
  have hpbK : parent b ≤ K := (Finset.mem_filter.mp hb).2.2
  have hb2 : 2 ≤ b := by have := h1 a ha; have := hst.lt; omega
  have hap : Prec a (parent b) := (prec_iff_prec_parent_of_lt hb2 hst.lt).mp hab
  have := hap.le
  omega

/-- For `K ≤ N`, the upset of `frontier N K` is precisely `Finset.Ioc K N`. -/
theorem upset_frontier_eq_Ioc {N K : ℕ} (_hKN : K ≤ N) :
    upset N (frontier N K) = Finset.Ioc K N := by
  classical
  ext n
  simp only [upset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hnN⟩, a, haF, han⟩
    have haK : K < a := (Finset.mem_filter.mp haF).2.1
    exact ⟨lt_of_lt_of_le haK han.le, hnN⟩
  · rintro ⟨hKn, hnN⟩
    refine ⟨⟨by omega, hnN⟩, ?_⟩
    -- Induct strongly on `n` moving down to `parent n` while `K < parent n`
    suffices ∀ m : ℕ, K < m → m ≤ N → ∃ a ∈ frontier N K, Prec a m from this n hKn hnN
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hKm hmN
      by_cases hpK : parent m ≤ K
      · refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmN⟩, hKm, hpK⟩, ?_⟩
        exact prec_refl (by omega)
      · push Not at hpK
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m < 2 := by omega
          rw [parent_of_lt_two this] at hpK
          omega
        have hplt : parent m < m := parent_lt hm2
        obtain ⟨a, haF, hap⟩ := ih (parent m) hplt hpK (hplt.le.trans hmN)
        exact ⟨a, haF, hap.trans (prec_parent hm2)⟩

/-- **Corollary 6 (Frontier Divergence Formula)**: for `K ≤ N`,
`∑ n ∈ frontier N K, 1 / n = ∑ n ∈ Finset.Ioc K N, div N n`. -/
theorem sum_inv_frontier_eq_sum_div_Ioc {N K : ℕ} (hKN : K ≤ N) :
    ∑ n ∈ frontier N K, (1 : ℝ) / n = ∑ n ∈ Finset.Ioc K N, div N n := by
  rw [sum_inv_eq_sum_div_upset (frontier_subset_Icc N K) (isAdmissible_frontier N K),
    upset_frontier_eq_Ioc hKN]

/-- Every admissible `A ⊆ Icc 1 N` has reciprocal sum bounded by `M N`. -/
lemma sum_inv_le_M {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 N) (hadm : IsAdmissible A) :
    ∑ n ∈ A, (1 : ℝ) / n ≤ M N := by
  classical
  unfold M
  apply le_csSup
  · refine ⟨∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n, ?_⟩
    rintro m ⟨B, hB, _, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by positivity
  · exact ⟨A, hsub, hadm, rfl⟩

/-- `M N` is attained or bounded above by any upper bound holding for all admissible `A ⊆ Icc 1 N`. -/
lemma M_le_of_forall_admissible {N : ℕ} {B : ℝ}
    (hall : ∀ A ⊆ Finset.Icc 1 N, IsAdmissible A → ∑ n ∈ A, (1 : ℝ) / n ≤ B) :
    M N ≤ B := by
  unfold M
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.sum_empty⟩
    intro a ha; exact (Finset.notMem_empty a ha).elim
  · rintro m ⟨A, hsub, hadm, rfl⟩
    exact hall A hsub hadm

/-- **Lemma 7 (Prime Child Lemma)**: if `1 ≤ a`, `p` is prime, and `a < p`, then `parent (a * p) = a`. -/
theorem parent_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hap : a < p) :
    parent (a * p) = a := by
  have hap2 : 2 ≤ a * p := by have := hp.two_le; nlinarith
  have hprec : Prec a (a * p) := by
    refine ⟨ha, Or.inr ⟨ha, p, hp.one_lt, rfl, ?_⟩⟩
    rw [hp.minFac_eq]
    exact hap
  have ha_lt : a < a * p := lt_mul_of_one_lt_right ha hp.one_lt
  have hap_par : Prec a (parent (a * p)) :=
    (prec_iff_prec_parent_of_lt hap2 ha_lt).mp hprec
  rcases hap_par with ⟨_, heq | ⟨_, u, hu1, hmul, hmin⟩⟩
  · exact heq.symm
  · exfalso
    have hpar_prec : StrictPrec (a * u) (a * p) := hmul ▸ strictPrec_parent hap2
    rcases hpar_prec with ⟨_, v, hv1, huv, _⟩
    have hp_eq : p = u * v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < a)
      linarith
    rcases hp.isUnit_or_isUnit hp_eq with hu | hv
    · have := Nat.isUnit_iff.mp hu; omega
    · have := Nat.isUnit_iff.mp hv; omega

/-- **Semiprime Child Lemma**: if `1 ≤ a`, `p ≤ q` are primes with `a < p` and `q ≤ a * p`,
then `parent (a * p * q) = a`. -/
theorem parent_mul_semiprime {a p q : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hap : a < p) (hpq : p ≤ q) (hq_le : q ≤ a * p) :
    parent (a * p * q) = a := by
  have hn2 : 2 ≤ a * p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hpq_gt1 : 1 < p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hprec : Prec a (a * p * q) := by
    refine ⟨ha, Or.inr ⟨ha, p * q, hpq_gt1, by ring, ?_⟩⟩
    rw [lt_minFac_iff_forall_prime_dvd hpq_gt1]
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hrp | hrq
    · have := (Nat.dvd_prime hp).mp hrp
      rcases this with h1 | rfl
      · exact absurd h1 hr.ne_one
      · exact hap
    · have := (Nat.dvd_prime hq).mp hrq
      rcases this with h1 | rfl
      · exact absurd h1 hr.ne_one
      · exact lt_of_lt_of_le hap hpq
  have ha_lt : a < a * p * q := by
    calc a < a * p := lt_mul_of_one_lt_right ha hp.one_lt
      _ < a * p * q := lt_mul_of_one_lt_right (mul_pos ha hp.pos) hq.one_lt
  have hap_par : Prec a (parent (a * p * q)) :=
    (prec_iff_prec_parent_of_lt hn2 ha_lt).mp hprec
  rcases hap_par with ⟨_, heq | ⟨_, u, hu1, hmul, hmin⟩⟩
  · exact heq.symm
  · exfalso
    have hpar_prec : StrictPrec (a * u) (a * p * q) := hmul ▸ strictPrec_parent hn2
    rcases hpar_prec with ⟨_, v, hv1, huv, hmin_v⟩
    have hpq_eq : p * q = u * v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < a)
      linarith
    -- Every prime factor of `u > 1` divides `p * q`, so `u.minFac` is `p` or `q`
    have r_pr : u.minFac.Prime := Nat.minFac_prime (by omega)
    have hr_pq : u.minFac ∣ p * q := hpq_eq ▸ dvd_mul_of_dvd_left (Nat.minFac_dvd u) v
    have hv_pr : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hv_pq : v.minFac ∣ p * q := hpq_eq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd v) u
    -- Since `u > 1` and `v > 1` and `p * q = u * v` has exactly 2 prime factors (with multiplicity),
    -- `u` and `v` are primes `{p, q}`!
    have hu_prime_or : u = p ∨ u = q := by
      rcases r_pr.dvd_mul.mp hr_pq with hrp | hrq
      · have hr_eq_p : u.minFac = p := ((Nat.dvd_prime hp).mp hrp).resolve_left r_pr.ne_one
        rcases Nat.minFac_dvd u with ⟨u', hu'⟩
        rw [hr_eq_p] at hu'
        have hqv : q = u' * v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc p * q = u * v := hpq_eq
            _ = p * u' * v := by rw [hu']
            _ = p * (u' * v) := mul_assoc p u' v
        rcases hq.isUnit_or_isUnit hqv with hu'1 | hv1'
        · rw [Nat.isUnit_iff.mp hu'1, mul_one] at hu'
          exact Or.inl hu'
        · have := Nat.isUnit_iff.mp hv1'; omega
      · have hr_eq_q : u.minFac = q := ((Nat.dvd_prime hq).mp hrq).resolve_left r_pr.ne_one
        rcases Nat.minFac_dvd u with ⟨u', hu'⟩
        rw [hr_eq_q] at hu'
        have hpv : p = u' * v := by
          apply Nat.eq_of_mul_eq_mul_left hq.pos
          calc q * p = p * q := mul_comm q p
            _ = u * v := hpq_eq
            _ = q * u' * v := by rw [hu']
            _ = q * (u' * v) := mul_assoc q u' v
        rcases hp.isUnit_or_isUnit hpv with hu'1 | hv1'
        · rw [Nat.isUnit_iff.mp hu'1, mul_one] at hu'
          exact Or.inr hu'
        · have := Nat.isUnit_iff.mp hv1'; omega
    rcases hu_prime_or with hu_eq_p | hu_eq_q
    · have hv_eq_q : v = q := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← hu_eq_p] at hpq_eq ⊢
        linarith
      rw [hv_eq_q, hu_eq_p, hq.minFac_eq] at hmin_v
      omega
    · have hv_eq_p : v = p := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        calc q * v = u * v := by rw [hu_eq_q]
          _ = q * p := by rw [← hpq_eq, mul_comm]
      rw [hv_eq_p, hu_eq_q, hp.minFac_eq] at hmin_v
      have : q ≤ a * q := Nat.le_mul_of_pos_left q ha
      omega

/-- Prime reciprocal sum `P_N(a) = ∑_{a < p ≤ N / a, p prime} 1 / p`. -/
noncomputable def primeChildSum (N a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc a (N / a)).filter Nat.Prime, (1 : ℝ) / p

/-- Semiprime reciprocal sum `Q_N(a) = ∑_{a < p ≤ q ≤ (N / a) / p, p, q prime} 1 / (p * q)`. -/
noncomputable def semiprimeChildSum (N a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc a (N / a)).filter Nat.Prime,
    ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / (p * q : ℕ)

/-- **Lemma 8 (Prime–Semiprime Children Above the Quarter-Power Layer)**:
if `1 ≤ a` and `N < a ^ 4`, then `a * inflow N a = primeChildSum N a + semiprimeChildSum N a`, and `inflow N a = 0`
whenever `N < a ^ 2`. -/
theorem mul_inflow_eq_P_add_Q {N a : ℕ} (ha : 1 ≤ a) (ha4 : N < a ^ 4) :
    (a : ℝ) * inflow N a = primeChildSum N a + semiprimeChildSum N a := by
  classical
  -- Partition `children N a` into prime multiples `c₁` and semiprime multiples `c₂`
  let Pset : Finset ℕ := (Finset.Ioc a (N / a)).filter Nat.Prime
  let c₁ : Finset ℕ := Pset.image (fun p => a * p)
  let SPairs : Finset (ℕ × ℕ) :=
    Pset.biUnion (fun p => ((Finset.Icc p (N / (a * p))).filter Nat.Prime).image (fun q => (p, q)))
  let c₂ : Finset ℕ := SPairs.image (fun pq => a * pq.1 * pq.2)
  have hc₁_sub : c₁ ⊆ children N a := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hap, hp_le⟩
    have hapN : a * p ≤ N := mul_comm p a ▸ (Nat.le_div_iff_mul_le ha).mp hp_le
    have hn2 : 2 ≤ a * p := by have := hp_pr.two_le; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hapN⟩, parent_mul_prime ha hp_pr hap⟩
  have hc₂_sub : c₂ ⊆ children N a := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨p, q⟩, hpq_mem, rfl⟩
    rcases Finset.mem_biUnion.mp hpq_mem with ⟨p', hp', himg⟩
    rcases Finset.mem_image.mp himg with ⟨q', hq', heq⟩
    cases heq
    rcases Finset.mem_filter.mp hp' with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hap, _⟩
    rcases Finset.mem_filter.mp hq' with ⟨hqIcc, hq_pr⟩
    rcases Finset.mem_Icc.mp hqIcc with ⟨hpq, hq_le⟩
    have hapqN : a * p * q ≤ N := by
      have hap_pos : 0 < a * p := mul_pos ha hp_pr.pos
      exact mul_comm q (a * p) ▸ (Nat.le_div_iff_mul_le hap_pos).mp hq_le
    have hq_le_ap : q ≤ a * p := by
      by_contra hgt
      push Not at hgt
      have : a ^ 4 < a * p * q := by
        calc a ^ 4 = a * a * (a * a) := by ring
          _ < a * p * (a * p) := by
            have h1 : a * a < a * p := mul_lt_mul_of_pos_left hap ha
            nlinarith
          _ < a * p * q := mul_lt_mul_of_pos_left hgt (mul_pos ha hp_pr.pos)
      omega
    have hn2 : 2 ≤ a * p * q := by have := hp_pr.two_le; have := hq_pr.two_le; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hapqN⟩,
      parent_mul_semiprime ha hp_pr hq_pr hap hpq hq_le_ap⟩
  have hdisj : Disjoint c₁ c₂ := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨⟨p₁, q₁⟩, hpq, heq⟩
    rcases Finset.mem_biUnion.mp hpq with ⟨p', hp', himg⟩
    rcases Finset.mem_image.mp himg with ⟨q', hq', hmk⟩
    cases hmk
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hp'_pr := (Finset.mem_filter.mp hp').2
    have hq'_pr := (Finset.mem_filter.mp hq').2
    have heq' : p = p₁ * q₁ := by
      apply Nat.eq_of_mul_eq_mul_left ha
      dsimp at heq
      linarith
    rcases hp_pr.isUnit_or_isUnit heq' with h1 | h2
    · exact hp'_pr.ne_one (Nat.isUnit_iff.mp h1)
    · exact hq'_pr.ne_one (Nat.isUnit_iff.mp h2)
  have hchildren_eq : children N a = c₁ ∪ c₂ := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hc₁_sub hc₂_sub)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hpar⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn2, hnN⟩
    have hst : StrictPrec a n := hpar ▸ strictPrec_parent hn2
    rcases hst with ⟨_, t, ht1, rfl, hmin⟩
    -- Since `a * t ≤ N < a ^ 4`, `t < a ^ 3`. Every prime factor of `t` is `> a`, so `t` is prime or semiprime!
    have ht_lt_a3 : t < a ^ 3 := by
      by_contra hge
      push Not at hge
      have : a ^ 4 ≤ a * t := by
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * t := Nat.mul_le_mul_left a hge
      omega
    let p := t.minFac
    have hp_pr : p.Prime := Nat.minFac_prime (by omega)
    have hap : a < p := hmin
    rcases Nat.minFac_dvd t with ⟨q, htpq⟩
    rcases eq_or_lt_of_le (show 1 ≤ q by
        by_contra hq0; simp [Nat.le_zero.mp (by omega : q ≤ 0)] at htpq; omega) with rfl | hq1
    · rw [mul_one] at htpq
      have htp : t = p := htpq
      rw [htp]
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hap, ?_⟩, hp_pr⟩, rfl⟩
      refine (Nat.le_div_iff_mul_le ha).mpr ?_
      calc p * a = a * t := by rw [htp, mul_comm]
        _ ≤ N := hnN
    · -- `q > 1`; show `q` is prime! If `q` were composite, `q ≥ q.minFac ^ 2 > a ^ 2`, so `t = p * q > a ^ 3`!
      have hq_pr : q.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) ?_⟩
        by_contra hgt
        push Not at hgt
        have hq_sq : q.minFac * q.minFac ≤ q := by
          rcases Nat.minFac_dvd q with ⟨r, hqr⟩
          have hr_gt1 : 1 < r := by
            by_contra hr1
            have hr_le : r ≤ 1 := by omega
            interval_cases r
            · simp at hqr; omega
            · rw [mul_one] at hqr; omega
          have hqm_le_r : q.minFac ≤ r := by
            have hr_min_pr : r.minFac.Prime := Nat.minFac_prime (by omega)
            have hr_min_dvd_q : r.minFac ∣ q := hqr ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) q.minFac
            exact (Nat.minFac_le_of_dvd hr_min_pr.two_le hr_min_dvd_q).trans (Nat.minFac_le (by omega))
          calc q.minFac * q.minFac ≤ q.minFac * r := Nat.mul_le_mul_left q.minFac hqm_le_r
            _ = q := hqr.symm
        have hqm_gt_a : a < q.minFac := by
          have hdvd_t : q.minFac ∣ t := htpq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
          exact lt_of_lt_of_le hmin (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hdvd_t)
        have : a ^ 3 < t := by
          calc a ^ 3 = a * (a * a) := by ring
            _ < p * (q.minFac * q.minFac) := by
              have h1 : a * a < q.minFac * q.minFac := mul_lt_mul'' hqm_gt_a hqm_gt_a (by omega) (by omega)
              exact mul_lt_mul'' hap h1 (by omega) (by omega)
            _ ≤ p * q := Nat.mul_le_mul_left p hq_sq
            _ = t := htpq.symm
        omega
      have hpq : p ≤ q := by
        have hdvd_t : q ∣ t := htpq ▸ dvd_mul_left q p
        exact Nat.minFac_le_of_dvd hq_pr.two_le hdvd_t
      apply Finset.mem_union_right
      have hap_le : p ≤ N / a := by
        refine (Nat.le_div_iff_mul_le ha).mpr ?_
        calc p * a = a * p := mul_comm p a
          _ ≤ a * (p * q) := Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right p hq_pr.pos)
          _ = a * t := by rw [htpq]
          _ ≤ N := hnN
      have hq_le : q ≤ N / (a * p) := by
        refine (Nat.le_div_iff_mul_le (mul_pos ha hp_pr.pos)).mpr ?_
        calc q * (a * p) = a * (p * q) := by ring
          _ = a * t := by rw [htpq]
          _ ≤ N := hnN
      refine Finset.mem_image.mpr ⟨(p, q), ?_, by rw [htpq]; ring⟩
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hap, hap_le⟩, hp_pr⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpq, hq_le⟩, hq_pr⟩, rfl⟩
  -- Evaluate `(a : ℝ) * ∑ n ∈ c₁ ∪ c₂, 1 / n`
  unfold inflow
  rw [hchildren_eq, Finset.sum_union hdisj, mul_add]
  have hs₁ : (a : ℝ) * ∑ n ∈ c₁, (1 : ℝ) / n = primeChildSum N a := by
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have ha_ne : (a : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    · intro p₁ _ p₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left ha heq
  have hs₂ : (a : ℝ) * ∑ n ∈ c₂, (1 : ℝ) / n = semiprimeChildSum N a := by
    rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => (Prod.mk.inj h).2)]
        refine Finset.sum_congr rfl fun q _ => ?_
        have ha_ne : (a : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pq hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨q₁, _, heq₁⟩
        rcases Finset.mem_image.mp hp₂ with ⟨q₂, _, heq₂⟩
        exact hne ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm)
    · rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ heq
      rcases Finset.mem_biUnion.mp hpq₁ with ⟨_, hp₁, hm₁⟩
      rcases Finset.mem_image.mp hm₁ with ⟨_, hq₁, hk₁⟩; cases hk₁
      rcases Finset.mem_biUnion.mp hpq₂ with ⟨_, hp₂, hm₂⟩
      rcases Finset.mem_image.mp hm₂ with ⟨_, hq₂, hk₂⟩; cases hk₂
      have hp₁_pr := (Finset.mem_filter.mp hp₁).2
      have hq₁_pr := (Finset.mem_filter.mp hq₁).2
      have hp₂_pr := (Finset.mem_filter.mp hp₂).2
      have hq₂_pr := (Finset.mem_filter.mp hq₂).2
      have hle₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1
      have hle₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1
      have hpq_eq : p₁ * q₁ = p₂ * q₂ := by
        apply Nat.eq_of_mul_eq_mul_left ha
        linarith
      have hdvd : p₁ ∣ p₂ * q₂ := hpq_eq ▸ dvd_mul_right p₁ q₁
      rcases hp₁_pr.dvd_mul.mp hdvd with hp12 | hp1q2
      · have hp_eq : p₁ = p₂ := ((Nat.dvd_prime hp₂_pr).mp hp12).resolve_left hp₁_pr.ne_one
        subst hp_eq
        have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hp₁_pr.pos hpq_eq
        rw [hq_eq]
      · have hp1_eq_q2 : p₁ = q₂ := ((Nat.dvd_prime hq₂_pr).mp hp1q2).resolve_left hp₁_pr.ne_one
        have hdvd2 : p₂ ∣ p₁ * q₁ := hpq_eq.symm ▸ dvd_mul_right p₂ q₂
        rcases hp₂_pr.dvd_mul.mp hdvd2 with hp21 | hp2q1
        · have hp2_eq_p1 : p₂ = p₁ := ((Nat.dvd_prime hp₁_pr).mp hp21).resolve_left hp₂_pr.ne_one
          have hp_eq : p₁ = p₂ := hp2_eq_p1.symm
          subst hp_eq
          have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hp₁_pr.pos hpq_eq
          rw [hq_eq]
        · have hp2_eq_q1 : p₂ = q₁ := ((Nat.dvd_prime hq₁_pr).mp hp2q1).resolve_left hp₂_pr.ne_one
          have hp_eq : p₁ = p₂ := by omega
          have hq_eq : q₁ = q₂ := by omega
          rw [hp_eq, hq_eq]
  rw [hs₁, hs₂]

/-- Monotonicity of `primeChildSum N a + semiprimeChildSum N a` in `a`: if `1 ≤ a ≤ b`, then
`primeChildSum N b + semiprimeChildSum N b ≤ primeChildSum N a + semiprimeChildSum N a`. -/
theorem P_add_Q_antitone {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    primeChildSum N b + semiprimeChildSum N b ≤ primeChildSum N a + semiprimeChildSum N a := by
  have hsubP : (Finset.Ioc b (N / b)).filter Nat.Prime ⊆ (Finset.Ioc a (N / a)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hbp, hp_le⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hab hbp,
      hp_le.trans (Nat.div_le_div_left hab ha)⟩, hp_pr⟩
  have hP : primeChildSum N b ≤ primeChildSum N a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity
  have hQ : semiprimeChildSum N b ≤ semiprimeChildSum N a := by
    unfold semiprimeChildSum
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun p _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity).trans ?_
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hsubQ : (Finset.Icc p (N / (b * p))).filter Nat.Prime ⊆
        (Finset.Icc p (N / (a * p))).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqIcc, hq_pr⟩
      rcases Finset.mem_Icc.mp hqIcc with ⟨hpq, hq_le⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpq,
        hq_le.trans (Nat.div_le_div_left (Nat.mul_le_mul_right p hab) (mul_pos ha hp_pos))⟩, hq_pr⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun _ _ _ => by positivity
  linarith

/-- Above `√N` (`N < a ^ 2`), `primeChildSum N a = 0` and `semiprimeChildSum N a = 0`. -/
lemma P_add_Q_eq_zero_of_sq_gt {N a : ℕ} (ha : 1 ≤ a) (hsq : N < a ^ 2) :
    primeChildSum N a = 0 ∧ semiprimeChildSum N a = 0 := by
  have hempty : (Finset.Ioc a (N / a)).filter Nat.Prime = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hap, hp_le⟩ _
    have hapN : a * p ≤ N := mul_comm p a ▸ (Nat.le_div_iff_mul_le ha).mp hp_le
    have : a ^ 2 < a * p := by
      calc a ^ 2 = a * a := sq a
        _ < a * p := mul_lt_mul_of_pos_left hap ha
    omega
  unfold primeChildSum semiprimeChildSum
  rw [hempty]
  simp

end JSP000711
