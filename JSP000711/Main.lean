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

/-!
# Optimal Frontier Threshold and Main Theorems for JSP-000711 (Erdős #858)

Completes the full resolution of Erdős Problem #858 (`JSP-000711`):
* **Lemma 9 (`exists_div_lt_zero_le_quarter`)**: negative discrete divergence `div N a < 0`
  throughout `1 ≤ a ≤ ⌊N^(1/4)⌋₊` for sufficiently large `N`.
* **Proposition 10 (`KN_properties`, `M_eq_sum_div_Ioc_KN`)**: sign threshold `KN N ∈ [⌊N^(1/4)⌋₊, ⌊√N⌋₊]`
  and exact attainment of `M N` by the numerical frontier `frontier N (KN N)`.
* **Proposition 16 (`tendsto_log_KN_div_log_N`)**: `log (KN N) / log N → alpha2`.
* **Theorem 1 (`tendsto_M_div_log_c2`)**: `M N / log N → c2` with `0 < c2`.
* **`Erdos858` export**: exact `FormalConjectures/ErdosProblems/858.lean` signatures (`rfl`) for all
  three solved statements (`erdos_858`, `erdos_858.variants.positive`, `erdos_858.variants.infinite`).
-/

@[expose] public section

namespace JSP000711

open Finset Filter Real Asymptotics
open scoped Topology

/-! ### Prime-Child Lower Bound & Quarter-Power Sign Lemma -/

/-- Prime children `a * p` (`a < p ≤ N / a`, `p` prime) give `(a : ℝ) * inflow N a ≥ primeChildSum N a`. -/
lemma primeChildSum_le_mul_inflow {N a : ℕ} (ha : 1 ≤ a) :
    primeChildSum N a ≤ (a : ℝ) * inflow N a := by
  classical
  let Pset : Finset ℕ := (Finset.Ioc a (N / a)).filter Nat.Prime
  let c₁ : Finset ℕ := Pset.image (fun p => a * p)
  have hc₁_sub : c₁ ⊆ children N a := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hap, hp_le⟩
    have hapN : a * p ≤ N := mul_comm p a ▸ (Nat.le_div_iff_mul_le ha).mp hp_le
    have hn2 : 2 ≤ a * p := by have := hp_pr.two_le; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hapN⟩, parent_mul_prime ha hp_pr hap⟩
  have hsum_c₁ : (a : ℝ) * (∑ n ∈ c₁, (1 : ℝ) / n) = primeChildSum N a := by
    rw [Finset.sum_image, Finset.mul_sum]
    · unfold primeChildSum
      refine Finset.sum_congr rfl fun p hp => ?_
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
      push_cast
      field_simp
    · intro p₁ _ p₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left ha heq
  rw [← hsum_c₁]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hc₁_sub fun _ _ _ => by positivity) (by positivity)

/-- Monotonicity of `primeChildSum N a` in `a`. -/
lemma primeChildSum_antitone {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    primeChildSum N b ≤ primeChildSum N a := by
  have hsub : (Finset.Ioc b (N / b)).filter Nat.Prime ⊆ (Finset.Ioc a (N / a)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hbp, hp_le⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hab hbp,
      hp_le.trans (Nat.div_le_div_left hab ha)⟩, hp_pr⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Above `(N : ℝ) ^ (1 / 4)`, we have `N < a ^ 4`. -/
lemma lt_pow_four_of_rpow_quarter_lt {N a : ℕ} (hN : 1 ≤ N)
    (hlt : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ)) : N < a ^ 4 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (a : ℝ) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
  exact_mod_cast h4

/-- Above the quarter-power layer (`N < a ^ 4`), `div N a = (1 - (primeChildSum N a + semiprimeChildSum N a)) / a`. -/
lemma div_eq_one_sub_P_add_Q_div {N a : ℕ} (ha : 1 ≤ a) (ha4 : N < a ^ 4) :
    div N a = (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ) := by
  unfold div
  have hmul := mul_inflow_eq_P_add_Q ha ha4
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinflow : inflow N a = (primeChildSum N a + semiprimeChildSum N a) / (a : ℝ) := by
    rw [eq_div_iff ha_ne, mul_comm]; exact hmul
  rw [hinflow]
  ring

/-- **Lemma 9 (Negative Divergence Below the Quarter-Power Layer)**:
for sufficiently large `N`, every `a` with `1 ≤ a ≤ ⌊N^(1/4)⌋₊` satisfies `div N a < 0`. -/
theorem exists_div_lt_zero_le_quarter :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ a : ℕ, 1 ≤ a → a ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ → div N a < 0 := by
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 10000).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    200).exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 16, le_max_right _ _, ?_⟩
  intro N hN a ha1 ha_le
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_ge : (10000 : ℝ) ≤ Real.log (N : ℝ) :=
    hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hx_ge : (200 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set x : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  let L : ℕ := ⌊x⌋₊
  let a' : ℕ := L + 1
  have ha'_gt_x : x < (a' : ℝ) := by dsimp [a', L]; exact_mod_cast Nat.lt_floor_add_one x
  have ha'_le_2x : (a' : ℝ) ≤ 2 * x := by
    have hL_le : (L : ℝ) ≤ x := Nat.floor_le (by positivity)
    dsimp [a']; push_cast; linarith
  have hx4 : x ^ (4 : ℕ) = (N : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have ha'_sq : a' * a' ≤ N := by
    have hr : (a' : ℝ) * (a' : ℝ) ≤ (N : ℝ) := by
      calc (a' : ℝ) * (a' : ℝ) ≤ (2 * x) * (2 * x) :=
            mul_le_mul ha'_le_2x ha'_le_2x (by positivity) (by positivity)
        _ = 4 * x ^ (2 : ℕ) := by ring
        _ ≤ (x ^ (2 : ℕ)) * (x ^ (2 : ℕ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = x ^ (4 : ℕ) := by ring
        _ = (N : ℝ) := hx4
    exact_mod_cast hr
  have ha'_r16 : (16 : ℝ) < a' := by linarith
  have hp_approx := abs_primeChildSum_sub_log_le hN16 ha'_r16 ha'_gt_x ha'_sq
  set u' : ℝ := Real.log (a' : ℝ) / Real.log (N : ℝ)
  have hu'_pos : 0 < u' := div_pos (Real.log_pos (by linarith)) hlogN_pos
  have hu'_le : u' ≤ 0.26 := by
    dsimp [u']
    rw [div_le_iff₀ hlogN_pos]
    have hlog_le : Real.log (a' : ℝ) ≤ Real.log 2 + (1 / 4) * Real.log (N : ℝ) := by
      calc Real.log (a' : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) ha'_le_2x
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
        _ = Real.log 2 + (1 / 4) * Real.log (N : ℝ) := by dsimp [x]; rw [Real.log_rpow hN_pos]
    linarith [Real.log_two_lt_d9]
  have hlog_gt : 1.03 < Real.log ((1 - u') / u') := by
    have hrat_ge : (71 : ℝ) / 68 ≤ ((1 - u') / u') / Real.exp 1 := by
      have h1 : (2.84 : ℝ) ≤ (1 - u') / u' := (le_div_iff₀ hu'_pos).mpr (by linarith)
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [le_div_iff₀ hexp_pos]
      linarith [Real.exp_one_lt_d9]
    have hlog_div_e : Real.log (((1 - u') / u') / Real.exp 1) = Real.log ((1 - u') / u') - 1 := by
      rw [Real.log_div (div_pos (by linarith) hu'_pos).ne' (Real.exp_pos 1).ne', Real.log_exp]
    have hlb := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 71 / 68)
    have hmon := Real.log_le_log (by positivity) hrat_ge
    have hval : (0.03 : ℝ) < 1 - ((71 : ℝ) / 68)⁻¹ := by norm_num
    linarith
  have hP_gt1 : 1 < primeChildSum N a' := by
    have herr : 124 / Real.log (N : ℝ) ≤ 0.02 := by
      rw [div_le_iff₀ hlogN_pos]; linarith
    linarith [(abs_le.mp hp_approx).1]
  have ha_le_a' : a ≤ a' := ha_le.trans (Nat.le_succ L)
  have hinflow_gt1 : 1 < (a : ℝ) * inflow N a :=
    hP_gt1.trans_le ((primeChildSum_antitone ha1 ha_le_a').trans (primeChildSum_le_mul_inflow ha1))
  unfold div
  have ha_pos_r : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hlt_inv : (1 : ℝ) / a < inflow N a := (div_lt_iff₀ ha_pos_r).mpr (by linarith)
  linarith

/-! ### Proposition 10: Sign Threshold `KN` and Optimal Frontier -/

/-- Sign-change threshold `KN N`: largest `a ∈ Icc 1 N` with `div N a ≤ 0`. -/
noncomputable def KN (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun a => div N a ≤ 0)).sup id

/-- Threshold cutoff `signThresholdCutoff ≥ 16` from Lemma 9. -/
noncomputable def signThresholdCutoff : ℕ :=
  Classical.choose exists_div_lt_zero_le_quarter

lemma sixteen_le_signThresholdCutoff : 16 ≤ signThresholdCutoff :=
  (Classical.choose_spec exists_div_lt_zero_le_quarter).1

lemma div_lt_zero_of_le_quarter {N a : ℕ} (hN : signThresholdCutoff ≤ N) (ha1 : 1 ≤ a)
    (ha_le : a ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) : div N a < 0 :=
  (Classical.choose_spec exists_div_lt_zero_le_quarter).2 N hN a ha1 ha_le

/-- **Proposition 10a (Threshold Bounds and Exact Sign Pattern)**:
for `N ≥ signThresholdCutoff`, `⌊N^(1/4)⌋₊ ≤ KN N ≤ ⌊√N⌋₊`, `div N (KN N) ≤ 0`, and for all `a ∈ Icc 1 N`,
`div N a ≤ 0 ↔ a ≤ KN N`. -/
theorem KN_properties {N : ℕ} (hN : signThresholdCutoff ≤ N) :
    ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ KN N ∧
    KN N ≤ ⌊Real.sqrt (N : ℝ)⌋₊ ∧
    div N (KN N) ≤ 0 ∧
    (∀ a ∈ Finset.Icc 1 N, div N a ≤ 0 ↔ a ≤ KN N) := by
  classical
  have hN16 : 16 ≤ N := sixteen_le_signThresholdCutoff.trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let S_neg : Finset ℕ := (Finset.Icc 1 N).filter (fun a => div N a ≤ 0)
  have hKN_def : KN N = S_neg.sup id := by unfold KN; rfl
  let L : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hL_ge1 : 1 ≤ L := by
    have : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by simpa using Real.one_le_rpow hN_ge1 (by norm_num)
    exact (Nat.le_floor_iff (by positivity)).mpr this
  have hL_le_N : L ≤ N := by
    have : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    rw [Real.rpow_one] at this
    rw [← Nat.floor_natCast (R := ℝ) N]
    exact Nat.floor_mono this
  have hL_mem : L ∈ S_neg :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL_ge1, hL_le_N⟩,
      (div_lt_zero_of_le_quarter hN hL_ge1 le_rfl).le⟩
  have hL_le_KN : L ≤ KN N := by rw [hKN_def]; exact Finset.le_sup (f := id) hL_mem
  have hKN_le_sqrt : KN N ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
    rw [hKN_def]
    refine Finset.sup_le fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨haIcc, hdiv_le⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
    by_contra hgt
    push Not at hgt
    have ha_gt_sqrt : Real.sqrt (N : ℝ) < (a : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
    have hsq_gt : N < a ^ 2 := by
      have hr : (N : ℝ) < (a : ℝ) ^ (2 : ℕ) := by
        calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt (by positivity)).symm
          _ < (a : ℝ) ^ (2 : ℕ) := pow_lt_pow_left₀ ha_gt_sqrt (Real.sqrt_nonneg _) (by omega)
      exact_mod_cast hr
    have ha4 : N < a ^ 4 := by
      have : a ^ 2 ≤ a ^ 4 := Nat.pow_le_pow_right ha1 (by omega)
      omega
    obtain ⟨hP0, hQ0⟩ := P_add_Q_eq_zero_of_sq_gt ha1 hsq_gt
    have hdiv_pos : 0 < div N a := by
      rw [div_eq_one_sub_P_add_Q_div ha1 ha4, hP0, hQ0]
      simp only [add_zero, sub_zero]
      positivity
    linarith
  obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup S_neg ⟨L, hL_mem⟩ id
  have hKN_mem : KN N ∈ S_neg := by rw [hKN_def, hb_eq]; exact hb_mem
  have hdiv_KN : div N (KN N) ≤ 0 := (Finset.mem_filter.mp hKN_mem).2
  refine ⟨hL_le_KN, hKN_le_sqrt, hdiv_KN, ?_⟩
  intro a haIcc
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
  constructor
  · intro hle
    rw [hKN_def]
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨haIcc, hle⟩)
  · intro ha_le_KN
    by_cases ha_le_L : a ≤ L
    · exact (div_lt_zero_of_le_quarter hN ha1 ha_le_L).le
    · push Not at ha_le_L
      have ha_gt_r : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ha_le_L)
      have ha4 : N < a ^ 4 := lt_pow_four_of_rpow_quarter_lt hN1 ha_gt_r
      have hKN_gt_r : (N : ℝ) ^ (1 / 4 : ℝ) < (KN N : ℝ) :=
        ha_gt_r.trans_le (by exact_mod_cast ha_le_KN)
      have hKN4 : N < (KN N) ^ 4 := lt_pow_four_of_rpow_quarter_lt hN1 hKN_gt_r
      have hKN1 : 1 ≤ KN N := ha1.trans ha_le_KN
      have hKN_div := div_eq_one_sub_P_add_Q_div hKN1 hKN4
      have h1_le_KN : 1 ≤ primeChildSum N (KN N) + semiprimeChildSum N (KN N) := by
        rw [hKN_div, div_le_iff₀ (Nat.cast_pos.mpr hKN1), zero_mul] at hdiv_KN
        linarith
      have h1_le_a : 1 ≤ primeChildSum N a + semiprimeChildSum N a :=
        h1_le_KN.trans (P_add_Q_antitone ha1 ha_le_KN)
      rw [div_eq_one_sub_P_add_Q_div ha1 ha4]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **Proposition 10b (Optimal Frontier Attainment)**:
for `N ≥ signThresholdCutoff`, `M N = ∑ n ∈ Finset.Ioc (KN N) N, div N n`. -/
theorem M_eq_sum_div_Ioc_KN {N : ℕ} (hN : signThresholdCutoff ≤ N) :
    M N = ∑ n ∈ Finset.Ioc (KN N) N, div N n := by
  classical
  obtain ⟨_, hKN_le_sqrt, _, hsign⟩ := KN_properties hN
  have hN16 : 16 ≤ N := sixteen_le_signThresholdCutoff.trans hN
  have hKN_le_N : KN N ≤ N := by
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    have hfl : ⌊Real.sqrt (N : ℝ)⌋₊ ≤ N :=
      (Nat.floor_mono hsqrt_le).trans_eq (Nat.floor_natCast (R := ℝ) N)
    exact hKN_le_sqrt.trans hfl
  apply le_antisymm
  · refine M_le_of_forall_admissible fun A hA_sub hA_adm => ?_
    rw [sum_inv_eq_sum_div_upset hA_sub hA_adm]
    have hupset_sub : upset N A ⊆ Finset.Icc 1 N := by unfold upset; exact Finset.filter_subset _ _
    have hsplit_Icc : Finset.Icc 1 N = Finset.Icc 1 (KN N) ∪ Finset.Ioc (KN N) N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (KN N)) (Finset.Ioc (KN N) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Ioc.mp hx2).1; omega
    calc ∑ n ∈ upset N A, div N n
        ≤ ∑ n ∈ upset N A, max (div N n) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, max (div N n) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hupset_sub fun _ _ _ => le_max_right _ _
      _ = (∑ n ∈ Finset.Icc 1 (KN N), max (div N n) 0) +
            ∑ n ∈ Finset.Ioc (KN N) N, max (div N n) 0 := by
          rw [hsplit_Icc, Finset.sum_union hdisj]
      _ = 0 + ∑ n ∈ Finset.Ioc (KN N) N, div N n := by
          congr 1
          · refine Finset.sum_eq_zero fun n hn => ?_
            rcases Finset.mem_Icc.mp hn with ⟨hn1, hnK⟩
            have hle0 := (hsign n (Finset.mem_Icc.mpr ⟨hn1, hnK.trans hKN_le_N⟩)).mpr hnK
            exact max_eq_right hle0
          · refine Finset.sum_congr rfl fun n hn => ?_
            rcases Finset.mem_Ioc.mp hn with ⟨hnK, hnN⟩
            have hgt0 : 0 < div N n := by
              by_contra hle0; push Not at hle0
              have := (hsign n (Finset.mem_Icc.mpr ⟨by omega, hnN⟩)).mp hle0
              omega
            exact max_eq_left hgt0.le
      _ = ∑ n ∈ Finset.Ioc (KN N) N, div N n := zero_add _
  · rw [← sum_inv_frontier_eq_sum_div_Ioc hKN_le_N]
    exact sum_inv_le_M (frontier_subset_Icc N (KN N)) (isAdmissible_frontier N (KN N))

/-! ### Proposition 16: Asymptotics of `log (KN N) / log N` -/

/-- **Proposition 16 (Location of the Divergence Threshold)**:
`log (KN N) / log N → alpha2` as `N → ∞`. -/
theorem tendsto_log_KN_div_log_N :
    Tendsto (fun N : ℕ => Real.log (KN N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 alpha2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hα_lo : 1 / 4 < alpha2 := alpha2_mem_Ioo.1
  have hα_hi : alpha2 < 1 / 3 := alpha2_mem_Ioo.2
  let δ : ℝ := min (ε / 3) (min ((alpha2 - 1 / 4) / 2) ((1 / 2 - alpha2) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδ_le_ε3 : δ ≤ ε / 3 := min_le_left _ _
  have hδ_lo : 1 / 4 < alpha2 - δ := by
    have : δ ≤ (alpha2 - 1 / 4) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_hi : alpha2 + δ < 1 / 2 := by
    have : δ ≤ (1 / 2 - alpha2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- Strict separation of `Phi` above and below `alpha2`
  let η₁ : ℝ := 1 - Phi (alpha2 + δ)
  have hη₁_pos : 0 < η₁ := by
    have hlt := strictAntiOn_Phi ⟨hα_lo.le, by linarith⟩ ⟨by linarith, hδ_hi.le⟩ (by linarith : alpha2 < alpha2 + δ)
    rw [Phi_alpha2] at hlt; dsimp [η₁]; linarith
  let η₂ : ℝ := Phi (alpha2 - δ) - 1
  have hη₂_pos : 0 < η₂ := by
    have hlt := strictAntiOn_Phi ⟨hδ_lo.le, by linarith⟩ ⟨hα_lo.le, by linarith⟩ (by linarith : alpha2 - δ < alpha2)
    rw [Phi_alpha2] at hlt; dsimp [η₂]; linarith
  obtain ⟨N₁, _, hN₁⟩ := exists_uniform_P_add_Q_approx (half_pos hη₁_pos)
  obtain ⟨N₂, _, hN₂⟩ := exists_uniform_P_add_Q_approx (half_pos hη₂_pos)
  let log_thresh : ℝ := max (2 / δ) (2 / ((alpha2 - δ) - 1 / 4))
  obtain ⟨N₃, hN₃⟩ := (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) log_thresh).exists_forall_of_atTop
  refine ⟨max (max signThresholdCutoff N₁) (max N₂ N₃), fun N hN => ?_⟩
  have hN_s : signThresholdCutoff ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN16 : 16 ≤ N := sixteen_le_signThresholdCutoff.trans hN_s
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_ge : log_thresh ≤ Real.log (N : ℝ) := hN₃ N hN_3
  have hlogN_ge_2δ : 2 / δ ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge
  have hlogN_ge_gap : 2 / ((alpha2 - δ) - 1 / 4) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hlogN_ge_2δ
  obtain ⟨hKN_lo, hKN_hi, hdiv_KN, hsign⟩ := KN_properties hN_s
  -- 1. Upper bound: `Real.log (KN N : ℝ) / Real.log (N : ℝ) ≤ alpha2 + δ`
  have hub : Real.log (KN N : ℝ) / Real.log (N : ℝ) ≤ alpha2 + δ := by
    by_contra hgt
    push Not at hgt
    have hlog_gt : (alpha2 + δ) * Real.log (N : ℝ) < Real.log (KN N : ℝ) := (lt_div_iff₀ hlogN_pos).mp hgt
    have hKN_pos : 0 < KN N := by
      have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by simpa using Real.one_le_rpow hN_ge1 (by norm_num)
      have : 1 ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr h1
      omega
    have hrpow_lt : (N : ℝ) ^ (alpha2 + δ) < (KN N : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      have hexp := Real.exp_lt_exp.mpr hlog_gt
      rwa [Real.exp_log (Nat.cast_pos.mpr hKN_pos)] at hexp
    have hKN_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (KN N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans_lt hrpow_lt
    have hKN_le_sqrt_r : (KN N : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (by exact_mod_cast hKN_hi : (KN N : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hKN_sq : KN N * KN N ≤ N := by
      have hr : (KN N : ℝ) * (KN N : ℝ) ≤ (N : ℝ) := by
        calc (KN N : ℝ) * (KN N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul hKN_le_sqrt_r hKN_le_sqrt_r (by positivity) (Real.sqrt_nonneg _)
          _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      exact_mod_cast hr
    have hu_hi : Real.log (KN N : ℝ) / Real.log (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogN_pos]
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hKN_pos) hKN_le_sqrt_r
      rw [Real.log_sqrt hN_pos.le] at h1; linarith
    have hPhi_le : Phi (Real.log (KN N : ℝ) / Real.log (N : ℝ)) ≤ 1 - η₁ := by
      have h := strictAntiOn_Phi.antitoneOn ⟨by linarith, hδ_hi.le⟩ ⟨by linarith, hu_hi⟩ hgt.le
      dsimp [η₁]; linarith
    have hPQ := (abs_le.mp (hN₁ N hN_1 (KN N) hKN_gt_q hKN_sq)).2
    have hPQ_lt1 : primeChildSum N (KN N) + semiprimeChildSum N (KN N) < 1 := by linarith
    have hKN4 : N < (KN N) ^ 4 := lt_pow_four_of_rpow_quarter_lt (by omega) hKN_gt_q
    have hdiv_pos : 0 < div N (KN N) := by
      rw [div_eq_one_sub_P_add_Q_div hKN_pos hKN4]
      exact div_pos (by linarith) (Nat.cast_pos.mpr hKN_pos)
    linarith
  -- 2. Lower bound: `alpha2 - 2 * δ ≤ Real.log (KN N : ℝ) / Real.log (N : ℝ)`
  have hlb : alpha2 - 2 * δ ≤ Real.log (KN N : ℝ) / Real.log (N : ℝ) := by
    let a_lo : ℕ := ⌊(N : ℝ) ^ (alpha2 - δ)⌋₊
    have hgap_exp : 2 ≤ ((alpha2 - δ) - 1 / 4) * Real.log (N : ℝ) := by
      have := (div_le_iff₀ (by linarith : 0 < (alpha2 - δ) - 1 / 4)).mp hlogN_ge_gap
      linarith
    have hrpow_gap : 4 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (alpha2 - δ) := by
      have h4_lt_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc 4 * (N : ℝ) ^ (1 / 4 : ℝ)
          ≤ Real.exp (((alpha2 - δ) - 1 / 4) * Real.log (N : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (h4_lt_exp2.trans (Real.exp_le_exp.mpr hgap_exp)) (by positivity)
        _ = (N : ℝ) ^ ((alpha2 - δ) - 1 / 4) * (N : ℝ) ^ (1 / 4 : ℝ) := by
            congr 1; rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        _ = (N : ℝ) ^ (alpha2 - δ) := by
            rw [← Real.rpow_add hN_pos]; ring_nf
    have hq_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have : (16 : ℝ) ≤ N := by exact_mod_cast hN16
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) this (by norm_num)
      have h2_16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      rwa [h2_16] at h16
    have halo_gt_fl : (N : ℝ) ^ (alpha2 - δ) - 1 < (a_lo : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (alpha2 - δ)); dsimp [a_lo]; linarith
    have halo_le_fl : (a_lo : ℝ) ≤ (N : ℝ) ^ (alpha2 - δ) := Nat.floor_le (by positivity)
    have halo_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (a_lo : ℝ) := by linarith
    have halo1 : 1 ≤ a_lo := by exact_mod_cast (show (1 : ℝ) ≤ a_lo by linarith)
    have halo_le_sqrt : (a_lo : ℝ) ≤ Real.sqrt (N : ℝ) := by
      calc (a_lo : ℝ) ≤ (N : ℝ) ^ (alpha2 - δ) := halo_le_fl
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
    have halo_sq : a_lo * a_lo ≤ N := by
      have hr : (a_lo : ℝ) * (a_lo : ℝ) ≤ (N : ℝ) := by
        calc (a_lo : ℝ) * (a_lo : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul halo_le_sqrt halo_le_sqrt (by positivity) (Real.sqrt_nonneg _)
          _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      exact_mod_cast hr
    have hu_lo_gt : 1 / 4 < Real.log (a_lo : ℝ) / Real.log (N : ℝ) := by
      rw [lt_div_iff₀ hlogN_pos]
      have h1 := Real.log_lt_log (by positivity) halo_gt_q
      rwa [Real.log_rpow hN_pos] at h1
    have hu_lo_le : Real.log (a_lo : ℝ) / Real.log (N : ℝ) ≤ alpha2 - δ := by
      rw [div_le_iff₀ hlogN_pos]
      have h1 := Real.log_le_log (Nat.cast_pos.mpr halo1) halo_le_fl
      rwa [Real.log_rpow hN_pos] at h1
    have hPhi_ge : 1 + η₂ ≤ Phi (Real.log (a_lo : ℝ) / Real.log (N : ℝ)) := by
      have h := strictAntiOn_Phi.antitoneOn ⟨hu_lo_gt.le, by linarith⟩ ⟨hδ_lo.le, by linarith⟩ hu_lo_le
      dsimp [η₂]; linarith
    have hPQ := (abs_le.mp (hN₂ N hN_2 a_lo halo_gt_q halo_sq)).1
    have hPQ_gt1 : 1 < primeChildSum N a_lo + semiprimeChildSum N a_lo := by linarith
    have halo4 : N < a_lo ^ 4 := lt_pow_four_of_rpow_quarter_lt (by omega) halo_gt_q
    have hdiv_neg : div N a_lo ≤ 0 := by
      rw [div_eq_one_sub_P_add_Q_div halo1 halo4]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have halo_le_N : a_lo ≤ N := by
      calc a_lo ≤ a_lo * a_lo := Nat.le_mul_self a_lo
        _ ≤ N := halo_sq
    have halo_le_KN : a_lo ≤ KN N := (hsign a_lo (Finset.mem_Icc.mpr ⟨halo1, halo_le_N⟩)).mp hdiv_neg
    -- Since `(N : ℝ) ^ (alpha2 - δ) ≥ 8`, `a_lo ≥ (1 / 2) * N ^ (alpha2 - δ)`
    have halo_half : (1 / 2) * (N : ℝ) ^ (alpha2 - δ) ≤ (a_lo : ℝ) := by linarith
    have hlog_ge : (alpha2 - δ) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (KN N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (halo_half.trans (Nat.cast_le.mpr halo_le_KN))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub, Real.log_rpow hN_pos] at h1
      linarith
    have h2_div : Real.log 2 / Real.log (N : ℝ) ≤ δ := by
      calc Real.log 2 / Real.log (N : ℝ) ≤ 2 / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hlogN_pos.le
        _ ≤ δ := (div_le_iff₀ hlogN_pos).mpr ((div_le_iff₀ hδ_pos).mp hlogN_ge_2δ |>.trans_eq (mul_comm _ _))
    rw [le_div_iff₀ hlogN_pos]
    have hδ_mul : Real.log 2 ≤ δ * Real.log (N : ℝ) := (div_le_iff₀ hlogN_pos).mp h2_div
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Theorem 1: `M(N) / log N → c₂` -/

/-- **Theorem 1 (Asymptotic Formula for Erdős Problem #858)**:
`M N / log N → c2` as `N → ∞`, where `c2 = 1 / 2 + ∫_{alpha2}^{1/2} (1 - Phi u) du > 0`. -/
theorem tendsto_M_div_log_c2 :
    Tendsto (fun N : ℕ => M N / Real.log (N : ℝ)) atTop (𝓝 c2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hα_lo : 1 / 4 < alpha2 := alpha2_mem_Ioo.1
  have hα_hi : alpha2 < 1 / 3 := alpha2_mem_Ioo.2
  let δ_κ : ℝ := min (ε / 24) ((alpha2 - 1 / 4) / 2)
  have hδ_κ_pos : 0 < δ_κ := lt_min (by positivity) (by linarith)
  obtain ⟨N₁, _, hN₁⟩ := exists_uniform_P_add_Q_approx (by positivity : 0 < ε / 12)
  obtain ⟨N₂, _, hN₂⟩ := exists_harmonic_Phi_riemann_approx (by positivity : 0 < ε / 3)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp tendsto_log_KN_div_log_N δ_κ hδ_κ_pos
  obtain ⟨N₄, hN₄⟩ := (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (max 100 (12 / ε))).exists_forall_of_atTop
  refine ⟨max (max signThresholdCutoff N₁) (max N₂ (max N₃ N₄)), fun N hN => ?_⟩
  have hN_s : signThresholdCutoff ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN16 : 16 ≤ N := sixteen_le_signThresholdCutoff.trans hN_s
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_ge : max 100 (12 / ε) ≤ Real.log (N : ℝ) := hN₄ N hN_4
  have hlogN_ge100 : (100 : ℝ) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge
  have hlogN_ge12 : 12 / ε ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  obtain ⟨hKN_lo, hKN_hi, _, _⟩ := KN_properties hN_s
  let S : ℕ := ⌊Real.sqrt (N : ℝ)⌋₊
  have hS_ge4 : 4 ≤ S := by
    have : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      exact_mod_cast (show 16 ≤ N from hN16)
    exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr this
  have hS_le_N : S ≤ N := by
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [← Nat.floor_natCast (R := ℝ) N]; exact Nat.floor_mono hsqrt_le
  -- Threshold exponent `κ = log (KN N) / log N` satisfies `|κ - alpha2| < δ_κ`
  set κ : ℝ := Real.log (KN N : ℝ) / Real.log (N : ℝ)
  have hκ_dist : |κ - alpha2| < δ_κ := by simpa [Real.dist_eq] using hN₃ N hN_3
  have hκ_gt_q : 1 / 4 < κ := by
    have : δ_κ ≤ (alpha2 - 1 / 4) / 2 := min_le_right _ _
    linarith [(abs_lt.mp hκ_dist).1]
  have hKN_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (KN N : ℝ) := by
    have hlog_gt : (1 / 4) * Real.log (N : ℝ) < Real.log (KN N : ℝ) := (lt_div_iff₀ hlogN_pos).mp hκ_gt_q
    have hKN1 : 1 ≤ KN N := by
      have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by simpa using Real.one_le_rpow hN_ge1 (by norm_num)
      have : 1 ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr h1
      omega
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    have hexp := Real.exp_lt_exp.mpr hlog_gt
    rwa [Real.exp_log (Nat.cast_pos.mpr hKN1)] at hexp
  have hKN1 : 1 ≤ KN N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hKN_gt_q)
  have hκ_hi : κ ≤ 1 / 2 := by
    dsimp [κ]; rw [div_le_iff₀ hlogN_pos]
    have hKN_sqrt : (KN N : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (by exact_mod_cast hKN_hi : (KN N : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hKN1) hKN_sqrt
    rw [Real.log_sqrt hN_pos.le] at h1; linarith
  -- Split `M N = ∑_{KN N < a ≤ S} div N a + ∑_{S < a ≤ N} div N a`
  have hM_split : M N = (∑ a ∈ Finset.Ioc (KN N) S, (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ)) +
      ∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a := by
    rw [M_eq_sum_div_Ioc_KN hN_s]
    have hunion : Finset.Ioc (KN N) N = Finset.Ioc (KN N) S ∪ Finset.Ioc S N := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_union]
      have : KN N ≤ S := hKN_hi; omega
    have hdisj : Disjoint (Finset.Ioc (KN N) S) (Finset.Ioc S N) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have := (Finset.mem_Ioc.mp ha1).2; have := (Finset.mem_Ioc.mp ha2).1; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ioc.mp ha with ⟨ha_gt, _⟩
      have ha_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ) := hKN_gt_q.trans (by exact_mod_cast ha_gt)
      exact div_eq_one_sub_P_add_Q_div (by omega) (lt_pow_four_of_rpow_quarter_lt (by omega) ha_gt_q)
    · refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ioc.mp ha with ⟨ha_gt, _⟩
      have ha_gt_sqrt : Real.sqrt (N : ℝ) < (a : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ha_gt)
      have hsq_gt : N < a ^ 2 := by
        have hr : (N : ℝ) < (a : ℝ) ^ (2 : ℕ) := by
          calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt hN_pos.le).symm
            _ < (a : ℝ) ^ (2 : ℕ) := pow_lt_pow_left₀ ha_gt_sqrt (Real.sqrt_nonneg _) (by omega)
        exact_mod_cast hr
      have ha_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ) :=
        hKN_gt_q.trans (by exact_mod_cast (hKN_hi.trans_lt ha_gt))
      obtain ⟨hP0, hQ0⟩ := P_add_Q_eq_zero_of_sq_gt (by omega) hsq_gt
      rw [div_eq_one_sub_P_add_Q_div (by omega) (lt_pow_four_of_rpow_quarter_lt (by omega) ha_gt_q), hP0, hQ0]
      ring
  -- Part A: `|(1 / log N) * ∑_{S < a ≤ N} 1 / a - 1 / 2| ≤ ε / 3`
  have herr_top : |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - 1 / 2| ≤ ε / 3 := by
    have harm := abs_sum_Ioc_one_div_sub_log_le (by omega : 1 ≤ S) hS_le_N
    have hS_le_r : (S : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hS_gt_r : Real.sqrt (N : ℝ) - 1 < (S : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (N : ℝ)); dsimp [S]; linarith
    have hS_ge3 : (3 : ℝ) ≤ S := by exact_mod_cast (show 3 ≤ S by omega)
    have hlogS_diff : |Real.log (S : ℝ) - (1 / 2) * Real.log (N : ℝ)| ≤ 1 := by
      have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 3) hS_ge3 (hS_ge3.trans hS_le_r)
      rw [Real.log_sqrt hN_pos.le] at h1
      have hd : |(S : ℝ) - Real.sqrt (N : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |Real.log (S : ℝ) - (1 / 2) * Real.log (N : ℝ)|
          = |Real.log (S : ℝ) - Real.log (N : ℝ) / 2| := by ring_nf
        _ ≤ 1 / 3 := h1.trans (div_le_div_of_nonneg_right hd (by norm_num))
        _ ≤ 1 := by norm_num
    have hsum_diff : |(∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - (1 / 2) * Real.log (N : ℝ)| ≤ 2 := by
      have h1_S : 1 / (S : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have halg : (Real.log (N : ℝ) - Real.log (S : ℝ)) - (1 / 2) * Real.log (N : ℝ) =
          -(Real.log (S : ℝ) - (1 / 2) * Real.log (N : ℝ)) := by ring
      calc |(∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - (1 / 2) * Real.log (N : ℝ)|
          ≤ |(∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - (Real.log (N : ℝ) - Real.log (S : ℝ))| +
              |(Real.log (N : ℝ) - Real.log (S : ℝ)) - (1 / 2) * Real.log (N : ℝ)| := abs_sub_le _ _ _
        _ ≤ 1 + 1 := by
            refine add_le_add (harm.trans h1_S) ?_
            rw [halg, abs_neg]; exact hlogS_diff
        _ = 2 := by norm_num
    have hid : (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - 1 / 2 =
        ((∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - (1 / 2) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      have : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'; field_simp
    rw [hid, abs_div, abs_of_pos hlogN_pos]
    calc |(∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - (1 / 2) * Real.log (N : ℝ)| / Real.log (N : ℝ)
        ≤ 2 / Real.log (N : ℝ) := div_le_div_of_nonneg_right hsum_diff hlogN_pos.le
      _ ≤ 4 / Real.log (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le
      _ ≤ ε / 3 := by
          rw [div_le_iff₀ hlogN_pos]
          have := (div_le_iff₀ hε).mp hlogN_ge12
          linarith
  -- Part B1: replace `primeChildSum + semiprimeChildSum` by `Phi (log a / log N)` on `Ioc (KN N) S` (error `≤ ε / 6`)
  have herr_PQ : |(1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ)) -
        (1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ))| ≤
      ε / 6 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log (N : ℝ))]
    have hpt : ∀ a ∈ Finset.Ioc (KN N) S,
        |(1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ) -
            (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)| ≤
          (ε / 12) * ((1 : ℝ) / a) := by
      intro a ha
      rcases Finset.mem_Ioc.mp ha with ⟨ha_gt, ha_le_S⟩
      have ha_gt_q : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ) := hKN_gt_q.trans (by exact_mod_cast ha_gt)
      have ha_le_sqrt : (a : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (by exact_mod_cast ha_le_S : (a : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have ha_sq : a * a ≤ N := by
        have hr : (a : ℝ) * (a : ℝ) ≤ (N : ℝ) := by
          calc (a : ℝ) * (a : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                mul_le_mul ha_le_sqrt ha_le_sqrt (by positivity) (Real.sqrt_nonneg _)
            _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        exact_mod_cast hr
      have happr := hN₁ N hN_1 a ha_gt_q ha_sq
      have halg : (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ) -
          (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ) =
          -((primeChildSum N a + semiprimeChildSum N a) - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) * ((1 : ℝ) / a) := by ring
      rw [halg, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / a)]
      exact mul_le_mul_of_nonneg_right happr (by positivity)
    have hmass : (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (KN N) S, (1 : ℝ) / a) ≤ 2 := by
      have harm := (abs_le.mp (abs_sum_Ioc_one_div_sub_log_le hKN1 hKN_hi)).2
      have h1_KN : 1 / (KN N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hKN1) (by positivity)
      have hlogS_le : Real.log (S : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hS_le_N)
      have hlogKN_nn : 0 ≤ Real.log (KN N : ℝ) := Real.log_nonneg (by exact_mod_cast hKN1)
      rw [one_div_mul_eq_div, div_le_iff₀ hlogN_pos]
      linarith
    calc (1 / Real.log (N : ℝ)) *
            |∑ a ∈ Finset.Ioc (KN N) S,
              ((1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ) -
                (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ))|
        ≤ (1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (KN N) S, (ε / 12) * ((1 : ℝ) / a) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)) (by positivity)
      _ = (ε / 12) * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (KN N) S, (1 : ℝ) / a) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (ε / 12) * 2 := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = ε / 6 := by ring
  -- Part B2: Riemann sum approximation on `Ioc (KN N) S` (error `≤ ε / 3`)
  have herr_riem : |(1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
        ∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)| ≤ ε / 3 :=
    hN₂ N hN_2 (KN N) hKN_gt_q.le hKN_hi
  -- Part B3: Endpoint shift `∫_κ^{1/2} (1 - Phi u) vs ∫_{alpha2}^{1/2} (1 - Phi u)` (error `≤ ε / 6`)
  have herr_endpt : |(∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) -
        ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u)| < ε / 6 := by
    have hint_f : ∀ a b : ℝ, a ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) → b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) →
        IntervalIntegrable (fun u => 1 - Phi u) MeasureTheory.volume a b := fun a b ha hb => by
      apply ContinuousOn.intervalIntegrable
      exact (continuousOn_const.sub continuousOn_Phi).mono
        (Set.Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2))
    have hκ_mem : κ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hκ_gt_q.le, hκ_hi⟩
    have hα_mem : alpha2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hα_lo.le, by linarith⟩
    have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_f alpha2 κ hα_mem hκ_mem) (hint_f κ (1 / 2) hκ_mem h12_mem)
    have hdiff_eq : (∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) - ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u) =
        -(∫ u in alpha2..κ, (1 - Phi u)) := by linarith
    rw [hdiff_eq, abs_neg]
    have hnorm_bound : ∀ u ∈ Set.uIoc alpha2 κ, ‖1 - Phi u‖ ≤ 4 := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
        have hsub : Set.uIoc alpha2 κ ⊆ Set.uIcc alpha2 κ := Set.Ioc_subset_Icc_self
        have := hsub hu
        rw [Set.uIcc] at this
        exact ⟨(le_min hα_mem.1 hκ_mem.1).trans this.1, this.2.trans (max_le hα_mem.2 hκ_mem.2)⟩
      obtain ⟨h0, h4⟩ := Phi_bounds_on_Icc hu_Icc
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |∫ u in alpha2..κ, (1 - Phi u)|
        = ‖∫ u in alpha2..κ, (1 - Phi u)‖ := (Real.norm_eq_abs _).symm
      _ ≤ 4 * |κ - alpha2| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound
      _ < 4 * δ_κ := mul_lt_mul_of_pos_left hκ_dist (by norm_num)
      _ ≤ 4 * (ε / 24) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = ε / 6 := by ring
  -- Combine all four pieces
  rw [Real.dist_eq]
  have hM_div : M N / Real.log (N : ℝ) - c2 =
      ((1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - 1 / 2) +
      (((1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ)) -
        (1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ))) +
      (((1 / Real.log (N : ℝ)) *
          (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
        ∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) +
      ((∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) - ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u)))) := by
    rw [hM_split]
    unfold c2
    have : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    field_simp
    ring
  rw [hM_div]
  set E1 := (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc S N, (1 : ℝ) / a) - 1 / 2
  set E2 := (1 / Real.log (N : ℝ)) *
      (∑ a ∈ Finset.Ioc (KN N) S, (1 - (primeChildSum N a + semiprimeChildSum N a)) / (a : ℝ)) -
    (1 / Real.log (N : ℝ)) *
      (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ))
  set E3 := (1 / Real.log (N : ℝ)) *
      (∑ a ∈ Finset.Ioc (KN N) S, (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
    ∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)
  set E4 := (∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) - ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u)
  linarith [abs_add_le E1 (E2 + (E3 + E4)), abs_add_le E2 (E3 + E4), abs_add_le E3 E4,
    herr_top, herr_PQ, herr_riem, herr_endpt]

end JSP000711

/-! ### Exact `FormalConjectures/ErdosProblems/858.lean` Namespace & Theorem Signatures -/

section FormalConjecturesExport

open Filter Real Asymptotics

namespace Erdos858

/-- `A` has no solution to $at=b$ with $a,b\in A$ and the smallest prime factor of $t$
greater than $a$. -/
def IsAdmissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a

/-- The maximum of $\sum_{n\in A}\frac{1}{n}$ over all admissible $A\subseteq \{1,\ldots,N\}$. -/
noncomputable def M (N : ℕ) : ℝ :=
  sSup {m | ∃ A ⊆ Finset.Icc 1 N, IsAdmissible A ∧ ∑ n ∈ A, (1 : ℝ) / n = m}

/-- Main asymptotic theorem for Erdős Problem #858. -/
theorem erdos_858 : ∃ c : ℝ, Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c) :=
  ⟨JSP000711.c2, JSP000711.tendsto_M_div_log_c2⟩

/-- Strict positivity of the limiting constant $c = c_2 > 0$. -/
theorem erdos_858.variants.positive :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c) :=
  ⟨JSP000711.c2, JSP000711.c2_pos, JSP000711.tendsto_M_div_log_c2⟩

open scoped Classical in
/-- Infinite admissible variant (Alexander [Al66], Erdős–Sárközy–Szemerédi [ESS68]). -/
theorem erdos_858.variants.infinite (A : Set ℕ) (hA : A.Infinite) (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) :
    (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
      fun N : ℕ ↦ log N :=
  JSP000711.erdos_858_infinite A hA h0 hadm

end Erdos858

end FormalConjecturesExport
