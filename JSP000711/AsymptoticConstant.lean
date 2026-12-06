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
public import PaperLib.NumberTheory.EulerProduct.HarmonicInterval

/-!
# Asymptotic Constant, Profile `Φ`, and Uniform Riemann Estimates for JSP-000711 (Erdős #858)

Establishes Sections 3–4 of the discrete-divergence proof for Erdős Problem #858:
* Strict monotonicity and explicit Lipschitz continuity of `Phi` on `[1/4, 1/2]`, unique root
  `alpha2 ∈ (1/4, 1/3)` of `Phi alpha2 = 1`, and positive constant
  `c2 = 1 / 2 + ∫_{alpha2}^{1/2} (1 - Phi u) du > 0`.
* Uniform prime and prime–semiprime asymptotics (`exists_uniform_P_add_Q_approx`).
* Uniform harmonic Riemann-sum convergence (`exists_harmonic_Phi_riemann_approx`).
-/

@[expose] public section

namespace JSP000711

open Finset Filter MeasureTheory Real
open scoped Topology intervalIntegral

/-- Integrand `(1 / v) * log ((1 - u - v) / v)` of `Phi`. -/
noncomputable def phiIntegrand (u v : ℝ) : ℝ :=
  (1 / v) * Real.log ((1 - u - v) / v)

/-- Integral component of `Phi u`: `∫ v in u..((1 - u) / 2), phiIntegrand u v` for `u ≤ 1 / 3`, and `0` otherwise. -/
noncomputable def phiInt (u : ℝ) : ℝ :=
  if u ≤ 1 / 3 then ∫ v in u..((1 - u) / 2), phiIntegrand u v else 0

/-- Asymptotic branching density profile `Φ(u)` on `[1/4, 1/2]`. -/
noncomputable def Phi (u : ℝ) : ℝ :=
  Real.log ((1 - u) / u) + phiInt u

lemma phiIntegrand_continuousOn {u : ℝ} (hu1 : 1 / 4 ≤ u) (_hu2 : u ≤ 1 / 3) :
    ContinuousOn (phiIntegrand u) (Set.Icc u ((1 - u) / 2)) := by
  unfold phiIntegrand
  have hv_pos : ∀ v ∈ Set.Icc u ((1 - u) / 2), v ≠ 0 := fun v hv => by linarith [hv.1]
  have harg_pos : ∀ v ∈ Set.Icc u ((1 - u) / 2), (1 - u - v) / v ≠ 0 := fun v hv => by
    have hv1 : 0 < v := by linarith [hv.1]
    have hv2 : 0 < 1 - u - v := by linarith [hv.2]
    exact (div_pos hv2 hv1).ne'
  refine ContinuousOn.mul (continuousOn_const.div continuousOn_id hv_pos) ?_
  exact Real.continuousOn_log.comp
    (((continuousOn_const.sub continuousOn_id).div continuousOn_id hv_pos)) harg_pos

lemma phiIntegrand_intervalIntegrable {u a b : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 1 / 3)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ (1 - u) / 2) :
    IntervalIntegrable (phiIntegrand u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (phiIntegrand_continuousOn hu1 hu2).mono (Set.Icc_subset_Icc ha hb)

lemma phiIntegrand_bounds {u v : ℝ} (hu1 : 1 / 4 ≤ u) (_hu2 : u ≤ 1 / 3)
    (hv1 : u ≤ v) (hv2 : v ≤ (1 - u) / 2) :
    0 ≤ phiIntegrand u v ∧ phiIntegrand u v ≤ 4 := by
  unfold phiIntegrand
  have hv_pos : 0 < v := by linarith
  have h1 : 1 ≤ (1 - u - v) / v := (one_le_div hv_pos).mpr (by linarith)
  have h2 : (1 - u - v) / v ≤ 2 := (div_le_iff₀ hv_pos).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log ((1 - u - v) / v) := Real.log_nonneg h1
  have hlog_le1 : Real.log ((1 - u - v) / v) ≤ 1 := by
    calc Real.log ((1 - u - v) / v) ≤ Real.log 2 := Real.log_le_log (by positivity) h2
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hinv_le4 : 1 / v ≤ 4 := (div_le_iff₀ hv_pos).mpr (by linarith)
  refine ⟨mul_nonneg (by positivity) hlog_nn, ?_⟩
  calc (1 / v) * Real.log ((1 - u - v) / v) ≤ 4 * 1 :=
      mul_le_mul hinv_le4 hlog_le1 hlog_nn (by norm_num)
    _ = 4 := mul_one 4

/-- Helper: `|log x - log y| ≤ |x - y| / c` whenever `0 < c ≤ x` and `c ≤ y`. -/
lemma abs_log_sub_log_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hle)
  have hy_pos : 0 < y := lt_of_lt_of_le hc hy
  have hx_pos : 0 < x := lt_of_lt_of_le hc hx
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy_pos hle)),
    abs_of_nonneg (sub_nonneg.mpr hle), ← Real.log_div hx_pos.ne' hy_pos.ne']
  have h1 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
  have h2 : x / y - 1 = (x - y) / y := by field_simp
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hc hy)

/-- Lipschitz bound on `v ↦ log ((1 - u - v) / v)` over `[u, (1 - u) / 2]` for `u ∈ [1/4, 1/3]`. -/
lemma abs_log_ratio_sub_le {u v₁ v₂ : ℝ} (hu1 : 1 / 4 ≤ u) (_hu2 : u ≤ 1 / 3)
    (hv₁_lo : u ≤ v₁) (hv₁_hi : v₁ ≤ (1 - u) / 2)
    (hv₂_lo : u ≤ v₂) (hv₂_hi : v₂ ≤ (1 - u) / 2) :
    |Real.log ((1 - u - v₁) / v₁) - Real.log ((1 - u - v₂) / v₂)| ≤ 8 * |v₁ - v₂| := by
  have hv₁_ge : 1 / 4 ≤ v₁ := hu1.trans hv₁_lo
  have hv₂_ge : 1 / 4 ≤ v₂ := hu1.trans hv₂_lo
  have hnum₁_ge : 1 / 4 ≤ 1 - u - v₁ := by linarith
  have hnum₂_ge : 1 / 4 ≤ 1 - u - v₂ := by linarith
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  have halg : (Real.log (1 - u - v₁) - Real.log v₁) - (Real.log (1 - u - v₂) - Real.log v₂) =
      (Real.log (1 - u - v₁) - Real.log (1 - u - v₂)) - (Real.log v₁ - Real.log v₂) := by ring
  rw [halg]
  have hL1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 4) hnum₁_ge hnum₂_ge
  have hL2 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 4) hv₁_ge hv₂_ge
  have hsub1 : |(1 - u - v₁) - (1 - u - v₂)| = |v₁ - v₂| := by
    rw [show (1 - u - v₁) - (1 - u - v₂) = -(v₁ - v₂) by ring, abs_neg]
  rw [hsub1] at hL1
  calc |(Real.log (1 - u - v₁) - Real.log (1 - u - v₂)) - (Real.log v₁ - Real.log v₂)|
      ≤ |Real.log (1 - u - v₁) - Real.log (1 - u - v₂)| + |Real.log v₁ - Real.log v₂| := abs_sub _ _
    _ ≤ |v₁ - v₂| / (1 / 4) + |v₁ - v₂| / (1 / 4) := add_le_add hL1 hL2
    _ = 8 * |v₁ - v₂| := by ring

/-- Pointwise Lipschitz bound on `v ↦ phiIntegrand u v` over `[u, (1 - u) / 2]` for `u ∈ [1/4, 1/3]`. -/
lemma abs_phiIntegrand_sub_le {u v₁ v₂ : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 1 / 3)
    (hv₁_lo : u ≤ v₁) (hv₁_hi : v₁ ≤ (1 - u) / 2)
    (hv₂_lo : u ≤ v₂) (hv₂_hi : v₂ ≤ (1 - u) / 2) :
    |phiIntegrand u v₁ - phiIntegrand u v₂| ≤ 48 * |v₁ - v₂| := by
  have hlog_diff := abs_log_ratio_sub_le hu1 hu2 hv₁_lo hv₁_hi hv₂_lo hv₂_hi
  unfold phiIntegrand
  have hv₁_ge : 1 / 4 ≤ v₁ := hu1.trans hv₁_lo
  have hv₂_ge : 1 / 4 ≤ v₂ := hu1.trans hv₂_lo
  have hlog₂_le1 : |Real.log ((1 - u - v₂) / v₂)| ≤ 1 := by
    have h1 : 1 ≤ (1 - u - v₂) / v₂ := (one_le_div (by linarith)).mpr (by linarith)
    have h2 : (1 - u - v₂) / v₂ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    calc Real.log ((1 - u - v₂) / v₂) ≤ Real.log 2 := Real.log_le_log (by positivity) h2
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hinv_diff : |1 / v₁ - 1 / v₂| ≤ 16 * |v₁ - v₂| := by
    have hid : 1 / v₁ - 1 / v₂ = (v₂ - v₁) / (v₁ * v₂) := by
      have : v₁ ≠ 0 := by linarith
      have : v₂ ≠ 0 := by linarith
      field_simp
    rw [hid, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < v₁ * v₂)]
    rw [div_le_iff₀ (by positivity : 0 < v₁ * v₂)]
    have hprod : (1 / 16 : ℝ) ≤ v₁ * v₂ := by nlinarith
    nlinarith [abs_nonneg (v₁ - v₂)]
  have hinv₁_le : |1 / v₁| ≤ 4 := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsplit : (1 / v₁) * Real.log ((1 - u - v₁) / v₁) - (1 / v₂) * Real.log ((1 - u - v₂) / v₂) =
      (1 / v₁) * (Real.log ((1 - u - v₁) / v₁) - Real.log ((1 - u - v₂) / v₂)) +
        (1 / v₁ - 1 / v₂) * Real.log ((1 - u - v₂) / v₂) := by ring
  rw [hsplit]
  calc |(1 / v₁) * (Real.log ((1 - u - v₁) / v₁) - Real.log ((1 - u - v₂) / v₂)) +
          (1 / v₁ - 1 / v₂) * Real.log ((1 - u - v₂) / v₂)|
      ≤ |(1 / v₁) * (Real.log ((1 - u - v₁) / v₁) - Real.log ((1 - u - v₂) / v₂))| +
          |(1 / v₁ - 1 / v₂) * Real.log ((1 - u - v₂) / v₂)| := abs_add_le _ _
    _ = |1 / v₁| * |Real.log ((1 - u - v₁) / v₁) - Real.log ((1 - u - v₂) / v₂)| +
          |1 / v₁ - 1 / v₂| * |Real.log ((1 - u - v₂) / v₂)| := by rw [abs_mul, abs_mul]
    _ ≤ 4 * (8 * |v₁ - v₂|) + (16 * |v₁ - v₂|) * 1 :=
        add_le_add (mul_le_mul hinv₁_le hlog_diff (abs_nonneg _) (by norm_num))
          (mul_le_mul hinv_diff hlog₂_le1 (abs_nonneg _) (by positivity))
    _ = 48 * |v₁ - v₂| := by ring

/-- On `[1/4, 1/3]`, `phiInt` is antitone and `22`-Lipschitz. -/
lemma phiInt_sub_bounds_on_Icc {u₁ u₂ : ℝ} (hu₁ : 1 / 4 ≤ u₁) (hle : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1 / 3) :
    0 ≤ phiInt u₁ - phiInt u₂ ∧ phiInt u₁ - phiInt u₂ ≤ 22 * (u₂ - u₁) := by
  have hu₁_3 : u₁ ≤ 1 / 3 := hle.trans hu₂
  have hu₂_4 : 1 / 4 ≤ u₂ := hu₁.trans hle
  simp only [phiInt, hu₁_3, hu₂, ↓reduceIte]
  have hmid : u₂ ≤ (1 - u₂) / 2 := by linarith
  have hright : (1 - u₂) / 2 ≤ (1 - u₁) / 2 := by linarith
  have hint1 := phiIntegrand_intervalIntegrable hu₁ hu₁_3 le_rfl hle (hmid.trans hright)
  have hint2 := phiIntegrand_intervalIntegrable hu₁ hu₁_3 hle hmid hright
  have hint3 := phiIntegrand_intervalIntegrable hu₁ hu₁_3 (hle.trans hmid) hright le_rfl
  have hint2_u2 := phiIntegrand_intervalIntegrable hu₂_4 hu₂ le_rfl hmid le_rfl
  have hsplit12 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsplit123 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
  rw [← hsplit123, ← hsplit12]
  set I_left := ∫ v in u₁..u₂, phiIntegrand u₁ v
  set I_mid1 := ∫ v in u₂..((1 - u₂) / 2), phiIntegrand u₁ v
  set I_right := ∫ v in ((1 - u₂) / 2)..((1 - u₁) / 2), phiIntegrand u₁ v
  set I_mid2 := ∫ v in u₂..((1 - u₂) / 2), phiIntegrand u₂ v
  have hI_left_nn : 0 ≤ I_left :=
    intervalIntegral.integral_nonneg hle fun v hv =>
      (phiIntegrand_bounds hu₁ hu₁_3 hv.1 (hv.2.trans (hmid.trans hright))).1
  have hI_left_ub : I_left ≤ 4 * (u₂ - u₁) := by
    calc I_left ≤ ∫ _v in u₁..u₂, (4 : ℝ) :=
          intervalIntegral.integral_mono_on hle hint1 intervalIntegrable_const fun v hv =>
            (phiIntegrand_bounds hu₁ hu₁_3 hv.1 (hv.2.trans (hmid.trans hright))).2
      _ = 4 * (u₂ - u₁) := by simp; ring
  have hI_right_nn : 0 ≤ I_right :=
    intervalIntegral.integral_nonneg hright fun v hv =>
      (phiIntegrand_bounds hu₁ hu₁_3 (hle.trans (hmid.trans hv.1)) hv.2).1
  have hI_right_ub : I_right ≤ 2 * (u₂ - u₁) := by
    calc I_right ≤ ∫ _v in ((1 - u₂) / 2)..((1 - u₁) / 2), (4 : ℝ) :=
          intervalIntegral.integral_mono_on hright hint3 intervalIntegrable_const fun v hv =>
            (phiIntegrand_bounds hu₁ hu₁_3 (hle.trans (hmid.trans hv.1)) hv.2).2
      _ = 2 * (u₂ - u₁) := by simp; ring
  have hmid_diff_nn : 0 ≤ I_mid1 - I_mid2 := by
    rw [sub_nonneg]
    refine intervalIntegral.integral_mono_on hmid hint2_u2 hint2 fun v hv => ?_
    unfold phiIntegrand
    have hv_pos : 0 < v := by linarith [hv.1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (div_pos (by linarith [hv.2]) hv_pos)
    exact div_le_div_of_nonneg_right (by linarith) hv_pos.le
  have hmid_diff_ub : I_mid1 - I_mid2 ≤ 16 * (u₂ - u₁) := by
    rw [← intervalIntegral.integral_sub hint2 hint2_u2]
    calc (∫ v in u₂..((1 - u₂) / 2), (phiIntegrand u₁ v - phiIntegrand u₂ v))
        ≤ ∫ _v in u₂..((1 - u₂) / 2), (16 * (u₂ - u₁)) := by
          refine intervalIntegral.integral_mono_on hmid (hint2.sub hint2_u2) intervalIntegrable_const
            fun v hv => ?_
          unfold phiIntegrand
          have hnum1 : 1 / 4 ≤ 1 - u₁ - v := by linarith [hv.2]
          have hnum2 : 1 / 4 ≤ 1 - u₂ - v := by linarith [hv.2]
          have hv_ge : 1 / 4 ≤ v := hu₂_4.trans hv.1
          rw [← mul_sub, Real.log_div (by linarith) (by linarith),
            Real.log_div (by linarith) (by linarith)]
          have halg : (Real.log (1 - u₁ - v) - Real.log v) - (Real.log (1 - u₂ - v) - Real.log v) =
              Real.log (1 - u₁ - v) - Real.log (1 - u₂ - v) := by ring
          rw [halg]
          have hlog_le : Real.log (1 - u₁ - v) - Real.log (1 - u₂ - v) ≤ 4 * (u₂ - u₁) := by
            have habs := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 4) hnum1 hnum2
            have h1 := le_abs_self (Real.log (1 - u₁ - v) - Real.log (1 - u₂ - v))
            have h2 : |(1 - u₁ - v) - (1 - u₂ - v)| = u₂ - u₁ := by
              rw [show (1 - u₁ - v) - (1 - u₂ - v) = u₂ - u₁ by ring,
                abs_of_nonneg (sub_nonneg.mpr hle)]
            rw [h2] at habs
            linarith
          have hinv_le : 1 / v ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
          have hlog_nn : 0 ≤ Real.log (1 - u₁ - v) - Real.log (1 - u₂ - v) :=
            sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
          calc (1 / v) * (Real.log (1 - u₁ - v) - Real.log (1 - u₂ - v))
              ≤ 4 * (4 * (u₂ - u₁)) := mul_le_mul hinv_le hlog_le hlog_nn (by norm_num)
            _ = 16 * (u₂ - u₁) := by ring
      _ = (((1 - u₂) / 2) - u₂) * (16 * (u₂ - u₁)) := by simp; ring
      _ ≤ 1 * (16 * (u₂ - u₁)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (sub_nonneg.mpr hle))
      _ = 16 * (u₂ - u₁) := one_mul _
  constructor <;> linarith

lemma phiInt_one_third : phiInt (1 / 3) = 0 := by
  have hle : (1 / 3 : ℝ) ≤ 1 / 3 := le_rfl
  simp only [phiInt, hle, ↓reduceIte]
  have : (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 := by ring
  rw [this, intervalIntegral.integral_same]

/-- Global monotonicity and `22`-Lipschitz bound for `phiInt` on `[1/4, 1/2]`. -/
lemma phiInt_sub_bounds {u₁ u₂ : ℝ} (hu₁ : 1 / 4 ≤ u₁) (hle : u₁ ≤ u₂) (_hu₂ : u₂ ≤ 1 / 2) :
    0 ≤ phiInt u₁ - phiInt u₂ ∧ phiInt u₁ - phiInt u₂ ≤ 22 * (u₂ - u₁) := by
  by_cases h₂ : u₂ ≤ 1 / 3
  · exact phiInt_sub_bounds_on_Icc hu₁ hle h₂
  · have hp₂ : phiInt u₂ = 0 := by simp only [phiInt, h₂, ↓reduceIte]
    by_cases h₁ : u₁ ≤ 1 / 3
    · obtain ⟨hnn, hub⟩ := phiInt_sub_bounds_on_Icc hu₁ h₁ le_rfl
      rw [phiInt_one_third, sub_zero] at hnn hub
      rw [hp₂, sub_zero]
      push Not at h₂
      exact ⟨hnn, hub.trans (by linarith)⟩
    · have hp₁ : phiInt u₁ = 0 := by simp only [phiInt, h₁, ↓reduceIte]
      rw [hp₁, hp₂, sub_self]
      exact ⟨le_rfl, mul_nonneg (by norm_num) (sub_nonneg.mpr hle)⟩

/-- **Lemma 15a (Strict Monotonicity of `Phi`)**: `Phi` is strictly decreasing on `[1/4, 1/2]`. -/
theorem strictAntiOn_Phi : StrictAntiOn Phi (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold Phi
  have hlog : Real.log ((1 - u₂) / u₂) < Real.log ((1 - u₁) / u₁) := by
    apply Real.log_lt_log (div_pos (by linarith [hu₂.2]) (by linarith [hu₂.1]))
    rw [div_lt_div_iff₀ (by linarith [hu₂.1]) (by linarith [hu₁.1])]
    nlinarith [hu₁.1, hu₂.2]
  have hint := (phiInt_sub_bounds hu₁.1 hlt.le hu₂.2).1
  linarith

/-- Explicit `38`-Lipschitz bound for `Phi` on `[1/4, 1/2]`. -/
theorem abs_Phi_sub_le {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))
    (hu₂ : u₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    |Phi u₁ - Phi u₂| ≤ 38 * |u₁ - u₂| := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]
    exact this hu₂ hu₁ (le_of_not_ge hle)
  have hs_abs : |u₁ - u₂| = u₂ - u₁ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [hs_abs]
  unfold Phi
  have hlog_diff : |Real.log ((1 - u₁) / u₁) - Real.log ((1 - u₂) / u₂)| ≤ 16 * (u₂ - u₁) := by
    rw [Real.log_div (by linarith [hu₁.2]) (by linarith [hu₁.1]),
      Real.log_div (by linarith [hu₂.2]) (by linarith [hu₂.1])]
    have halg : (Real.log (1 - u₁) - Real.log u₁) - (Real.log (1 - u₂) - Real.log u₂) =
        (Real.log (1 - u₁) - Real.log (1 - u₂)) - (Real.log u₁ - Real.log u₂) := by ring
    rw [halg]
    have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 4)
      (show 1 / 4 ≤ 1 - u₁ by linarith [hu₁.2]) (show 1 / 4 ≤ 1 - u₂ by linarith [hu₂.2])
    have h2 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 4) hu₁.1 hu₂.1
    have hs1 : |(1 - u₁) - (1 - u₂)| = u₂ - u₁ := by
      rw [show (1 - u₁) - (1 - u₂) = u₂ - u₁ by ring, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hs1] at h1; rw [hs_abs] at h2
    calc |(Real.log (1 - u₁) - Real.log (1 - u₂)) - (Real.log u₁ - Real.log u₂)|
        ≤ |Real.log (1 - u₁) - Real.log (1 - u₂)| + |Real.log u₁ - Real.log u₂| := abs_sub _ _
      _ ≤ (u₂ - u₁) / (1 / 4) + (u₂ - u₁) / (1 / 4) := add_le_add h1 h2
      _ = 8 * (u₂ - u₁) := by ring
      _ ≤ 16 * (u₂ - u₁) := by linarith
  obtain ⟨hnn, hub⟩ := phiInt_sub_bounds hu₁.1 hle hu₂.2
  have hp_abs : |phiInt u₁ - phiInt u₂| ≤ 22 * (u₂ - u₁) := by rwa [abs_of_nonneg hnn]
  calc |(Real.log ((1 - u₁) / u₁) + phiInt u₁) - (Real.log ((1 - u₂) / u₂) + phiInt u₂)|
      = |(Real.log ((1 - u₁) / u₁) - Real.log ((1 - u₂) / u₂)) + (phiInt u₁ - phiInt u₂)| := by ring_nf
    _ ≤ |Real.log ((1 - u₁) / u₁) - Real.log ((1 - u₂) / u₂)| + |phiInt u₁ - phiInt u₂| := abs_add_le _ _
    _ ≤ 16 * (u₂ - u₁) + 22 * (u₂ - u₁) := add_le_add hlog_diff hp_abs
    _ = 38 * (u₂ - u₁) := by ring

theorem continuousOn_Phi : ContinuousOn Phi (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / 40, by positivity, fun v hv huv => ?_⟩
  rw [Real.dist_eq] at huv ⊢
  calc |Phi v - Phi u| ≤ 38 * |v - u| := abs_Phi_sub_le hv hu
    _ < 38 * (ε / 40) := mul_lt_mul_of_pos_left huv (by norm_num)
    _ < ε := by linarith

lemma Phi_bounds_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 ≤ Phi u ∧ Phi u ≤ 4 := by
  have hlo : Phi (1 / 2) ≤ Phi u :=
    strictAntiOn_Phi.antitoneOn hu (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4) (1 / 2)) hu.2
  have hhi : Phi u ≤ Phi (1 / 4) :=
    strictAntiOn_Phi.antitoneOn (⟨le_rfl, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Icc (1 / 4) (1 / 2)) hu hu.1
  have h12 : Phi (1 / 2) = 0 := by
    have hnot : ¬ ((1 / 2 : ℝ) ≤ 1 / 3) := by norm_num
    have hdiv1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
    simp only [Phi, phiInt, hnot, ↓reduceIte, hdiv1, Real.log_one, add_zero]
  have h14 : Phi (1 / 4) ≤ 4 := by
    unfold Phi
    have h1 : (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 := by norm_num
    rw [h1]
    have hlog3' : Real.log 3 ≤ 2 := by
      have h34 : (3 : ℝ) ≤ 2 ^ (2 : ℕ) := by norm_num
      calc Real.log 3 ≤ Real.log (2 ^ (2 : ℕ)) := Real.log_le_log (by norm_num) h34
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 2 := by linarith [Real.log_two_lt_d9]
    have hp14 : phiInt (1 / 4) ≤ 2 := by
      have h := (phiInt_sub_bounds (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3) (by norm_num)).2
      rw [phiInt_one_third, sub_zero] at h
      linarith
    linarith
  rw [h12] at hlo
  exact ⟨hlo, hhi.trans h14⟩

lemma Phi_one_fourth_gt_one : 1 < Phi (1 / 4) := by
  unfold Phi
  have h1 : (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 := by norm_num
  rw [h1]
  have hlog3 : 1 < Real.log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hp_nn : 0 ≤ phiInt (1 / 4) := by
    have h := (phiInt_sub_bounds (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3) (by norm_num)).1
    rwa [phiInt_one_third, sub_zero] at h
  linarith

lemma Phi_one_third_lt_one : Phi (1 / 3) < 1 := by
  unfold Phi
  rw [phiInt_one_third, add_zero]
  have h1 : (1 - (1 / 3 : ℝ)) / (1 / 3) = 2 := by norm_num
  rw [h1]
  linarith [Real.log_two_lt_d9]

/-- Existence of a root in `(1/4, 1/3)` where `Phi u = 1`. -/
lemma exists_alpha2 : ∃ α ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3), Phi α = 1 := by
  have hcont : ContinuousOn Phi (Set.Icc (1 / 4 : ℝ) (1 / 3)) :=
    continuousOn_Phi.mono (Set.Icc_subset_Icc_right (by norm_num))
  have hmem : (1 : ℝ) ∈ Set.Icc (Phi (1 / 3)) (Phi (1 / 4)) :=
    ⟨Phi_one_third_lt_one.le, Phi_one_fourth_gt_one.le⟩
  obtain ⟨α, hαIcc, hPhiα⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3) hcont hmem
  have hne1 : α ≠ 1 / 4 := fun h => by subst h; linarith [Phi_one_fourth_gt_one]
  have hne2 : α ≠ 1 / 3 := fun h => by subst h; linarith [Phi_one_third_lt_one]
  exact ⟨α, ⟨lt_of_le_of_ne hαIcc.1 hne1.symm, lt_of_le_of_ne hαIcc.2 hne2⟩, hPhiα⟩

/-- Unique root `alpha2 ∈ (1/4, 1/3)` of `Phi alpha2 = 1`. -/
noncomputable def alpha2 : ℝ :=
  Classical.choose exists_alpha2

lemma alpha2_mem_Ioo : alpha2 ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3) :=
  (Classical.choose_spec exists_alpha2).1

lemma Phi_alpha2 : Phi alpha2 = 1 :=
  (Classical.choose_spec exists_alpha2).2

/-- Explicit asymptotic constant `c₂ = 1 / 2 + ∫_{α₂}^{1/2} (1 - Φ(u)) du`. -/
noncomputable def c2 : ℝ :=
  1 / 2 + ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u)

theorem c2_pos : 0 < c2 := by
  unfold c2
  have hα_lo : 1 / 4 < alpha2 := alpha2_mem_Ioo.1
  have hα_hi : alpha2 < 1 / 3 := alpha2_mem_Ioo.2
  have hle : alpha2 ≤ 1 / 2 := by linarith
  have hint_nn : 0 ≤ ∫ u in alpha2..(1 / 2 : ℝ), (1 - Phi u) := by
    refine intervalIntegral.integral_nonneg hle fun u hu => ?_
    have hPhi_le : Phi u ≤ Phi alpha2 :=
      strictAntiOn_Phi.antitoneOn ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hu.1], hu.2⟩ hu.1
    rw [Phi_alpha2] at hPhi_le
    linarith
  linarith

/-! ### Interval Prime & Harmonic Estimates -/

/-- **Lemma 11 (Natural-Cutoff Interval Prime Reciprocal Estimate)**:
for integers `2 ≤ A ≤ B`, `|(∑_{A < p ≤ B, p prime} 1 / p) - log (log B / log A)| ≤ 30 / log A`. -/
lemma abs_sum_Ioc_prime_sub_log_div_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / p) -
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤ 30 / Real.log (A : ℝ) := by
  have hA_r : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB_r : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hm := EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hA_r hAB_r
  rw [Nat.floor_natCast, Nat.floor_natCast] at hm
  have hset : (Finset.Icc 1 B).filter Nat.Prime \ (Finset.Icc 1 A).filter Nat.Prime =
      (Finset.Ioc A B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpB⟩, hpr⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨⟨hpr.one_le, by omega⟩, hpr⟩, hpB⟩, hpr⟩
    · rintro ⟨⟨hpA, hpB⟩, hpr⟩
      exact ⟨⟨⟨hpr.one_le, hpB⟩, hpr⟩, fun ⟨⟨_, hle⟩, _⟩ => by omega⟩
  rwa [hset] at hm

/-- Telescoping interval harmonic estimate: for `1 ≤ A ≤ B`,
`|(∑ a ∈ Ioc A B, 1 / a) - (log B - log A)| ≤ 1 / A`. -/
lemma abs_sum_Ioc_one_div_sub_log_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    |(∑ a ∈ Finset.Ioc A B, (1 : ℝ) / a) - (Real.log (B : ℝ) - Real.log (A : ℝ))| ≤
      1 / (A : ℝ) := by
  have hub : ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / a ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hA.trans hk)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        push_cast
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        have hid : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by field_simp; ring
        rwa [hid] at h1
      linarith
  have hlb : Real.log ((B : ℝ) + 1) - Real.log ((A : ℝ) + 1) ≤ ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / a := by
    clear hub
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp)]
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [← Real.log_div (by positivity) hk1_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 + 1) hk1_pos)
        have hid : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
        rwa [hid] at h1
      push_cast at hstep ⊢
      linarith
  have hB_le : Real.log (B : ℝ) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr (hA.trans hAB)) (by linarith)
  have hA_diff : Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
    have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
    rw [← Real.log_div (by positivity) hA_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (A : ℝ) + 1) hA_pos)
    have hid : ((A : ℝ) + 1) / (A : ℝ) - 1 = 1 / (A : ℝ) := by field_simp; ring
    rwa [hid] at h1
  rw [abs_le]
  constructor <;> linarith

/-- Partition of `Finset.Ioc (B 0) (B M)` along any monotone sequence `B : ℕ → ℕ`. -/
lemma Ioc_eq_biUnion_slabs {B : ℕ → ℕ} (hB : Monotone B) (M : ℕ) :
    Finset.Ioc (B 0) (B M) = (Finset.range M).biUnion (fun j => Finset.Ioc (B j) (B (j + 1))) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    have h0m : B 0 ≤ B m := hB (Nat.zero_le m)
    have hm1 : B m ≤ B (m + 1) := hB (Nat.le_succ m)
    omega

/-- Pairwise disjointness of `Ioc (B j) (B (j + 1))` along a monotone sequence `B : ℕ → ℕ`. -/
lemma slabs_disjoint {B : ℕ → ℕ} (hB : Monotone B) :
    ∀ i : ℕ, ∀ j : ℕ, i ≠ j → Disjoint (Finset.Ioc (B i) (B (i + 1))) (Finset.Ioc (B j) (B (j + 1))) := by
  intro i j hne
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases Finset.mem_Ioc.mp hxi with ⟨h1, h2⟩
  rcases Finset.mem_Ioc.mp hxj with ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : B (i + 1) ≤ B j := hB hlt
    omega
  · have : B (j + 1) ≤ B i := hB hgt
    omega

/-- Helper 1 for Lemma 14: uniform `primeChildSum` error `≤ 124 / log N`. -/
lemma abs_primeChildSum_sub_log_le {N a : ℕ} (hN16 : 16 ≤ N)
    (ha_r_ge16 : (16 : ℝ) < a) (ha_lo : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ)) (ha_sq : a * a ≤ N) :
    |primeChildSum N a - Real.log ((1 - Real.log (a : ℝ) / Real.log (N : ℝ)) /
        (Real.log (a : ℝ) / Real.log (N : ℝ)))| ≤ 124 / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 2 ≤ N by omega))
  have ha_ge2 : 2 ≤ a := by
    have : (2 : ℝ) < a := by linarith
    exact_mod_cast this.le
  have ha_le_div : a ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).mpr ha_sq
  set u : ℝ := Real.log (a : ℝ) / Real.log (N : ℝ)
  have hu_gt : 1 / 4 < u := by
    dsimp [u]
    rw [lt_div_iff₀ hlogN_pos]
    have hlog_lt := Real.log_lt_log (by positivity) ha_lo
    rw [Real.log_rpow hN_pos] at hlog_lt
    linarith
  unfold primeChildSum
  have hm1 := abs_sum_Ioc_prime_sub_log_div_le ha_ge2 ha_le_div
  have hNa_ge : (a : ℝ) ≤ (N / a : ℕ) := by exact_mod_cast ha_le_div
  have hNa_real : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N a)
  have hNa_gt : (N : ℝ) / a - 1 < ((N / a : ℕ) : ℝ) := by
    have hlt : N < (N / a + 1) * a := by
      have h1 : N < N / a * a + a := Nat.lt_div_mul_add (by omega : 0 < a)
      linarith
    have hlt_r : (N : ℝ) < (((N / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < a)).mpr hlt_r
    linarith
  have hlog_a_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (a : ℝ) :=
    ((lt_div_iff₀ hlogN_pos).mp hu_gt).le
  have hlog_Na_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log ((N / a : ℕ) : ℝ) :=
    hlog_a_ge.trans (Real.log_le_log (by positivity) hNa_ge)
  have hlog_Na_diff : |Real.log ((N / a : ℕ) : ℝ) - Real.log ((N : ℝ) / a)| ≤ 1 := by
    have hNa_16 : (16 : ℝ) ≤ ((N / a : ℕ) : ℝ) := ha_r_ge16.le.trans hNa_ge
    have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 16) hNa_16 (hNa_16.trans hNa_real)
    have hd : |((N / a : ℕ) : ℝ) - (N : ℝ) / a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |Real.log ((N / a : ℕ) : ℝ) - Real.log ((N : ℝ) / a)|
        ≤ 1 / 16 := h1.trans (div_le_div_of_nonneg_right hd (by norm_num))
      _ ≤ 1 := by norm_num
  have hratio_eq : Real.log ((N : ℝ) / a) / Real.log (a : ℝ) = (1 - u) / u := by
    rw [Real.log_div hN_pos.ne' (by positivity)]
    dsimp [u]
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    have hloga_ne : Real.log (a : ℝ) ≠ 0 := by linarith
    field_simp
  have hlog_ratio_diff :
      |Real.log (Real.log ((N / a : ℕ) : ℝ) / Real.log (a : ℝ)) - Real.log ((1 - u) / u)| ≤
        4 / Real.log (N : ℝ) := by
    have hNa_pos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by linarith
    have hlog_Ndiva_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / a) :=
      hlog_Na_ge.trans (Real.log_le_log hNa_pos hNa_real)
    rw [← hratio_eq, Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    have halg : (Real.log (Real.log ((N / a : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ))) -
          (Real.log (Real.log ((N : ℝ) / a)) - Real.log (Real.log (a : ℝ))) =
        Real.log (Real.log ((N / a : ℕ) : ℝ)) - Real.log (Real.log ((N : ℝ) / a)) := by ring
    rw [halg]
    have h2 := abs_log_sub_log_le (by positivity : 0 < (1 / 4) * Real.log (N : ℝ)) hlog_Na_ge hlog_Ndiva_ge
    calc |Real.log (Real.log ((N / a : ℕ) : ℝ)) - Real.log (Real.log ((N : ℝ) / a))|
        ≤ 1 / ((1 / 4) * Real.log (N : ℝ)) :=
          h2.trans (div_le_div_of_nonneg_right hlog_Na_diff (by positivity))
      _ = 4 / Real.log (N : ℝ) := by ring
  have h30 : 30 / Real.log (a : ℝ) ≤ 120 / Real.log (N : ℝ) := by
    calc 30 / Real.log (a : ℝ) ≤ 30 / ((1 / 4) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_a_ge
      _ = 120 / Real.log (N : ℝ) := by ring
  calc |(∑ p ∈ (Finset.Ioc a (N / a)).filter Nat.Prime, (1 : ℝ) / p) - Real.log ((1 - u) / u)|
      ≤ |(∑ p ∈ (Finset.Ioc a (N / a)).filter Nat.Prime, (1 : ℝ) / p) -
            Real.log (Real.log ((N / a : ℕ) : ℝ) / Real.log (a : ℝ))| +
          |Real.log (Real.log ((N / a : ℕ) : ℝ) / Real.log (a : ℝ)) - Real.log ((1 - u) / u)| :=
        abs_sub_le _ _ _
    _ ≤ 120 / Real.log (N : ℝ) + 4 / Real.log (N : ℝ) := add_le_add (hm1.trans h30) hlog_ratio_diff
    _ = 124 / Real.log (N : ℝ) := by ring

/-- Helper 2 for Lemma 14: inner `q`-sum accuracy `≤ 130 / log N` for primes `a < p ≤ ⌊N^((1-u)/2)⌋₊`. -/
private lemma abs_inner_prime_sum_sub_log_le {N a p : ℕ} (hN16 : 16 ≤ N)
    (ha_r_ge16 : (16 : ℝ) < a) (ha_lo : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ))
    (hp_pr : p.Prime) (hap : a < p)
    (hp_hi : p ≤ ⌊(N : ℝ) ^ ((1 - Real.log (a : ℝ) / Real.log (N : ℝ)) / 2)⌋₊) :
    |(∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
        Real.log ((1 - Real.log (a : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)) /
          (Real.log (p : ℝ) / Real.log (N : ℝ)))| ≤ 130 / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 2 ≤ N by omega))
  set u : ℝ := Real.log (a : ℝ) / Real.log (N : ℝ)
  set vp : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mp (by linarith : (0 : ℝ) < a)
  have hp_r_le : (p : ℝ) ≤ (N : ℝ) ^ ((1 - u) / 2) :=
    (by exact_mod_cast hp_hi : (p : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have ha_rpow : (a : ℝ) = (N : ℝ) ^ u := by
    dsimp [u]
    rw [Real.rpow_def_of_pos hN_pos, mul_div_cancel₀ _ hlogN_pos.ne', Real.exp_log (by positivity)]
  have hap2_r : (a : ℝ) * (p : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
    calc (a : ℝ) * (p : ℝ) * (p : ℝ)
        = (a : ℝ) * ((p : ℝ) * (p : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ u * ((N : ℝ) ^ ((1 - u) / 2) * (N : ℝ) ^ ((1 - u) / 2)) := by
          rw [← ha_rpow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hp_r_le hp_r_le (by positivity) (by positivity)) (by positivity)
      _ = (N : ℝ) ^ (u + ((1 - u) / 2 + (1 - u) / 2)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ = (N : ℝ) := by
          have : u + ((1 - u) / 2 + (1 - u) / 2) = 1 := by ring
          rw [this, Real.rpow_one]
  have hp_le_K : p ≤ N / (a * p) := by
    have hap2 : p * (a * p) ≤ N := by
      have : a * p * p ≤ N := by exact_mod_cast hap2_r
      linarith
    exact (Nat.le_div_iff_mul_le (mul_pos ha_pos hp_pr.pos)).mpr hap2
  let K := N / (a * p)
  have hIcc_split : (Finset.Icc p K).filter Nat.Prime =
      insert p ((Finset.Ioc p K).filter Nat.Prime) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpq, hqK⟩, hqpr⟩
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, hqK⟩, hqpr⟩
    · rintro (rfl | ⟨⟨hlt, hqK⟩, hqpr⟩)
      · exact ⟨⟨le_rfl, hp_le_K⟩, hp_pr⟩
      · exact ⟨⟨hlt.le, hqK⟩, hqpr⟩
  have hp_notin : p ∉ (Finset.Ioc p K).filter Nat.Prime := by simp
  rw [hIcc_split, Finset.sum_insert hp_notin]
  have hmK := abs_sum_Ioc_prime_sub_log_div_le hp_pr.two_le hp_le_K
  have hp_gt_rpow : (N : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) := ha_lo.trans (by exact_mod_cast hap)
  have hlogp_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
    have h2 := Real.log_lt_log (by positivity) hp_gt_rpow
    rw [Real.log_rpow hN_pos] at h2
    linarith
  have h30_p : 30 / Real.log (p : ℝ) ≤ 120 / Real.log (N : ℝ) := by
    calc 30 / Real.log (p : ℝ) ≤ 30 / ((1 / 4) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogp_ge
      _ = 120 / Real.log (N : ℝ) := by ring
  have h1p_le : (1 : ℝ) / p ≤ 4 / Real.log (N : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) ^ (1 / 4 : ℝ))
    rw [Real.log_rpow hN_pos] at h1
    have hp_pos_r : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
    rw [div_le_div_iff₀ hp_pos_r hlogN_pos]
    nlinarith
  -- Bound `|log (log K / log p) - log ((1 - u - vp) / vp)| ≤ 4 / log N`
  have hK_ge_p : (p : ℝ) ≤ K := by exact_mod_cast hp_le_K
  have hap_pos_r : (0 : ℝ) < (a * p : ℕ) := by exact_mod_cast mul_pos ha_pos hp_pr.pos
  have hK_real : (K : ℝ) ≤ (N : ℝ) / (a * p : ℕ) :=
    (le_div_iff₀ hap_pos_r).mpr (by exact_mod_cast Nat.div_mul_le_self N (a * p))
  have hK_gt : (N : ℝ) / (a * p : ℕ) - 1 < (K : ℝ) := by
    have hlt : N < (K + 1) * (a * p) := by
      have h1 : N < K * (a * p) + a * p := Nat.lt_div_mul_add (mul_pos ha_pos hp_pr.pos)
      linarith
    have hlt_r : (N : ℝ) < ((K : ℝ) + 1) * (a * p : ℕ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hap_pos_r).mpr hlt_r
    linarith
  have hp_r_ge16 : (16 : ℝ) ≤ p := ha_r_ge16.le.trans (by exact_mod_cast hap.le)
  have hlog_K_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (K : ℝ) :=
    hlogp_ge.trans (Real.log_le_log (by positivity) hK_ge_p)
  have hlog_K_diff : |Real.log (K : ℝ) - Real.log ((N : ℝ) / (a * p : ℕ))| ≤ 1 := by
    have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 16) (hp_r_ge16.trans hK_ge_p)
      (hp_r_ge16.trans (hK_ge_p.trans hK_real))
    have hd : |(K : ℝ) - (N : ℝ) / (a * p : ℕ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |Real.log (K : ℝ) - Real.log ((N : ℝ) / (a * p : ℕ))|
        ≤ 1 / 16 := h1.trans (div_le_div_of_nonneg_right hd (by norm_num))
      _ ≤ 1 := by norm_num
  have hratio_eq : Real.log ((N : ℝ) / (a * p : ℕ)) / Real.log (p : ℝ) = (1 - u - vp) / vp := by
    rw [Real.log_div hN_pos.ne' hap_pos_r.ne', Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    dsimp [u, vp]
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hlog_ratio_diff :
      |Real.log (Real.log (K : ℝ) / Real.log (p : ℝ)) - Real.log ((1 - u - vp) / vp)| ≤
        4 / Real.log (N : ℝ) := by
    have hK_pos_r : (0 : ℝ) < K := by linarith
    have hlog_Nap_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (a * p : ℕ)) :=
      hlog_K_ge.trans (Real.log_le_log hK_pos_r hK_real)
    rw [← hratio_eq, Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    have halg : (Real.log (Real.log (K : ℝ)) - Real.log (Real.log (p : ℝ))) -
          (Real.log (Real.log ((N : ℝ) / (a * p : ℕ))) - Real.log (Real.log (p : ℝ))) =
        Real.log (Real.log (K : ℝ)) - Real.log (Real.log ((N : ℝ) / (a * p : ℕ))) := by ring
    rw [halg]
    have h2 := abs_log_sub_log_le (by positivity : 0 < (1 / 4) * Real.log (N : ℝ)) hlog_K_ge hlog_Nap_ge
    calc |Real.log (Real.log (K : ℝ)) - Real.log (Real.log ((N : ℝ) / (a * p : ℕ)))|
        ≤ 1 / ((1 / 4) * Real.log (N : ℝ)) :=
          h2.trans (div_le_div_of_nonneg_right hlog_K_diff (by positivity))
      _ = 4 / Real.log (N : ℝ) := by ring
  set S_ioc := ∑ q ∈ (Finset.Ioc p K).filter Nat.Prime, (1 : ℝ) / q
  set R_K := Real.log (Real.log (K : ℝ) / Real.log (p : ℝ))
  set R_vp := Real.log ((1 - u - vp) / vp)
  have htri : |(1 / (p : ℝ) + S_ioc) - R_vp| ≤ |1 / (p : ℝ)| + |S_ioc - R_K| + |R_K - R_vp| := by
    have : (1 / (p : ℝ) + S_ioc) - R_vp = (1 / (p : ℝ) + (S_ioc - R_K)) + (R_K - R_vp) := by ring
    rw [this]
    linarith [abs_add_le (1 / (p : ℝ) + (S_ioc - R_K)) (R_K - R_vp), abs_add_le (1 / (p : ℝ)) (S_ioc - R_K)]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p)] at htri
  calc |(1 / (p : ℝ) + S_ioc) - R_vp|
      ≤ 1 / (p : ℝ) + |S_ioc - R_K| + |R_K - R_vp| := htri
    _ ≤ 4 / Real.log (N : ℝ) + 120 / Real.log (N : ℝ) + 4 / Real.log (N : ℝ) :=
        add_le_add (add_le_add h1p_le (hmK.trans h30_p)) hlog_ratio_diff
    _ ≤ 130 / Real.log (N : ℝ) := by
        rw [show 4 / Real.log (N : ℝ) + 120 / Real.log (N : ℝ) + 4 / Real.log (N : ℝ) =
            128 / Real.log (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le

/-- Quadratic bound `|log (1 + x) - x| ≤ x ^ 2` for `x ≥ 0`. -/
private lemma abs_log_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ (2 : ℕ) := by
  have hub : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    linarith
  have hlb : x - x ^ (2 : ℕ) ≤ Real.log (1 + x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + x)
    have h2 : x - x ^ (2 : ℕ) ≤ 1 - (1 + x)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (by linarith)]
      calc (1 : ℝ) ≤ 1 + x ^ (3 : ℕ) := le_add_of_nonneg_right (pow_nonneg hx 3)
        _ = (1 - (x - x ^ (2 : ℕ))) * (1 + x) := by ring
    exact h2.trans h1
  rw [abs_le]
  exact ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩

/-- Helper 3 for Lemma 14: `M`-slab bound on `|semiprimeChildSum N a - ∫_{u}^{(1-u)/2} phiIntegrand u|`
when `1 / 4 < u < 1 / 3`. -/
private lemma abs_semiprimeChildSum_sub_integral_le {N a M : ℕ} (hN16 : 16 ≤ N) (hM_pos : 0 < M)
    (hlogN_ge200 : (200 : ℝ) ≤ Real.log (N : ℝ)) (hrpow_ge200 : (200 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (ha_lo : (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ))
    (hu3 : Real.log (a : ℝ) / Real.log (N : ℝ) < 1 / 3) :
    |semiprimeChildSum N a - ∫ w in (Real.log (a : ℝ) / Real.log (N : ℝ))..
        ((1 - Real.log (a : ℝ) / Real.log (N : ℝ)) / 2),
          phiIntegrand (Real.log (a : ℝ) / Real.log (N : ℝ)) w| ≤
      20 / (M : ℝ) + (600 * (M : ℝ)) / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hM_r_pos : (0 : ℝ) < M := by positivity
  have ha_r_ge16 : (16 : ℝ) < a := lt_of_le_of_lt (by linarith) ha_lo
  have ha_pos : 0 < a := Nat.cast_pos.mp (by linarith : (0 : ℝ) < a)
  set u : ℝ := Real.log (a : ℝ) / Real.log (N : ℝ)
  have hu_gt : 1 / 4 < u := by
    dsimp [u]; rw [lt_div_iff₀ hlogN_pos]
    have hlog_lt := Real.log_lt_log (by positivity) ha_lo
    rw [Real.log_rpow hN_pos] at hlog_lt; linarith
  let L : ℝ := (1 - u) / 2 - u
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_le : L ≤ 1 / 8 := by dsimp [L]; linarith
  let v : ℕ → ℝ := fun j => u + (j : ℝ) * (L / M)
  let B : ℕ → ℕ := fun j => ⌊(N : ℝ) ^ (v j)⌋₊
  have hv0 : v 0 = u := by simp [v]
  have hvM : v M = (1 - u) / 2 := by
    dsimp [v, L]; have : (M : ℝ) ≠ 0 := hM_r_pos.ne'; field_simp; ring
  have ha_rpow : (a : ℝ) = (N : ℝ) ^ u := by
    dsimp [u]; rw [Real.rpow_def_of_pos hN_pos, mul_div_cancel₀ _ hlogN_pos.ne', Real.exp_log (by positivity)]
  have hB0 : B 0 = a := by
    dsimp [B]; rw [hv0, ← ha_rpow, Nat.floor_natCast]
  have hB_mono : Monotone B := fun i j hij =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hL_pos.le hM_r_pos.le)) u))
  -- Trim `semiprimeChildSum N a` to `Ioc (B 0) (B M)`
  have hQ_trim : semiprimeChildSum N a = ∑ p ∈ (Finset.Ioc (B 0) (B M)).filter Nat.Prime,
      ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q := by
    unfold semiprimeChildSum
    rw [hB0]
    have hBM_le_Na : B M ≤ N / a := by
      have h1 : ((B M : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 - u) / 2) := by
        dsimp [B]; rw [hvM]; exact Nat.floor_le (by positivity)
      have h2 : (a : ℝ) * ((B M : ℕ) : ℝ) ≤ (N : ℝ) := by
        calc (a : ℝ) * ((B M : ℕ) : ℝ) ≤ (N : ℝ) ^ u * (N : ℝ) ^ ((1 - u) / 2) := by
              rw [← ha_rpow]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (N : ℝ) ^ (u + (1 - u) / 2) := (Real.rpow_add hN_pos _ _).symm
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      have h3 : B M * a ≤ N := mul_comm a (B M) ▸ (by exact_mod_cast h2 : a * B M ≤ N)
      exact (Nat.le_div_iff_mul_le ha_pos).mpr h3
    have hsub : (Finset.Ioc a (B M)).filter Nat.Prime ⊆ (Finset.Ioc a (N / a)).filter Nat.Prime :=
      fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
         (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hBM_le_Na⟩,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
    · intro p hp hp_not
      have hp_gt : B M < p := by
        rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpr⟩
        by_contra hle; push Not at hle
        exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpIoc).1, hle⟩, hpr⟩)
      refine Finset.sum_eq_zero fun q hq => ?_
      exfalso
      have hpq : p ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hq_le : q ≤ N / (a * p) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hapqN : a * p * q ≤ N :=
        mul_comm q (a * p) ▸ (Nat.le_div_iff_mul_le (mul_pos ha_pos hp_pos)).mp hq_le
      have hp_gt_r : (N : ℝ) ^ ((1 - u) / 2) < (p : ℝ) := by
        have hfl : (N : ℝ) ^ (v M) < ((B M : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hvM] at hfl
        exact hfl.trans_le (by exact_mod_cast hp_gt)
      have hgt_N : (N : ℝ) < (a * p * q : ℕ) := by
        push_cast
        have hq_r : (p : ℝ) ≤ q := by exact_mod_cast hpq
        calc (N : ℝ) = (N : ℝ) ^ (u + ((1 - u) / 2 + (1 - u) / 2)) := by
              have : u + ((1 - u) / 2 + (1 - u) / 2) = 1 := by ring
              rw [this, Real.rpow_one]
          _ = (N : ℝ) ^ u * ((N : ℝ) ^ ((1 - u) / 2) * (N : ℝ) ^ ((1 - u) / 2)) := by
              rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos]
          _ < (a : ℝ) * ((p : ℝ) * (q : ℝ)) := by
              rw [← ha_rpow]
              exact mul_lt_mul_of_pos_left
                (mul_lt_mul'' hp_gt_r (hp_gt_r.trans_le hq_r) (by positivity) (by positivity))
                (by positivity)
          _ = (a : ℝ) * (p : ℝ) * (q : ℝ) := by ring
      exact (hgt_N.trans_le (by exact_mod_cast hapqN)).false
  -- Decompose both `semiprimeChildSum N a` and `∫_u^{(1-u)/2} phiIntegrand u` into `M` slabs
  let slab : ℕ → Finset ℕ := fun j => (Finset.Ioc (B j) (B (j + 1))).filter Nat.Prime
  have hQ_slabs : semiprimeChildSum N a = ∑ j ∈ Finset.range M,
      ∑ p ∈ slab j, ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q := by
    rw [hQ_trim, Ioc_eq_biUnion_slabs hB_mono M, Finset.filter_biUnion]
    exact Finset.sum_biUnion fun i _ j _ hne => by
      change Disjoint (slab i) (slab j)
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (slabs_disjoint hB_mono i j hne)
  have hint_slabs : (∫ w in u..((1 - u) / 2), phiIntegrand u w) =
      ∑ j ∈ Finset.range M, ∫ w in (v j)..(v (j + 1)), phiIntegrand u w := by
    have hsum : ∑ j ∈ Finset.range M, ∫ w in (v j)..(v (j + 1)), phiIntegrand u w =
        ∫ w in (v 0)..(v M), phiIntegrand u w := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun j hj => ?_
      have hj_le : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
      have hvj_lo : u ≤ v j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL_pos.le hM_r_pos.le))
      have hvj_le : v j ≤ v (j + 1) := by dsimp [v]; push_cast; linarith [div_pos hL_pos hM_r_pos]
      have hvj1_hi : v (j + 1) ≤ (1 - u) / 2 := by
        rw [← hvM]; dsimp [v]; push_cast
        exact add_le_add_right (mul_le_mul_of_nonneg_right hj_le (div_nonneg hL_pos.le hM_r_pos.le)) u
      exact phiIntegrand_intervalIntegrable hu_gt.le hu3.le hvj_lo hvj_le hvj1_hi
    rw [hv0, hvM] at hsum
    exact hsum.symm
  rw [hQ_slabs, hint_slabs, ← Finset.sum_sub_distrib]
  -- Bound each slab `j < M`
  have hslab_err : ∀ j ∈ Finset.range M,
      |(∑ p ∈ slab j, ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
          ∫ w in (v j)..(v (j + 1)), phiIntegrand u w| ≤
        ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ p ∈ slab j, (1 : ℝ) / p) +
          16 / (M : ℝ) ^ (2 : ℕ) + 160 / Real.log (N : ℝ) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hj1_le : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj_lt
    have hvj_lo : u ≤ v j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL_pos.le hM_r_pos.le))
    have hvj_step : v (j + 1) - v j = L / M := by dsimp [v]; push_cast; ring
    have hvj_le : v j ≤ v (j + 1) := by linarith [div_pos hL_pos hM_r_pos]
    have hvj1_hi : v (j + 1) ≤ (1 - u) / 2 := by
      rw [← hvM]; dsimp [v]; push_cast
      exact add_le_add_right (mul_le_mul_of_nonneg_right hj1_le (div_nonneg hL_pos.le hM_r_pos.le)) u
    let g_j : ℝ := Real.log ((1 - u - v j) / (v j))
    have hg_j_bounds : 0 ≤ g_j ∧ g_j ≤ 1 := by
      have hv_pos : 0 < v j := by linarith
      have h1 : 1 ≤ (1 - u - v j) / v j := (one_le_div hv_pos).mpr (by linarith)
      have h2 : (1 - u - v j) / v j ≤ 2 := (div_le_iff₀ hv_pos).mpr (by linarith)
      exact ⟨Real.log_nonneg h1, (Real.log_le_log (by positivity) h2).trans (by linarith [Real.log_two_lt_d9])⟩
    -- 1. Inner sum replacement by `g_j`
    have hstep1 : |(∑ p ∈ slab j, ((1 : ℝ) / p) *
            ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
          g_j * (∑ p ∈ slab j, (1 : ℝ) / p)| ≤
        ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ p ∈ slab j, (1 : ℝ) / p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
      rcases Finset.mem_Ioc.mp hpIoc with ⟨hp_gt_Bj, hp_le_Bj1⟩
      have hap : a < p := by rw [← hB0]; exact (hB_mono (Nat.zero_le j)).trans_lt hp_gt_Bj
      have hp_le_BM : p ≤ B M := hp_le_Bj1.trans (hB_mono hj_lt)
      have hp_hi_fl : p ≤ ⌊(N : ℝ) ^ ((1 - u) / 2)⌋₊ := by dsimp [B] at hp_le_BM; rwa [hvM] at hp_le_BM
      have hpt := abs_inner_prime_sum_sub_log_le hN16 ha_r_ge16 ha_lo hp_pr hap hp_hi_fl
      set vp : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)
      have hvp_gt : v j < vp := by
        dsimp [vp]; rw [lt_div_iff₀ hlogN_pos]
        have hfl : (N : ℝ) ^ (v j) < (p : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp_gt_Bj)
        have h1 := Real.log_lt_log (by positivity) hfl
        rwa [Real.log_rpow hN_pos] at h1
      have hvp_le : vp ≤ v (j + 1) := by
        dsimp [vp]; rw [div_le_iff₀ hlogN_pos]
        have hfl : (p : ℝ) ≤ (N : ℝ) ^ (v (j + 1)) :=
          (by exact_mod_cast hp_le_Bj1 : (p : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) hfl
        rwa [Real.log_rpow hN_pos] at h1
      have hvp_lip : |Real.log ((1 - u - vp) / vp) - g_j| ≤ 1 / (M : ℝ) := by
        have hl := abs_log_ratio_sub_le hu_gt.le hu3.le (hvj_lo.trans hvp_gt.le)
          (hvp_le.trans hvj1_hi) hvj_lo (hvj_le.trans hvj1_hi)
        have hd : |vp - v j| ≤ (1 / 8) / (M : ℝ) := by
          rw [abs_of_nonneg (by linarith)]
          calc vp - v j ≤ v (j + 1) - v j := by linarith
            _ = L / M := hvj_step
            _ ≤ (1 / 8) / M := div_le_div_of_nonneg_right hL_le hM_r_pos.le
        calc |Real.log ((1 - u - vp) / vp) - g_j| ≤ 8 * ((1 / 8) / M) :=
              hl.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
          _ = 1 / (M : ℝ) := by ring
      have htot_p : |(∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) - g_j| ≤
          (1 / (M : ℝ)) + 130 / Real.log (N : ℝ) := by
        calc |(∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) - g_j|
            ≤ |(∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
                  Real.log ((1 - u - vp) / vp)| + |Real.log ((1 - u - vp) / vp) - g_j| := abs_sub_le _ _ _
          _ ≤ 130 / Real.log (N : ℝ) + 1 / (M : ℝ) := add_le_add hpt hvp_lip
          _ = (1 / (M : ℝ)) + 130 / Real.log (N : ℝ) := add_comm _ _
      have heq_mul : ((1 : ℝ) / p) * (∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
          g_j * ((1 : ℝ) / p) = ((1 : ℝ) / p) *
            ((∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) - g_j) := by ring
      rw [heq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p), mul_comm]
      exact mul_le_mul_of_nonneg_right htot_p (by positivity)
    -- 2. Outer prime sum on `slab j` vs `log (v (j + 1) / v j)`
    have hBj_ge2 : ∀ k ≤ M, 2 ≤ B k ∧ |(Real.log (B k : ℝ)) - v k * Real.log (N : ℝ)| ≤ 1 ∧
        (1 / 8) * Real.log (N : ℝ) ≤ Real.log (B k : ℝ) := by
      intro k _
      have hvk_ge : 1 / 4 < v k :=
        lt_of_lt_of_le hu_gt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL_pos.le hM_r_pos.le)))
      have hrpow_k : (200 : ℝ) ≤ (N : ℝ) ^ (v k) :=
        hrpow_ge200.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hvk_ge.le)
      have hBk_gt : (N : ℝ) ^ (v k) - 1 < (B k : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ (v k)); dsimp [B]; linarith
      have hBk_le : (B k : ℝ) ≤ (N : ℝ) ^ (v k) := Nat.floor_le (by positivity)
      have hBk_ge199 : (199 : ℝ) ≤ B k := by linarith
      have hBk2 : 2 ≤ B k := by exact_mod_cast (show (2 : ℝ) ≤ B k by linarith)
      have hdiff : |Real.log (B k : ℝ) - v k * Real.log (N : ℝ)| ≤ 1 := by
        have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 199) hBk_ge199
          ((by norm_num : (199 : ℝ) ≤ 200).trans hrpow_k)
        rw [Real.log_rpow hN_pos] at h1
        have hd : |(B k : ℝ) - (N : ℝ) ^ (v k)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc |Real.log (B k : ℝ) - v k * Real.log (N : ℝ)|
            ≤ 1 / 199 := h1.trans (div_le_div_of_nonneg_right hd (by norm_num))
          _ ≤ 1 := by norm_num
      have hlog_ge : (1 / 8) * Real.log (N : ℝ) ≤ Real.log (B k : ℝ) := by
        have hm := (abs_le.mp hdiff).1
        have hv_mul : (1 / 4) * Real.log (N : ℝ) ≤ v k * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hvk_ge.le hlogN_pos.le
        linarith
      exact ⟨hBk2, hdiff, hlog_ge⟩
    obtain ⟨hBj2, hBj_diff, hBj_log⟩ := hBj_ge2 j hj_lt.le
    obtain ⟨_, hBj1_diff, hBj1_log⟩ := hBj_ge2 (j + 1) hj_lt
    have hstep2 : |g_j * (∑ p ∈ slab j, (1 : ℝ) / p) - g_j * ((v (j + 1) - v j) / v j)| ≤
        160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ) := by
      have hm_slab := abs_sum_Ioc_prime_sub_log_div_le hBj2 (hB_mono (Nat.le_succ j))
      have h30_j : 30 / Real.log (B j : ℝ) ≤ 140 / Real.log (N : ℝ) := by
        -- Wait: `30 / ((1 / 8) * log N) = 240 / log N`, actually `B j ≥ a > N^(1/4)`, so `log (B j) ≥ log a > (1/4) log N`!
        have hBj_ge_a : (a : ℝ) ≤ B j := by rw [← hB0]; exact_mod_cast hB_mono (Nat.zero_le j)
        have hlog_Bj_ge4 : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (B j : ℝ) := by
          have h1 := ((lt_div_iff₀ hlogN_pos).mp hu_gt).le
          exact h1.trans (Real.log_le_log (by positivity) hBj_ge_a)
        calc 30 / Real.log (B j : ℝ) ≤ 30 / ((1 / 4) * Real.log (N : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_Bj_ge4
          _ = 120 / Real.log (N : ℝ) := by ring
          _ ≤ 140 / Real.log (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le
      have hlog_v_diff : |Real.log (Real.log (B (j + 1) : ℝ) / Real.log (B j : ℝ)) -
          Real.log (v (j + 1) / v j)| ≤ 16 / Real.log (N : ℝ) := by
        have hrat : v (j + 1) / v j = (v (j + 1) * Real.log (N : ℝ)) / (v j * Real.log (N : ℝ)) := by
          have : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'; field_simp
        have hvj1_pos : 0 < v (j + 1) := by linarith
        have hvj_pos' : 0 < v j := by linarith
        rw [hrat, Real.log_div (by linarith) (by linarith),
          Real.log_div (mul_pos hvj1_pos hlogN_pos).ne' (mul_pos hvj_pos' hlogN_pos).ne']
        have halg : (Real.log (Real.log (B (j + 1) : ℝ)) - Real.log (Real.log (B j : ℝ))) -
              (Real.log (v (j + 1) * Real.log (N : ℝ)) - Real.log (v j * Real.log (N : ℝ))) =
            (Real.log (Real.log (B (j + 1) : ℝ)) - Real.log (v (j + 1) * Real.log (N : ℝ))) -
              (Real.log (Real.log (B j : ℝ)) - Real.log (v j * Real.log (N : ℝ))) := by ring
        rw [halg]
        have hL1 := abs_log_sub_log_le (by positivity : 0 < (1 / 8) * Real.log (N : ℝ)) hBj1_log
          (mul_le_mul_of_nonneg_right (by linarith : (1 / 8 : ℝ) ≤ v (j + 1)) hlogN_pos.le)
        have hL2 := abs_log_sub_log_le (by positivity : 0 < (1 / 8) * Real.log (N : ℝ)) hBj_log
          (mul_le_mul_of_nonneg_right (by linarith : (1 / 8 : ℝ) ≤ v j) hlogN_pos.le)
        calc |(Real.log (Real.log (B (j + 1) : ℝ)) - Real.log (v (j + 1) * Real.log (N : ℝ))) -
                (Real.log (Real.log (B j : ℝ)) - Real.log (v j * Real.log (N : ℝ)))|
            ≤ 1 / ((1 / 8) * Real.log (N : ℝ)) + 1 / ((1 / 8) * Real.log (N : ℝ)) :=
              (abs_sub _ _).trans (add_le_add
                (hL1.trans (div_le_div_of_nonneg_right hBj1_diff (by positivity)))
                (hL2.trans (div_le_div_of_nonneg_right hBj_diff (by positivity))))
          _ = 16 / Real.log (N : ℝ) := by ring
      -- Compare `log (v (j + 1) / v j)` with `(v (j + 1) - v j) / v j`:
      -- For `x = (v_{j+1} - v_j) / v_j ≥ 0`, `x / (1 + x) ≤ log (1 + x) ≤ x`, so `|log (1 + x) - x| ≤ x ^ 2`!
      have hlog_lin : |Real.log (v (j + 1) / v j) - (v (j + 1) - v j) / v j| ≤
          8 / (M : ℝ) ^ (2 : ℕ) := by
        set x := (v (j + 1) - v j) / v j
        have hvj_pos : 0 < v j := by linarith
        have hx_nn : 0 ≤ x := div_nonneg (sub_nonneg.mpr hvj_le) hvj_pos.le
        have h1x : 1 + x = v (j + 1) / v j := by dsimp [x]; field_simp; ring
        rw [← h1x]
        have hx_le : x ≤ 1 / (2 * (M : ℝ)) := by
          dsimp [x]
          rw [hvj_step, div_le_iff₀ hvj_pos]
          have hvj_ge4 : 1 / 4 ≤ v j := hu_gt.le.trans hvj_lo
          calc L / (M : ℝ) ≤ (1 / 8) / (M : ℝ) := div_le_div_of_nonneg_right hL_le hM_r_pos.le
            _ = (1 / (2 * (M : ℝ))) * (1 / 4) := by ring
            _ ≤ (1 / (2 * (M : ℝ))) * v j := mul_le_mul_of_nonneg_left hvj_ge4 (by positivity)
        calc |Real.log (1 + x) - x| ≤ x ^ (2 : ℕ) := abs_log_one_add_sub_le hx_nn
          _ ≤ (1 / (2 * (M : ℝ))) ^ (2 : ℕ) := pow_le_pow_left₀ hx_nn hx_le 2
          _ = (1 / 4) / (M : ℝ) ^ (2 : ℕ) := by ring
          _ ≤ 8 / (M : ℝ) ^ (2 : ℕ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [← mul_sub, abs_mul, abs_of_nonneg hg_j_bounds.1]
      have hsum_diff : |(∑ p ∈ slab j, (1 : ℝ) / p) - (v (j + 1) - v j) / v j| ≤
          160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ) := by
        calc |(∑ p ∈ slab j, (1 : ℝ) / p) - (v (j + 1) - v j) / v j|
            ≤ |(∑ p ∈ slab j, (1 : ℝ) / p) - Real.log (Real.log (B (j + 1) : ℝ) / Real.log (B j : ℝ))| +
                (|Real.log (Real.log (B (j + 1) : ℝ) / Real.log (B j : ℝ)) - Real.log (v (j + 1) / v j)| +
                  |Real.log (v (j + 1) / v j) - (v (j + 1) - v j) / v j|) := by
              linarith [abs_sub_le (∑ p ∈ slab j, (1 : ℝ) / p)
                (Real.log (Real.log (B (j + 1) : ℝ) / Real.log (B j : ℝ))) ((v (j + 1) - v j) / v j),
                abs_sub_le (Real.log (Real.log (B (j + 1) : ℝ) / Real.log (B j : ℝ)))
                  (Real.log (v (j + 1) / v j)) ((v (j + 1) - v j) / v j)]
          _ ≤ 140 / Real.log (N : ℝ) + (16 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ)) :=
              add_le_add (hm_slab.trans h30_j) (add_le_add hlog_v_diff hlog_lin)
          _ ≤ 160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ) := by
              have : 140 / Real.log (N : ℝ) + 16 / Real.log (N : ℝ) ≤ 160 / Real.log (N : ℝ) := by
                rw [show 140 / Real.log (N : ℝ) + 16 / Real.log (N : ℝ) = 156 / Real.log (N : ℝ) by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le
              linarith
      calc g_j * |(∑ p ∈ slab j, (1 : ℝ) / p) - (v (j + 1) - v j) / v j|
          ≤ 1 * (160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul hg_j_bounds.2 hsum_diff (abs_nonneg _) zero_le_one
        _ = 160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ) := one_mul _
    -- 3. `g_j * ((v (j + 1) - v j) / v j) = (v (j + 1) - v j) * phiIntegrand u (v j)` vs `∫_{v j}^{v (j+1)} phiIntegrand u`
    have hstep3 : |g_j * ((v (j + 1) - v j) / v j) - ∫ w in (v j)..(v (j + 1)), phiIntegrand u w| ≤
        8 / (M : ℝ) ^ (2 : ℕ) := by
      have hid : g_j * ((v (j + 1) - v j) / v j) = ∫ _w in (v j)..(v (j + 1)), phiIntegrand u (v j) := by
        simp [phiIntegrand, g_j]; ring
      rw [hid, ← intervalIntegral.integral_sub intervalIntegrable_const
        (phiIntegrand_intervalIntegrable hu_gt.le hu3.le hvj_lo hvj_le hvj1_hi)]
      have hub_int : |∫ w in (v j)..(v (j + 1)), (phiIntegrand u (v j) - phiIntegrand u w)| ≤
          ∫ _w in (v j)..(v (j + 1)), (48 * (v (j + 1) - v j)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hvj_le).trans ?_
        refine intervalIntegral.integral_mono_on hvj_le
          ((intervalIntegrable_const.sub (phiIntegrand_intervalIntegrable hu_gt.le hu3.le hvj_lo hvj_le hvj1_hi)).abs)
          intervalIntegrable_const fun w hw => ?_
        calc |phiIntegrand u (v j) - phiIntegrand u w|
            ≤ 48 * |v j - w| := abs_phiIntegrand_sub_le hu_gt.le hu3.le hvj_lo (hvj_le.trans hvj1_hi)
                (hvj_lo.trans hw.1) (hw.2.trans hvj1_hi)
          _ ≤ 48 * (v (j + 1) - v j) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw.1)]
              exact mul_le_mul_of_nonneg_left (by linarith [hw.2]) (by norm_num)
      calc |∫ w in (v j)..(v (j + 1)), (phiIntegrand u (v j) - phiIntegrand u w)|
          ≤ (v (j + 1) - v j) * (48 * (v (j + 1) - v j)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul] at hub_int; exact hub_int
        _ = 48 * (L / (M : ℝ)) ^ (2 : ℕ) := by rw [hvj_step]; ring
        _ ≤ 48 * ((1 / 8) / (M : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right hL_le hM_r_pos.le) 2) (by norm_num)
        _ = (3 / 4) / (M : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ 8 / (M : ℝ) ^ (2 : ℕ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    -- Triangle inequality combining steps 1, 2, 3
    set S1 := ∑ p ∈ slab j, ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q
    set S2 := g_j * (∑ p ∈ slab j, (1 : ℝ) / p)
    set S3 := g_j * ((v (j + 1) - v j) / v j)
    set S4 := ∫ w in (v j)..(v (j + 1)), phiIntegrand u w
    calc |S1 - S4| ≤ |S1 - S2| + (|S2 - S3| + |S3 - S4|) := by
          linarith [abs_sub_le S1 S2 S4, abs_sub_le S2 S3 S4]
      _ ≤ ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ p ∈ slab j, (1 : ℝ) / p) +
            ((160 / Real.log (N : ℝ) + 8 / (M : ℝ) ^ (2 : ℕ)) + 8 / (M : ℝ) ^ (2 : ℕ)) :=
          add_le_add hstep1 (add_le_add hstep2 hstep3)
      _ = ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ p ∈ slab j, (1 : ℝ) / p) +
            16 / (M : ℝ) ^ (2 : ℕ) + 160 / Real.log (N : ℝ) := by ring
  -- Sum `hslab_err` over `j ∈ range M`, using `∑_{j < M} ∑_{p ∈ slab j} 1/p ≤ 3`
  have houter_mass_le3 : ∑ j ∈ Finset.range M, ∑ p ∈ slab j, (1 : ℝ) / p ≤ 3 := by
    have hunion_sum : ∑ j ∈ Finset.range M, ∑ p ∈ slab j, (1 : ℝ) / p =
        ∑ p ∈ (Finset.Ioc (B 0) (B M)).filter Nat.Prime, (1 : ℝ) / p := by
      rw [← Finset.sum_biUnion]
      · rw [← Finset.filter_biUnion, ← Ioc_eq_biUnion_slabs hB_mono M]
      · intro i _ j _ hne
        change Disjoint (slab i) (slab j)
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (slabs_disjoint hB_mono i j hne)
    rw [hunion_sum, hB0]
    have ha_ge2 : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
    have ha_le_BM : a ≤ B M := by rw [← hB0]; exact hB_mono (Nat.zero_le M)
    have hm := abs_sum_Ioc_prime_sub_log_div_le ha_ge2 ha_le_BM
    have hBM_le_N : (B M : ℝ) ≤ N := by
      calc (B M : ℝ) ≤ (N : ℝ) ^ (v M) := Nat.floor_le (by positivity)
        _ ≤ (N : ℝ) ^ (1 : ℝ) := by rw [hvM]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    have hlog_rat_le : Real.log (Real.log (B M : ℝ) / Real.log (a : ℝ)) ≤ Real.log 4 := by
      have hloga_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (a : ℝ) := ((lt_div_iff₀ hlogN_pos).mp hu_gt).le
      have hlogBM_le : Real.log (B M : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < B M)) hBM_le_N
      apply Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 2 ≤ B M by omega))) (by linarith))
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have h30_le1 : 30 / Real.log (a : ℝ) ≤ 1 := by
      have hloga_ge : (1 / 4) * Real.log (N : ℝ) ≤ Real.log (a : ℝ) := ((lt_div_iff₀ hlogN_pos).mp hu_gt).le
      rw [div_le_one (by linarith)]
      linarith
    linarith [(abs_le.mp hm).2]
  calc |∑ j ∈ Finset.range M,
          ((∑ p ∈ slab j, ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
            ∫ w in (v j)..(v (j + 1)), phiIntegrand u w)|
      ≤ ∑ j ∈ Finset.range M,
          |(∑ p ∈ slab j, ((1 : ℝ) / p) * ∑ q ∈ (Finset.Icc p (N / (a * p))).filter Nat.Prime, (1 : ℝ) / q) -
            ∫ w in (v j)..(v (j + 1)), phiIntegrand u w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range M,
          (((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ p ∈ slab j, (1 : ℝ) / p) +
            16 / (M : ℝ) ^ (2 : ℕ) + 160 / Real.log (N : ℝ)) := Finset.sum_le_sum hslab_err
    _ = ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ j ∈ Finset.range M, ∑ p ∈ slab j, (1 : ℝ) / p) +
          (M : ℝ) * (16 / (M : ℝ) ^ (2 : ℕ)) + (M : ℝ) * (160 / Real.log (N : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * 3 + 16 / (M : ℝ) + (160 * (M : ℝ)) / Real.log (N : ℝ) := by
        have h1 : ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * (∑ j ∈ Finset.range M, ∑ p ∈ slab j, (1 : ℝ) / p) ≤
            ((1 / (M : ℝ)) + 130 / Real.log (N : ℝ)) * 3 :=
          mul_le_mul_of_nonneg_left houter_mass_le3 (by positivity)
        have h2 : (M : ℝ) * (16 / (M : ℝ) ^ (2 : ℕ)) = 16 / (M : ℝ) := by
          have : (M : ℝ) ≠ 0 := hM_r_pos.ne'; field_simp
        rw [h2, show (M : ℝ) * (160 / Real.log (N : ℝ)) = (160 * (M : ℝ)) / Real.log (N : ℝ) by ring]
        linarith
    _ = 19 / (M : ℝ) + (390 + 160 * (M : ℝ)) / Real.log (N : ℝ) := by ring
    _ ≤ 20 / (M : ℝ) + (600 * (M : ℝ)) / Real.log (N : ℝ) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
        exact add_le_add (div_le_div_of_nonneg_right (by norm_num) hM_r_pos.le)
          (div_le_div_of_nonneg_right (by linarith) hlogN_pos.le)

/-- **Lemma 14 (Uniform Prime–Semiprime Asymptotics)**:
for every `ε > 0`, there exists `N₀ ≥ 16` such that for all `N ≥ N₀` and all integers `a` with
`(N : ℝ) ^ (1 / 4 : ℝ) < a` and `a * a ≤ N`,
`|(primeChildSum N a + semiprimeChildSum N a) - Phi (log a / log N)| ≤ ε`. -/
theorem exists_uniform_P_add_Q_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ a : ℕ,
      (N : ℝ) ^ (1 / 4 : ℝ) < (a : ℝ) → a * a ≤ N →
        |(primeChildSum N a + semiprimeChildSum N a) - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))| ≤ ε := by
  let M : ℕ := ⌈100 / ε⌉₊ + 1
  have hM_pos : 0 < M := by positivity
  have hM_r_pos : (0 : ℝ) < M := by positivity
  have h20_div_M : (20 : ℝ) / M ≤ ε / 4 := by
    have hgt : 100 / ε < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (100 / ε)]
    rw [div_le_iff₀ hM_r_pos]
    have : (25 : ℝ) = (ε / 4) * (100 / ε) := by field_simp; ring
    nlinarith
  let B_thresh : ℝ := max 200 (4000 * (M : ℝ) / ε)
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) B_thresh).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    B_thresh).exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 16, le_max_right _ _, ?_⟩
  intro N hN a ha_lo ha_sq
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_ge : B_thresh ≤ Real.log (N : ℝ) :=
    hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hrpow_ge : B_thresh ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hB200 : (200 : ℝ) ≤ B_thresh := le_max_left _ _
  have hBM : 4000 * (M : ℝ) / ε ≤ B_thresh := le_max_right _ _
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have ha_r_ge16 : (16 : ℝ) < a := lt_of_le_of_lt (by linarith) ha_lo
  have ha_pos : 0 < a := Nat.cast_pos.mp (by linarith : (0 : ℝ) < a)
  set u : ℝ := Real.log (a : ℝ) / Real.log (N : ℝ)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  have h4000_logN : 4000 * (M : ℝ) / Real.log (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlogN_pos]
    have := (div_le_iff₀ hε).mp (hBM.trans hlogN_ge)
    linarith
  have hP_err : |primeChildSum N a - Real.log ((1 - u) / u)| ≤ ε / 4 := by
    calc |primeChildSum N a - Real.log ((1 - u) / u)| ≤ 124 / Real.log (N : ℝ) :=
          abs_primeChildSum_sub_log_le hN16 ha_r_ge16 ha_lo ha_sq
      _ ≤ (1000 * (M : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
      _ = (1 / 4) * (4000 * (M : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ ε / 4 := by linarith
  have hQ_err : |semiprimeChildSum N a - phiInt u| ≤ 3 * ε / 4 := by
    by_cases hu3 : 1 / 3 ≤ u
    · have hp0 : phiInt u = 0 := by
        rcases eq_or_lt_of_le hu3 with h_eq | hgt
        · rw [← h_eq]; exact phiInt_one_third
        · have hnot : ¬ u ≤ 1 / 3 := not_le.mpr hgt
          simp only [phiInt, hnot, ↓reduceIte]
      have hQ0 : semiprimeChildSum N a = 0 := by
        unfold semiprimeChildSum
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
        exfalso
        have hap : a < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hpq : p ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hq_le : q ≤ N / (a * p) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
        have hapqN : a * p * q ≤ N :=
          mul_comm q (a * p) ▸ (Nat.le_div_iff_mul_le (mul_pos ha_pos hp_pos)).mp hq_le
        have ha3_ge : (N : ℝ) ≤ (a : ℝ) ^ (3 : ℕ) := by
          have hlog3 : Real.log (N : ℝ) ≤ 3 * Real.log (a : ℝ) := by
            dsimp [u] at hu3; have := (le_div_iff₀ hlogN_pos).mp hu3; linarith
          have hexp := Real.exp_le_exp.mpr hlog3
          rwa [Real.exp_log hN_pos, show (3 : ℝ) * Real.log (a : ℝ) = Real.log ((a : ℝ) ^ (3 : ℕ)) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)] at hexp
        have ha3_lt : (a : ℝ) ^ (3 : ℕ) < (a * p * q : ℕ) := by
          push_cast
          have hp_r : (a : ℝ) < p := by exact_mod_cast hap
          have hq_r : (p : ℝ) ≤ q := by exact_mod_cast hpq
          have hpq_gt : (a : ℝ) * (a : ℝ) < (p : ℝ) * (q : ℝ) :=
            mul_lt_mul'' hp_r (hp_r.trans_le hq_r) (by positivity) (by positivity)
          calc (a : ℝ) ^ (3 : ℕ) = (a : ℝ) * ((a : ℝ) * (a : ℝ)) := by ring
            _ < (a : ℝ) * ((p : ℝ) * (q : ℝ)) := mul_lt_mul_of_pos_left hpq_gt (by positivity)
            _ = (a : ℝ) * (p : ℝ) * (q : ℝ) := by ring
        have : (N : ℝ) < (N : ℝ) :=
          lt_of_le_of_lt ha3_ge ha3_lt |>.trans_le (by exact_mod_cast hapqN)
        exact this.false
      rw [hQ0, hp0, sub_self, abs_zero]
      positivity
    · push Not at hu3
      have hle3 : u ≤ 1 / 3 := hu3.le
      have hp_eq : phiInt u = ∫ w in u..((1 - u) / 2), phiIntegrand u w := by
        simp only [phiInt, hle3, ↓reduceIte]
      rw [hp_eq]
      have h600_logN : (600 * (M : ℝ)) / Real.log (N : ℝ) ≤ ε / 2 := by
        calc (600 * (M : ℝ)) / Real.log (N : ℝ) ≤ (2000 * (M : ℝ)) / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
          _ = (1 / 2) * (4000 * (M : ℝ) / Real.log (N : ℝ)) := by ring
          _ ≤ ε / 2 := by linarith
      exact (abs_semiprimeChildSum_sub_integral_le hN16 hM_pos (hB200.trans hlogN_ge) (hB200.trans hrpow_ge) ha_lo hu3).trans
        (by linarith)
  calc |(primeChildSum N a + semiprimeChildSum N a) - Phi u|
      = |(primeChildSum N a - Real.log ((1 - u) / u)) + (semiprimeChildSum N a - phiInt u)| := by
        unfold Phi; ring_nf
    _ ≤ |primeChildSum N a - Real.log ((1 - u) / u)| + |semiprimeChildSum N a - phiInt u| := abs_add_le _ _
    _ ≤ ε / 4 + 3 * ε / 4 := add_le_add hP_err hQ_err
    _ = ε := by ring

/-- **Lemma 13 (Harmonic Riemann Sums for `1 - Phi`)**:
for every `ε > 0`, there exists `N₀ ≥ 16` such that for all `N ≥ N₀` and all integers `K` with
`(N : ℝ) ^ (1 / 4 : ℝ) ≤ K` and `K ≤ ⌊Real.sqrt N⌋₊`,
`|(1 / log N) * (∑ a ∈ Ioc K ⌊√N⌋₊, (1 - Phi (log a / log N)) / a) - ∫_{log K / log N}^{1/2} (1 - Phi u) du| ≤ ε`. -/
theorem exists_harmonic_Phi_riemann_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ K : ℕ,
      (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → K ≤ ⌊Real.sqrt (N : ℝ)⌋₊ →
        |(1 / Real.log (N : ℝ)) *
            (∑ a ∈ Finset.Ioc K ⌊Real.sqrt (N : ℝ)⌋₊,
              (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
          ∫ u in (Real.log (K : ℝ) / Real.log (N : ℝ))..(1 / 2 : ℝ), (1 - Phi u)| ≤ ε := by
  let M : ℕ := max 10 (⌈100 / ε⌉₊ + 1)
  have hM10 : 10 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  have hM_r_pos : (0 : ℝ) < M := by positivity
  have h40_div_M : (40 : ℝ) / M ≤ ε / 2 := by
    have hgt : 100 / ε < (M : ℝ) := by
      have hle : (⌈100 / ε⌉₊ + 1 : ℕ) ≤ M := le_max_right _ _
      have hlt : 100 / ε < ((⌈100 / ε⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil (100 / ε)]
      exact hlt.trans_le (by exact_mod_cast hle)
    rw [div_le_iff₀ hM_r_pos]
    have : (50 : ℝ) = (ε / 2) * (100 / ε) := by field_simp; ring
    nlinarith
  let B_thresh : ℝ := max 200 (1000 * (M : ℝ) / ε)
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) B_thresh).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    B_thresh).exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 16, le_max_right _ _, ?_⟩
  intro N hN K hK_lo hK_hi
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_ge : B_thresh ≤ Real.log (N : ℝ) :=
    hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hrpow_ge : B_thresh ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hB200 : (200 : ℝ) ≤ B_thresh := le_max_left _ _
  have hBM : 1000 * (M : ℝ) / ε ≤ B_thresh := le_max_right _ _
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set κ : ℝ := Real.log (K : ℝ) / Real.log (N : ℝ)
  have hκ_lo : 1 / 4 ≤ κ := by
    dsimp [κ]; rw [le_div_iff₀ hlogN_pos]
    have h1 := Real.log_le_log (by positivity) hK_lo
    rw [Real.log_rpow hN_pos] at h1; linarith
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (by exact_mod_cast hK_hi : (K : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hκ_hi : κ ≤ 1 / 2 := by
    dsimp [κ]; rw [div_le_iff₀ hlogN_pos]
    have h1 := Real.log_le_log (by linarith) hK_le_sqrt
    rw [Real.log_sqrt hN_pos.le] at h1; linarith
  -- Partition `[κ, 1 / 2]` into `M` equal slabs `w j = κ + j * ((1 / 2 - κ) / M)`
  let D : ℝ := 1 / 2 - κ
  have hD_nn : 0 ≤ D := sub_nonneg.mpr hκ_hi
  have hD_le : D ≤ 1 / 4 := by dsimp [D]; linarith
  let w : ℕ → ℝ := fun j => κ + (j : ℝ) * (D / M)
  let A : ℕ → ℕ := fun j => ⌊(N : ℝ) ^ (w j)⌋₊
  have hw0 : w 0 = κ := by simp [w]
  have hwM : w M = 1 / 2 := by
    dsimp [w, D]; have : (M : ℝ) ≠ 0 := hM_r_pos.ne'; field_simp; ring
  have hK_rpow : (K : ℝ) = (N : ℝ) ^ κ := by
    dsimp [κ]; rw [Real.rpow_def_of_pos hN_pos, mul_div_cancel₀ _ hlogN_pos.ne', Real.exp_log (by linarith)]
  have hA0 : A 0 = K := by dsimp [A]; rw [hw0, ← hK_rpow, Nat.floor_natCast]
  have hAM : A M = ⌊Real.sqrt (N : ℝ)⌋₊ := by
    dsimp [A]; rw [hwM, Real.sqrt_eq_rpow]
  have hA_mono : Monotone A := fun i j hij =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hD_nn hM_r_pos.le)) κ))
  have hsum_slabs : ∑ a ∈ Finset.Ioc K ⌊Real.sqrt (N : ℝ)⌋₊,
        (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ) =
      ∑ j ∈ Finset.range M, ∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
        (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ) := by
    rw [← hA0, ← hAM, Ioc_eq_biUnion_slabs hA_mono M]
    exact Finset.sum_biUnion fun i _ j _ hne => slabs_disjoint hA_mono i j hne
  have hint_slabs : (∫ u in κ..(1 / 2 : ℝ), (1 - Phi u)) =
      ∑ j ∈ Finset.range M, ∫ u in (w j)..(w (j + 1)), (1 - Phi u) := by
    rw [← hw0, ← hwM]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun j hj => ?_
    apply ContinuousOn.intervalIntegrable
    have hj1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    have hw_le : w j ≤ w (j + 1) := by dsimp [w]; push_cast; linarith [div_nonneg hD_nn hM_r_pos.le]
    rw [Set.uIcc_of_le hw_le]
    refine (continuousOn_const.sub continuousOn_Phi).mono ?_
    refine Set.Icc_subset_Icc
      (hκ_lo.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD_nn hM_r_pos.le)))) ?_
    rw [← hwM]; dsimp [w]; push_cast
    exact add_le_add_right (mul_le_mul_of_nonneg_right hj1 (div_nonneg hD_nn hM_r_pos.le)) κ
  rw [hsum_slabs, Finset.mul_sum, hint_slabs, ← Finset.sum_sub_distrib]
  -- Bound each slab `j < M`
  have hslab : ∀ j ∈ Finset.range M,
      |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
            (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
          ∫ u in (w j)..(w (j + 1)), (1 - Phi u)| ≤
        40 / (M : ℝ) ^ (2 : ℕ) + 20 / Real.log (N : ℝ) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hj1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj_lt
    have hwj_lo : 1 / 4 ≤ w j :=
      hκ_lo.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD_nn hM_r_pos.le)))
    have hwj_step : w (j + 1) - w j = D / M := by dsimp [w]; push_cast; ring
    have hwj_le : w j ≤ w (j + 1) := by linarith [div_nonneg hD_nn hM_r_pos.le]
    have hwj1_hi : w (j + 1) ≤ 1 / 2 := by
      rw [← hwM]; dsimp [w]; push_cast
      exact add_le_add_right (mul_le_mul_of_nonneg_right hj1 (div_nonneg hD_nn hM_r_pos.le)) κ
    have hwj_mem : w j ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hwj_lo, hwj_le.trans hwj1_hi⟩
    let f_j : ℝ := 1 - Phi (w j)
    have hfj_abs : |f_j| ≤ 4 := by
      obtain ⟨h0, h4⟩ := Phi_bounds_on_Icc hwj_mem
      dsimp [f_j]; rw [abs_le]; constructor <;> linarith
    -- 1. Replace `1 - Phi (log a / log N)` by `f_j`
    have hAj_log : ∀ k ≤ M, 1 ≤ A k ∧ |Real.log (A k : ℝ) - w k * Real.log (N : ℝ)| ≤ 1 := by
      intro k _
      have hwk_ge : 1 / 4 ≤ w k :=
        hκ_lo.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD_nn hM_r_pos.le)))
      have hrpow_k : (200 : ℝ) ≤ (N : ℝ) ^ (w k) :=
        (hB200.trans hrpow_ge).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hwk_ge)
      have hAk_gt : (N : ℝ) ^ (w k) - 1 < (A k : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ (w k)); dsimp [A]; linarith
      have hAk_le : (A k : ℝ) ≤ (N : ℝ) ^ (w k) := Nat.floor_le (by positivity)
      have hAk_ge199 : (199 : ℝ) ≤ A k := by linarith
      have hAk1 : 1 ≤ A k := by exact_mod_cast (show (1 : ℝ) ≤ A k by linarith)
      have hdiff : |Real.log (A k : ℝ) - w k * Real.log (N : ℝ)| ≤ 1 := by
        have h1 := abs_log_sub_log_le (by norm_num : (0 : ℝ) < 199) hAk_ge199
          ((by norm_num : (199 : ℝ) ≤ 200).trans hrpow_k)
        rw [Real.log_rpow hN_pos] at h1
        have hd : |(A k : ℝ) - (N : ℝ) ^ (w k)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc |Real.log (A k : ℝ) - w k * Real.log (N : ℝ)|
            ≤ 1 / 199 := h1.trans (div_le_div_of_nonneg_right hd (by norm_num))
          _ ≤ 1 := by norm_num
      exact ⟨hAk1, hdiff⟩
    obtain ⟨hAj1, hAj_diff⟩ := hAj_log j hj_lt.le
    obtain ⟨_, hAj1_diff⟩ := hAj_log (j + 1) hj_lt
    have harm_j := abs_sum_Ioc_one_div_sub_log_le hAj1 (hA_mono (Nat.le_succ j))
    have hsum_inv_diff : |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) -
        (w (j + 1) - w j)| ≤ 4 / Real.log (N : ℝ) := by
      have h1 : |(∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) -
          (w (j + 1) - w j) * Real.log (N : ℝ)| ≤ 4 := by
        have h1_Aj : 1 / (A j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hAj1) (by positivity)
        have halg : (Real.log (A (j + 1) : ℝ) - Real.log (A j : ℝ)) - (w (j + 1) - w j) * Real.log (N : ℝ) =
            (Real.log (A (j + 1) : ℝ) - w (j + 1) * Real.log (N : ℝ)) -
              (Real.log (A j : ℝ) - w j * Real.log (N : ℝ)) := by ring
        calc |(∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) - (w (j + 1) - w j) * Real.log (N : ℝ)|
            ≤ |(∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) -
                  (Real.log (A (j + 1) : ℝ) - Real.log (A j : ℝ))| +
                |(Real.log (A (j + 1) : ℝ) - Real.log (A j : ℝ)) - (w (j + 1) - w j) * Real.log (N : ℝ)| :=
              abs_sub_le _ _ _
          _ ≤ 1 + (1 + 1) := by
              refine add_le_add (harm_j.trans h1_Aj) ?_
              rw [halg]
              exact (abs_sub _ _).trans (add_le_add hAj1_diff hAj_diff)
          _ ≤ 4 := by norm_num
      have hid : (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) - (w (j + 1) - w j) =
          ((∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) - (w (j + 1) - w j) * Real.log (N : ℝ)) /
            Real.log (N : ℝ) := by
        have : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'; field_simp
      rw [hid, abs_div, abs_of_pos hlogN_pos]
      exact div_le_div_of_nonneg_right h1 hlogN_pos.le
    have hsum_inv_ub : (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) ≤
        (w (j + 1) - w j) + 4 / Real.log (N : ℝ) := by
      linarith [(abs_le.mp hsum_inv_diff).2]
    have hstep1 : |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
            (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
          f_j * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a)| ≤
        20 / (M : ℝ) ^ (2 : ℕ) + 4 / Real.log (N : ℝ) := by
      have hlhs_eq : (1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
            (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
          f_j * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) =
          (1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
            ((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a) := by
        rw [← mul_assoc, mul_comm f_j, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hlhs_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log (N : ℝ))]
      have hpt : ∀ a ∈ Finset.Ioc (A j) (A (j + 1)),
          |((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a)| ≤
            (10 / (M : ℝ)) * ((1 : ℝ) / a) := by
        intro a haIoc
        rcases Finset.mem_Ioc.mp haIoc with ⟨ha_gt, ha_le⟩
        set ua := Real.log (a : ℝ) / Real.log (N : ℝ)
        have hua_gt : w j < ua := by
          dsimp [ua]; rw [lt_div_iff₀ hlogN_pos]
          have hfl : (N : ℝ) ^ (w j) < (a : ℝ) :=
            (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ha_gt)
          have h1 := Real.log_lt_log (by positivity) hfl
          rwa [Real.log_rpow hN_pos] at h1
        have hua_le : ua ≤ w (j + 1) := by
          dsimp [ua]; rw [div_le_iff₀ hlogN_pos]
          have hfl : (a : ℝ) ≤ (N : ℝ) ^ (w (j + 1)) :=
            (by exact_mod_cast ha_le : (a : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
          have h1 := Real.log_le_log (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ha_gt)) hfl
          rwa [Real.log_rpow hN_pos] at h1
        have hua_mem : ua ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hwj_lo.trans hua_gt.le, hua_le.trans hwj1_hi⟩
        have hlip := abs_Phi_sub_le hua_mem hwj_mem
        have hd : |ua - w j| ≤ (1 / 4) / (M : ℝ) := by
          rw [abs_of_nonneg (by linarith)]
          calc ua - w j ≤ w (j + 1) - w j := by linarith
            _ = D / M := hwj_step
            _ ≤ (1 / 4) / M := div_le_div_of_nonneg_right hD_le hM_r_pos.le
        have hdiff_le : |(1 - Phi ua) - f_j| ≤ 10 / (M : ℝ) := by
          dsimp [f_j]
          rw [show (1 - Phi ua) - (1 - Phi (w j)) = -(Phi ua - Phi (w j)) by ring, abs_neg]
          calc |Phi ua - Phi (w j)| ≤ 38 * ((1 / 4) / M) :=
                hlip.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
            _ ≤ 10 / (M : ℝ) := by
                rw [show 38 * ((1 / 4) / (M : ℝ)) = (19 / 2) / (M : ℝ) by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hM_r_pos.le
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / a)]
        exact mul_le_mul_of_nonneg_right hdiff_le (by positivity)
      have h10M_le1 : 10 / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_r_pos]
        exact_mod_cast hM10
      have hsum_pt : |∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
            ((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a)| ≤
          (10 / (M : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a := by
        calc |∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
              ((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a)|
            ≤ ∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
                |((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (10 / (M : ℝ)) * ((1 : ℝ) / a) :=
              Finset.sum_le_sum hpt
          _ = (10 / (M : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a :=
              (Finset.mul_sum _ _ _).symm
      calc (1 / Real.log (N : ℝ)) * |∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
              ((1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) - f_j) * ((1 : ℝ) / a)|
          ≤ (1 / Real.log (N : ℝ)) * ((10 / (M : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) :=
            mul_le_mul_of_nonneg_left hsum_pt (by positivity)
        _ = (10 / (M : ℝ)) * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) := by ring
        _ ≤ (10 / (M : ℝ)) * ((w (j + 1) - w j) + 4 / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_inv_ub (by positivity)
        _ = (10 * D) / (M : ℝ) ^ (2 : ℕ) + (10 / (M : ℝ)) * (4 / Real.log (N : ℝ)) := by
            rw [hwj_step]; ring
        _ ≤ 20 / (M : ℝ) ^ (2 : ℕ) + 4 / Real.log (N : ℝ) := by
            refine add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) ?_
            calc (10 / (M : ℝ)) * (4 / Real.log (N : ℝ)) ≤ 1 * (4 / Real.log (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right h10M_le1 (by positivity)
              _ = 4 / Real.log (N : ℝ) := one_mul _
    -- 2. Replace `(1 / log N) * ∑ 1 / a` by `w (j + 1) - w j`
    have hstep2 : |f_j * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) -
          f_j * (w (j + 1) - w j)| ≤ 16 / Real.log (N : ℝ) := by
      rw [← mul_sub, abs_mul]
      calc |f_j| * |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a) - (w (j + 1) - w j)|
          ≤ 4 * (4 / Real.log (N : ℝ)) :=
            mul_le_mul hfj_abs hsum_inv_diff (abs_nonneg _) (by norm_num)
        _ = 16 / Real.log (N : ℝ) := by ring
    -- 3. Replace `f_j * (w (j + 1) - w j)` by `∫_{w j}^{w (j + 1)} (1 - Phi u) du`
    have hstep3 : |f_j * (w (j + 1) - w j) - ∫ u in (w j)..(w (j + 1)), (1 - Phi u)| ≤
        20 / (M : ℝ) ^ (2 : ℕ) := by
      have hint_one_sub : IntervalIntegrable (fun u => 1 - Phi u) MeasureTheory.volume (w j) (w (j + 1)) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hwj_le]
        exact (continuousOn_const.sub continuousOn_Phi).mono (Set.Icc_subset_Icc hwj_lo hwj1_hi)
      have hconst_int : f_j * (w (j + 1) - w j) = ∫ _u in (w j)..(w (j + 1)), f_j := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const hint_one_sub]
      have hub_int : |∫ u in (w j)..(w (j + 1)), (f_j - (1 - Phi u))| ≤
          ∫ _u in (w j)..(w (j + 1)), (38 * (w (j + 1) - w j)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hwj_le).trans ?_
        refine intervalIntegral.integral_mono_on hwj_le
          ((intervalIntegrable_const.sub hint_one_sub).abs)
          intervalIntegrable_const fun u hu => ?_
        have hu_mem : u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hwj_lo.trans hu.1, hu.2.trans hwj1_hi⟩
        dsimp [f_j]
        rw [show (1 - Phi (w j)) - (1 - Phi u) = Phi u - Phi (w j) by ring]
        calc |Phi u - Phi (w j)| ≤ 38 * |u - w j| := abs_Phi_sub_le hu_mem hwj_mem
          _ ≤ 38 * (w (j + 1) - w j) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
              exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by norm_num)
      calc |∫ u in (w j)..(w (j + 1)), (f_j - (1 - Phi u))|
          ≤ (w (j + 1) - w j) * (38 * (w (j + 1) - w j)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul] at hub_int; exact hub_int
        _ = 38 * (D / (M : ℝ)) ^ (2 : ℕ) := by rw [hwj_step]; ring
        _ ≤ 38 * ((1 / 4) / (M : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right hD_le hM_r_pos.le) 2) (by norm_num)
        _ = (19 / 8) / (M : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ 20 / (M : ℝ) ^ (2 : ℕ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    set T1 := (1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
      (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)
    set T2 := f_j * ((1 / Real.log (N : ℝ)) * ∑ a ∈ Finset.Ioc (A j) (A (j + 1)), (1 : ℝ) / a)
    set T3 := f_j * (w (j + 1) - w j)
    set T4 := ∫ u in (w j)..(w (j + 1)), (1 - Phi u)
    calc |T1 - T4| ≤ |T1 - T2| + (|T2 - T3| + |T3 - T4|) := by
          linarith [abs_sub_le T1 T2 T4, abs_sub_le T2 T3 T4]
      _ ≤ (20 / (M : ℝ) ^ (2 : ℕ) + 4 / Real.log (N : ℝ)) +
            (16 / Real.log (N : ℝ) + 20 / (M : ℝ) ^ (2 : ℕ)) :=
          add_le_add hstep1 (add_le_add hstep2 hstep3)
      _ = 40 / (M : ℝ) ^ (2 : ℕ) + 20 / Real.log (N : ℝ) := by ring
  -- Sum `hslab` over `j ∈ range M`
  have h20M_logN : (20 * (M : ℝ)) / Real.log (N : ℝ) ≤ ε / 2 := by
    have h1000 : 1000 * (M : ℝ) / Real.log (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hlogN_pos]
      have := (div_le_iff₀ hε).mp (hBM.trans hlogN_ge)
      linarith
    calc (20 * (M : ℝ)) / Real.log (N : ℝ) ≤ (500 * (M : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
      _ = (1 / 2) * (1000 * (M : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ ε / 2 := by linarith
  calc |∑ j ∈ Finset.range M,
          ((1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
              (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
            ∫ u in (w j)..(w (j + 1)), (1 - Phi u))|
      ≤ ∑ j ∈ Finset.range M,
          |(1 / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc (A j) (A (j + 1)),
              (1 - Phi (Real.log (a : ℝ) / Real.log (N : ℝ))) / (a : ℝ)) -
            ∫ u in (w j)..(w (j + 1)), (1 - Phi u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range M, (40 / (M : ℝ) ^ (2 : ℕ) + 20 / Real.log (N : ℝ)) :=
        Finset.sum_le_sum hslab
    _ = (M : ℝ) * (40 / (M : ℝ) ^ (2 : ℕ)) + (M : ℝ) * (20 / Real.log (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    _ = 40 / (M : ℝ) + (20 * (M : ℝ)) / Real.log (N : ℝ) := by
        have : (M : ℝ) ≠ 0 := hM_r_pos.ne'
        have h1 : (M : ℝ) * (40 / (M : ℝ) ^ (2 : ℕ)) = 40 / (M : ℝ) := by field_simp
        rw [h1, show (M : ℝ) * (20 / Real.log (N : ℝ)) = (20 * (M : ℝ)) / Real.log (N : ℝ) by ring]
    _ ≤ ε / 2 + ε / 2 := add_le_add h40_div_M h20M_logN
    _ = ε := by ring

end JSP000711
