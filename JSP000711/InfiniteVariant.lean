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
# Infinite-Set Variant for JSP-000711 (`[Al66]` & `[ESS68]`)

Proves `erdos_858_infinite` (matching `Erdos858.erdos_858.variants.infinite` in
`FormalConjectures/ErdosProblems/858.lean`): for every infinite set $A \subseteq \mathbb{N}_+$
satisfying `∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a`,
$$\sum_{n \in A \cap [1, N]} \frac{1}{n} = o(\log N) \qquad (N \to \infty).$$
-/

@[expose] public section

namespace JSP000711

open Asymptotics Finset Filter Real
open scoped Topology

/-- An integer `s ≥ 1` is `a`-smooth if all prime divisors of `s` are `≤ a`. -/
def isSmooth (a s : ℕ) : Prop :=
  1 ≤ s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p ≤ a

/-- An integer `t ≥ 1` is `a`-rough if `t = 1` or `1 < t ∧ a < t.minFac`. -/
def isRough (a t : ℕ) : Prop :=
  t = 1 ∨ (1 < t ∧ a < t.minFac)

/-- Every `k ∈ Icc 1 Y` factors as `s * t` with `s, t ≤ Y`, `s` `a`-smooth, and `t` `a`-rough. -/
lemma exists_smooth_mul_rough {a Y k : ℕ} (hk1 : 1 ≤ k) (hkY : k ≤ Y) :
    ∃ s t : ℕ, s ≤ Y ∧ t ≤ Y ∧ isSmooth a s ∧ isRough a t ∧ s * t = k := by
  induction k using Nat.strong_induction_on generalizing Y with
  | ind k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
    · refine ⟨1, 1, hkY, hkY, ⟨le_rfl, fun p hp h1 => ?_⟩, Or.inl rfl, one_mul 1⟩
      have := Nat.le_of_dvd zero_lt_one h1
      have := hp.two_le
      omega
    · by_cases hrough : a < k.minFac
      · refine ⟨1, k, hk1.trans hkY, hkY, ⟨le_rfl, fun p hp h1 => ?_⟩,
          Or.inr ⟨hk_gt1, hrough⟩, one_mul k⟩
        have := Nat.le_of_dvd zero_lt_one h1
        have := hp.two_le
        omega
      · push Not at hrough
        let p := k.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        rcases Nat.minFac_dvd k with ⟨k', hk_eq⟩
        have hk'1 : 1 ≤ k' := by
          by_contra h0
          simp [Nat.le_zero.mp (by omega : k' ≤ 0)] at hk_eq
          omega
        have hk'_lt : k' < k := by
          have := hp.two_le
          nlinarith
        obtain ⟨s', t', _, ht'k', hs'_sm, ht'_rg, hmul'⟩ := ih k' hk'_lt hk'1 le_rfl
        refine ⟨p * s', t', ?_, ht'k'.trans (hk'_lt.le.trans hkY), ?_, ht'_rg, ?_⟩
        · have ht'1 : 1 ≤ t' := by rcases ht'_rg with rfl | ⟨h, _⟩ <;> omega
          have : p * s' ≤ k := by
            calc p * s' ≤ p * (s' * t') := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right s' ht'1)
              _ = k := by rw [hmul', ← hk_eq]
          exact this.trans hkY
        · refine ⟨mul_pos hp.pos hs'_sm.1, fun q hq hqdvd => ?_⟩
          rcases hq.dvd_mul.mp hqdvd with hqp | hqs'
          · have hqe : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
            exact hqe ▸ hrough
          · exact hs'_sm.2 q hq hqs'
        · calc p * s' * t' = p * (s' * t') := by ring
            _ = k := by rw [hmul', ← hk_eq]

/-- Telescoping bound `∑ n ∈ Icc 2 a, 1 / (n * (n - 1)) ≤ 1`. -/
private lemma sum_Icc_inv_mul_pred_le_one (a : ℕ) :
    ∑ n ∈ Finset.Icc 2 a, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  rcases lt_or_ge a 1 with ha0 | ha1
  · interval_cases a; simp
  · have htele : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Icc 2 k, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ r _ ihr =>
        have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ihr]
        push_cast
        ring
    have heq : ∑ n ∈ Finset.Icc 2 a, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ∑ n ∈ Finset.Icc 2 a, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq, htele a ha1]
    have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
    linarith

/-- Explicit positive constant `C_M = exp (|B₁| + 31)` bounding the prime Euler product. -/
noncomputable def mertensProdConst : ℝ :=
  Real.exp (|EulerProduct.meisselMertensConstant| + 31)

lemma mertensProdConst_pos : 0 < mertensProdConst :=
  Real.exp_pos _

/-- Mertens upper bound `∏ p ∈ (Icc 1 a).filter Nat.Prime, (1 - 1 / p)⁻¹ ≤ C_M * log a` for `a ≥ 2`. -/
lemma prod_prime_one_sub_inv_le_const_mul_log {a : ℕ} (ha : 2 ≤ a) :
    ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      mertensProdConst * Real.log (a : ℝ) := by
  have ha_real : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
      (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hid : (1 - 1 / (p : ℝ))⁻¹ = (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
      field_simp
      ring
    rw [hid]
    exact Real.add_one_le_exp _
  have hprod_le : ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
        Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hnn : ∀ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (0 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hle2 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
      positivity
    have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ ∧
        (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) →
        ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤
          ∏ p ∈ s, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps, Finset.prod_insert hps]
        obtain ⟨hp0, hple⟩ := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ q ∈ s, _ := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hs_nn : 0 ≤ ∏ q ∈ s, (1 - 1 / (q : ℝ))⁻¹ :=
          Finset.prod_nonneg fun q hq => (hs' q hq).1
        exact mul_le_mul hple (ih hs') hs_nn (Real.exp_pos _).le
    exact hstep _ fun p hp => ⟨hnn p hp, hterm p hp⟩
  calc ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
          Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := hprod_le
    _ = Real.exp (∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
          (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((|EulerProduct.meisselMertensConstant| + 31) + Real.log (Real.log (a : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib]
        have hmert := EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le ha_real
        rw [Nat.floor_natCast] at hmert
        have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
          have h2 : Real.log 2 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) ha_real
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          linarith
        have herr : 15 / Real.log (a : ℝ) ≤ 30 := by
          rw [div_le_iff₀ hlog_pos]
          linarith
        have hsum1 : ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 / (p : ℝ)) ≤
            Real.log (Real.log (a : ℝ)) + |EulerProduct.meisselMertensConstant| + 30 := by
          have hm1 := (abs_le.mp hmert).2
          have hle_abs := le_abs_self EulerProduct.meisselMertensConstant
          linarith
        have hsub2 : (Finset.Icc 1 a).filter Nat.Prime ⊆ Finset.Icc 2 a := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpIcc, hp_pr⟩
          exact Finset.mem_Icc.mpr ⟨hp_pr.two_le, (Finset.mem_Icc.mp hpIcc).2⟩
        have hsum2 : ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
            (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun n hn _ => ?_).trans
            (sum_Icc_inv_mul_pred_le_one a)
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          positivity
        linarith
    _ = mertensProdConst * Real.log (a : ℝ) := by
        unfold mertensProdConst
        rw [Real.exp_add, Real.exp_log hlog_pos]

open scoped Classical in
/-- Upper bound on the reciprocal sum of `a`-smooth integers up to `Y`:
`∑ s ∈ (Icc 1 Y).filter (isSmooth a), 1 / s ≤ C_M * log a` for `a ≥ 2`. -/
lemma sum_smooth_inv_le {a Y : ℕ} (ha : 2 ≤ a) :
    ∑ s ∈ (Finset.Icc 1 Y).filter (isSmooth a), (1 : ℝ) / s ≤
      mertensProdConst * Real.log (a : ℝ) := by
  let S_sm := (Finset.Icc 1 Y).filter (isSmooth a)
  let f : ℕ →* ℝ :=
    { toFun := fun n => 1 / (n : ℝ)
      map_one' := by norm_num
      map_mul' := fun m n => by push_cast; ring }
  have hf_norm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp => by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    change ‖(1 : ℝ) / p‖ < 1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hp_pos)]
    exact (div_lt_one hp_pos).mpr (by exact_mod_cast hp.one_lt)
  have h_ep := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf_norm (Finset.Icc 1 a)
  have h_mem : ∀ s ∈ S_sm, s ∈ Nat.factoredNumbers (Finset.Icc 1 a) := fun s hs => by
    rcases (Finset.mem_filter.mp hs).2 with ⟨hs1, hpr⟩
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    exact ⟨by omega, fun p _ hp hps => Finset.mem_Icc.mpr ⟨hp.one_le, hpr p hp hps⟩⟩
  let s_sub : Finset (Nat.factoredNumbers (Finset.Icc 1 a)) :=
    S_sm.attach.map ⟨fun x => ⟨x.1, h_mem x.1 x.2⟩, fun x y h => by
      ext; exact Subtype.mk.inj h⟩
  have hle := h_ep.1.of_norm.sum_le_tsum s_sub
    fun m _ => div_nonneg zero_le_one (Nat.cast_nonneg (m : ℕ))
  rw [h_ep.2.tsum_eq] at hle
  have hlhs : ∑ m ∈ s_sub, f m = ∑ s ∈ S_sm, (1 : ℝ) / s := by
    rw [Finset.sum_map]
    exact Finset.sum_attach S_sm (fun s => (1 : ℝ) / s)
  rw [hlhs] at hle
  exact hle.trans (prod_prime_one_sub_inv_le_const_mul_log ha)

open scoped Classical in
/-- Lower bound on `∑ t ∈ (Icc 1 Y).filter (isRough a), 1 / t` via smooth–rough factorization. -/
lemma sum_rough_inv_ge {a Y : ℕ} (ha : 2 ≤ a) :
    Real.log ((Y : ℝ) + 1) / (mertensProdConst * Real.log (a : ℝ)) ≤
      ∑ t ∈ (Finset.Icc 1 Y).filter (isRough a), (1 : ℝ) / t := by
  let S_sm := (Finset.Icc 1 Y).filter (isSmooth a)
  let S_rg := (Finset.Icc 1 Y).filter (isRough a)
  have hsub : Finset.Icc 1 Y ⊆ (S_sm ×ˢ S_rg).image (fun pq => pq.1 * pq.2) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkY⟩
    obtain ⟨s, t, hsY, htY, hsm, hrg, hmul⟩ := exists_smooth_mul_rough (a := a) hk1 hkY
    have ht1 : 1 ≤ t := by rcases hrg with rfl | ⟨h, _⟩ <;> omega
    refine Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨?_, ?_⟩, hmul⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hsY⟩, hsm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htY⟩, hrg⟩
  have hharm : Real.log ((Y : ℝ) + 1) ≤ (∑ s ∈ S_sm, (1 : ℝ) / s) * (∑ t ∈ S_rg, (1 : ℝ) / t) := by
    calc Real.log ((Y : ℝ) + 1)
        ≤ ∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k := EulerProduct.log_add_one_le_sum_Icc_one_div Y
      _ ≤ ∑ k ∈ (S_sm ×ˢ S_rg).image (fun pq => pq.1 * pq.2), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ pq ∈ S_sm ×ˢ S_rg, (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ s ∈ S_sm, (1 : ℝ) / s) * (∑ t ∈ S_rg, (1 : ℝ) / t) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          push_cast; ring
  have hden_pos : 0 < mertensProdConst * Real.log (a : ℝ) :=
    mul_pos mertensProdConst_pos (Real.log_pos (by exact_mod_cast ha))
  rw [div_le_iff₀ hden_pos]
  have hrg_nn : 0 ≤ ∑ t ∈ S_rg, (1 : ℝ) / t := Finset.sum_nonneg fun _ _ => by positivity
  calc Real.log ((Y : ℝ) + 1)
      ≤ (∑ s ∈ S_sm, (1 : ℝ) / s) * (∑ t ∈ S_rg, (1 : ℝ) / t) := hharm
    _ ≤ (mertensProdConst * Real.log (a : ℝ)) * (∑ t ∈ S_rg, (1 : ℝ) / t) :=
        mul_le_mul_of_nonneg_right (sum_smooth_inv_le ha) hrg_nn
    _ = (∑ t ∈ S_rg, (1 : ℝ) / t) * (mertensProdConst * Real.log (a : ℝ)) :=
        mul_comm _ _

/-- Descendant subtree of `a` inside `Icc 1 X`. -/
noncomputable def descendants (X a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun m => Prec a m)

/-- Lower bound on the reciprocal mass of `descendants X a` when `2 ≤ a` and `a * a ≤ X`:
`Real.log X / (2 * C_M * a * Real.log a) ≤ ∑ m ∈ descendants X a, 1 / m`. -/
lemma sum_descendants_inv_ge {X a : ℕ} (ha : 2 ≤ a) (hsq : a * a ≤ X) :
    Real.log (X : ℝ) / (2 * mertensProdConst * (a : ℝ) * Real.log (a : ℝ)) ≤
      ∑ m ∈ descendants X a, (1 : ℝ) / m := by
  classical
  let Y := X / a
  let S_rg := (Finset.Icc 1 Y).filter (isRough a)
  have ha_pos : 0 < a := by omega
  have h_img_sub : S_rg.image (fun t => a * t) ⊆ descendants X a := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨htIcc, hrg⟩
    rcases Finset.mem_Icc.mp htIcc with ⟨ht1, htY⟩
    have hatX : a * t ≤ X := by
      calc a * t ≤ a * (X / a) := Nat.mul_le_mul_left a htY
        _ ≤ X := Nat.mul_div_le X a
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨mul_pos ha_pos ht1, hatX⟩, ?_⟩
    rcases hrg with rfl | ⟨ht_gt1, hmin⟩
    · rw [mul_one]; exact prec_refl (by omega)
    · exact ⟨by omega, Or.inr ⟨by omega, t, ht_gt1, rfl, hmin⟩⟩
  have hsum_img : ∑ m ∈ S_rg.image (fun t => a * t), (1 : ℝ) / m =
      (1 / (a : ℝ)) * ∑ t ∈ S_rg, (1 : ℝ) / t := by
    rw [Finset.sum_image (fun t₁ _ t₂ _ h => Nat.eq_of_mul_eq_mul_left ha_pos h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; ring
  have hX_div_lt : (X : ℝ) / (a : ℝ) < (Y : ℝ) + 1 := by
    have hlt_nat : X < (Y + 1) * a := by
      have h1 : X < Y * a + a := Nat.lt_div_mul_add ha_pos
      linarith
    have hlt_real : (X : ℝ) < ((Y : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt_nat
    exact (div_lt_iff₀ (by positivity)).mpr hlt_real
  have hsq_real : (a : ℝ) * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsq
  have ha_pos_r : (0 : ℝ) < a := by positivity
  have hX_pos_r : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hsq_real
  have hhalf_log : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((Y : ℝ) + 1) := by
    have h1 : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos_r]
      have ha_le_sqrt : (a : ℝ) ≤ Real.sqrt (X : ℝ) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      calc Real.sqrt (X : ℝ) * (a : ℝ) ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left ha_le_sqrt (Real.sqrt_nonneg _)
        _ = (X : ℝ) := Real.mul_self_sqrt hX_pos_r.le
    have h2 : Real.sqrt (X : ℝ) ≤ (Y : ℝ) + 1 := h1.trans hX_div_lt.le
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr hX_pos_r) h2
    rw [Real.log_sqrt hX_pos_r.le] at hlog
    linarith
  have hC_pos : 0 < mertensProdConst * Real.log (a : ℝ) :=
    mul_pos mertensProdConst_pos (Real.log_pos (by exact_mod_cast ha))
  calc Real.log (X : ℝ) / (2 * mertensProdConst * (a : ℝ) * Real.log (a : ℝ))
      = (1 / (a : ℝ)) * (((1 / 2 : ℝ) * Real.log (X : ℝ)) / (mertensProdConst * Real.log (a : ℝ))) := by
        field_simp
    _ ≤ (1 / (a : ℝ)) * (Real.log ((Y : ℝ) + 1) / (mertensProdConst * Real.log (a : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf_log hC_pos.le) (by positivity)
    _ ≤ (1 / (a : ℝ)) * ∑ t ∈ S_rg, (1 : ℝ) / t :=
        mul_le_mul_of_nonneg_left (sum_rough_inv_ge ha) (by positivity)
    _ = ∑ m ∈ S_rg.image (fun t => a * t), (1 : ℝ) / m := hsum_img.symm
    _ ≤ ∑ m ∈ descendants X a, (1 : ℝ) / m :=
        Finset.sum_le_sum_of_subset_of_nonneg h_img_sub fun _ _ _ => by positivity

/-- Elementary harmonic upper bound `∑ m ∈ Icc 1 X, 1 / m ≤ 1 + log X` for `X ≥ 1`. -/
private lemma sum_Icc_one_div_le_one_add_log {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / m ≤ 1 + Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base =>
    have : Finset.Icc 1 1 = {1} := by decide
    rw [this, Finset.sum_singleton]; norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    -- `1 / (k + 1) = 1 - ((k + 1) / k)⁻¹ ≤ log ((k + 1) / k) = log (k + 1) - log k`
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      push_cast
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hid : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      rwa [hid] at h1
    linarith

open scoped Classical in
/-- **Alexander (`[Al66]`) and Erdős–Sárközy–Szemerédi (`[ESS68]`) Infinite-Set Theorem**:
if `A ⊆ ℕ` is infinite with `0 ∉ A` and no `a, b ∈ A`, `t : ℕ` satisfy `a * t = b` and `a < t.minFac`,
then `∑_{n ∈ A ∩ [1, N]} 1 / n = o(log N)`. -/
theorem erdos_858_infinite (A : Set ℕ) (hA : A.Infinite) (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) :
    (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
      fun N : ℕ ↦ Real.log N := by
  -- Step 1: `1 ∉ A` (otherwise every `b ∈ A` has `b ≤ 1`, contradicting `A.Infinite`)
  have h1_not_mem : 1 ∉ A := by
    intro h1A
    have hsub : A ⊆ {1} := by
      intro b hbA
      rcases lt_trichotomy b 1 with hb0 | rfl | hb2
      · have : b = 0 := by omega
        exact absurd (this ▸ hbA) h0
      · exact Set.mem_singleton 1
      · have hmin : b.minFac ≤ 1 := hadm 1 h1A b hbA b (one_mul b)
        have hpr : b.minFac.Prime := Nat.minFac_prime (by omega)
        have := hpr.two_le
        omega
    exact hA ((Set.finite_singleton 1).subset hsub)
  have ha_ge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a haA
    by_contra hlt2
    interval_cases a
    · exact h0 haA
    · exact h1_not_mem haA
  -- Step 2: Pairwise disjointness of `descendants X a` for distinct `a₁, a₂ ∈ A`
  have hdesc_disj : ∀ (X : ℕ) {a₁ a₂ : ℕ}, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
      Disjoint (descendants X a₁) (descendants X a₂) := by
    intro X a₁ a₂ ha₁ ha₂ hne
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have hp₁ : Prec a₁ m := (Finset.mem_filter.mp hm₁).2
    have hp₂ : Prec a₂ m := (Finset.mem_filter.mp hm₂).2
    rcases prec_total_of_common_descendant hp₁ hp₂ with h12 | h21
    · rcases StrictPrec.of_prec_of_ne h12 hne with ⟨_, t, _, hmul, hmin⟩
      exact absurd (hadm a₁ ha₁ a₂ ha₂ t hmul) (not_le_of_gt hmin)
    · rcases StrictPrec.of_prec_of_ne h21 hne.symm with ⟨_, t, _, hmul, hmin⟩
      exact absurd (hadm a₂ ha₂ a₁ ha₁ t hmul) (not_le_of_gt hmin)
  -- Step 3: Prove `=o[atTop]` by contradiction via multi-scale shell packing
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_contra hnot_ev
  rw [Filter.not_eventually] at hnot_ev
  -- From `∃ᶠ N in atTop, ¬ ‖S N‖ ≤ ε * ‖log N‖`, extract arbitrarily large `N` with `S N > ε * log N`
  let S : ℕ → ℝ := fun N => ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n
  have hfreq : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ ε * Real.log (N : ℝ) < S N := by
    intro M
    rw [Filter.frequently_atTop] at hnot_ev
    obtain ⟨N, hNM, hbad⟩ := hnot_ev (max M 2)
    push Not at hbad
    have hN2 : 2 ≤ N := (le_max_right M 2).trans hNM
    have hS_nn : 0 ≤ S N := Finset.sum_nonneg fun _ _ => by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg hlog_pos.le] at hbad
    exact ⟨N, (le_max_left M 2).trans hNM, hN2, hbad⟩
  -- Given any `N_prev ≥ 1`, there exists `N_next > N_prev` with `N_next ≥ 2`,
  -- `S N_prev ≤ (ε / 2) * log N_next`, and `ε * log N_next < S N_next`
  have hstep_exists : ∀ N_prev : ℕ, ∃ N_next : ℕ,
      N_prev < N_next ∧ 2 ≤ N_next ∧
      S N_prev ≤ (ε / 2) * Real.log (N_next : ℝ) ∧ ε * Real.log (N_next : ℝ) < S N_next := by
    intro N_prev
    have hlim : Tendsto (fun M : ℕ => (ε / 2) * Real.log (M : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨M₀, hM₀⟩ := (Filter.tendsto_atTop.mp hlim (S N_prev)).exists_forall_of_atTop
    obtain ⟨N_next, hge, hN2, hS⟩ := hfreq (max (N_prev + 1) M₀)
    exact ⟨N_next, (le_max_left _ _).trans hge, hN2, hM₀ N_next ((le_max_right _ _).trans hge), hS⟩
  -- Build `R` shells recursively
  let R : ℕ := ⌈8 * mertensProdConst / ε⌉₊ + 1
  let nextN : ℕ → ℕ := fun n => Classical.choose (hstep_exists n)
  have hnext_spec : ∀ n : ℕ,
      n < nextN n ∧ 2 ≤ nextN n ∧
      S n ≤ (ε / 2) * Real.log (nextN n : ℝ) ∧ ε * Real.log (nextN n : ℝ) < S (nextN n) :=
    fun n => Classical.choose_spec (hstep_exists n)
  let Nseq : ℕ → ℕ := fun j => nextN^[j] 1
  have hNseq_strictMono : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun j => by
      change nextN^[j] 1 < nextN^[j + 1] 1
      rw [Function.iterate_succ_apply']
      exact (hnext_spec (Nseq j)).1
  let X : ℕ := Nseq R * Nseq R
  have hNR_ge2 : 2 ≤ Nseq R := by
    have hR1 : 1 ≤ R := by omega
    have h1 : 2 ≤ Nseq 1 := (hnext_spec 1).2.1
    exact h1.trans (hNseq_strictMono.monotone hR1)
  have hX_ge4 : 4 ≤ X := by dsimp [X]; nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 2 ≤ X by omega))
  -- Define shell `j` for `j < R`
  let shell : ℕ → Finset ℕ := fun j => (Finset.Ioc (Nseq j) (Nseq (j + 1))).filter (· ∈ A)
  have hshell_mass : ∀ j < R,
      (ε / 2) * Real.log (Nseq (j + 1) : ℝ) ≤ ∑ a ∈ shell j, (1 : ℝ) / a := by
    intro j _
    have hlt : Nseq j ≤ Nseq (j + 1) := (hNseq_strictMono (Nat.lt_succ_self j)).le
    have hunion : (Finset.Icc 1 (Nseq (j + 1))).filter (· ∈ A) =
        (Finset.Icc 1 (Nseq j)).filter (· ∈ A) ∪ shell j := by
      ext n
      simp only [shell, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, hnA⟩
        by_cases hle : n ≤ Nseq j
        · exact Or.inl ⟨⟨hn1, hle⟩, hnA⟩
        · exact Or.inr ⟨⟨by omega, hn2⟩, hnA⟩
      · rintro (⟨⟨hn1, hle⟩, hnA⟩ | ⟨⟨hgt, hn2⟩, hnA⟩)
        · exact ⟨⟨hn1, hle.trans hlt⟩, hnA⟩
        · have hNj1 : 1 ≤ Nseq j := (Nat.one_le_iff_ne_zero.mpr (by
            have h0 : 1 = Nseq 0 := rfl
            have := hNseq_strictMono.monotone (Nat.zero_le j)
            omega))
          exact ⟨⟨by omega, hn2⟩, hnA⟩
    have hdisj_s : Disjoint ((Finset.Icc 1 (Nseq j)).filter (· ∈ A)) (shell j) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).1
      omega
    have hS_split : S (Nseq (j + 1)) = S (Nseq j) + ∑ a ∈ shell j, (1 : ℝ) / a := by
      dsimp [S]
      rw [hunion, Finset.sum_union hdisj_s]
    have hspec := hnext_spec (Nseq j)
    have heq_succ : Nseq (j + 1) = nextN (Nseq j) := Function.iterate_succ_apply' nextN j 1
    rw [← heq_succ] at hspec
    linarith [hspec.2.2.1, hspec.2.2.2]
  -- Lower bound the descendant reciprocal sum contributed by each shell `j < R`
  have hshell_desc : ∀ j < R,
      (ε / (4 * mertensProdConst)) * Real.log (X : ℝ) ≤
        ∑ a ∈ shell j, ∑ m ∈ descendants X a, (1 : ℝ) / m := by
    intro j hj
    have hj1_le_R : j + 1 ≤ R := hj
    have hNj1_le_NR : Nseq (j + 1) ≤ Nseq R := hNseq_strictMono.monotone hj1_le_R
    have hNj1_ge2 : 2 ≤ Nseq (j + 1) := by
      have heq_succ : Nseq (j + 1) = nextN (Nseq j) := Function.iterate_succ_apply' nextN j 1
      rw [heq_succ]; exact (hnext_spec (Nseq j)).2.1
    have hlog_Nj1_pos : 0 < Real.log (Nseq (j + 1) : ℝ) :=
      Real.log_pos (by exact_mod_cast hNj1_ge2)
    have hterm_ge : ∀ a ∈ shell j,
        Real.log (X : ℝ) / (2 * mertensProdConst * Real.log (Nseq (j + 1) : ℝ)) * ((1 : ℝ) / a) ≤
          ∑ m ∈ descendants X a, (1 : ℝ) / m := by
      intro a ha_sh
      rcases Finset.mem_filter.mp ha_sh with ⟨haIoc, haA⟩
      have ha_le_Nj1 : a ≤ Nseq (j + 1) := (Finset.mem_Ioc.mp haIoc).2
      have ha2 : 2 ≤ a := ha_ge2 a haA
      have ha_le_NR : a ≤ Nseq R := ha_le_Nj1.trans hNj1_le_NR
      have hsq : a * a ≤ X := Nat.mul_le_mul ha_le_NR ha_le_NR
      have hlog_le : Real.log (a : ℝ) ≤ Real.log (Nseq (j + 1) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast ha_le_Nj1)
      have hden_le : 2 * mertensProdConst * (a : ℝ) * Real.log (a : ℝ) ≤
          2 * mertensProdConst * (a : ℝ) * Real.log (Nseq (j + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (mul_nonneg zero_le_two mertensProdConst_pos.le) (by positivity))
      have hden1_pos : 0 < 2 * mertensProdConst * (a : ℝ) * Real.log (a : ℝ) :=
        mul_pos (mul_pos (mul_pos zero_lt_two mertensProdConst_pos) (by positivity))
          (Real.log_pos (by exact_mod_cast ha2))
      calc Real.log (X : ℝ) / (2 * mertensProdConst * Real.log (Nseq (j + 1) : ℝ)) * ((1 : ℝ) / a)
          = Real.log (X : ℝ) / (2 * mertensProdConst * (a : ℝ) * Real.log (Nseq (j + 1) : ℝ)) := by
            field_simp
        _ ≤ Real.log (X : ℝ) / (2 * mertensProdConst * (a : ℝ) * Real.log (a : ℝ)) :=
            div_le_div_of_nonneg_left hlogX_pos.le hden1_pos hden_le
        _ ≤ ∑ m ∈ descendants X a, (1 : ℝ) / m := sum_descendants_inv_ge ha2 hsq
    calc (ε / (4 * mertensProdConst)) * Real.log (X : ℝ)
        = (Real.log (X : ℝ) / (2 * mertensProdConst * Real.log (Nseq (j + 1) : ℝ))) *
            ((ε / 2) * Real.log (Nseq (j + 1) : ℝ)) := by
          have hCM_ne : mertensProdConst ≠ 0 := mertensProdConst_pos.ne'
          have hlog_ne : Real.log (Nseq (j + 1) : ℝ) ≠ 0 := hlog_Nj1_pos.ne'
          field_simp; ring
      _ ≤ (Real.log (X : ℝ) / (2 * mertensProdConst * Real.log (Nseq (j + 1) : ℝ))) *
            ∑ a ∈ shell j, (1 : ℝ) / a :=
          mul_le_mul_of_nonneg_left (hshell_mass j hj)
            (div_nonneg hlogX_pos.le (mul_pos (mul_pos zero_lt_two mertensProdConst_pos) hlog_Nj1_pos).le)
      _ = ∑ a ∈ shell j,
            Real.log (X : ℝ) / (2 * mertensProdConst * Real.log (Nseq (j + 1) : ℝ)) * ((1 : ℝ) / a) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ a ∈ shell j, ∑ m ∈ descendants X a, (1 : ℝ) / m :=
          Finset.sum_le_sum hterm_ge
  -- Combine all `R` disjoint shells inside `Icc 1 X`
  let allA : Finset ℕ := (Finset.range R).biUnion shell
  have hshells_disj : ∀ j₁ ∈ Finset.range R, ∀ j₂ ∈ Finset.range R, j₁ ≠ j₂ →
      Function.onFun Disjoint shell j₁ j₂ := by
    intro j₁ _ j₂ _ hne
    change Disjoint (shell j₁) (shell j₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha₁).1 with ⟨hgt₁, hle₁⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha₂).1 with ⟨hgt₂, hle₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nseq (j₁ + 1) ≤ Nseq j₂ := hNseq_strictMono.monotone hlt
      omega
    · have : Nseq (j₂ + 1) ≤ Nseq j₁ := hNseq_strictMono.monotone hgt
      omega
  have hallA_mem : ∀ a ∈ allA, a ∈ A := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp haj).2
  have hdesc_sub : allA.biUnion (descendants X) ⊆ Finset.Icc 1 X := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨a, _, hma⟩
    exact (Finset.mem_filter.mp hma).1
  have htotal_le : (R : ℝ) * ((ε / (4 * mertensProdConst)) * Real.log (X : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / m := by
    calc (R : ℝ) * ((ε / (4 * mertensProdConst)) * Real.log (X : ℝ))
        = ∑ _j ∈ Finset.range R, ((ε / (4 * mertensProdConst)) * Real.log (X : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range R, ∑ a ∈ shell j, ∑ m ∈ descendants X a, (1 : ℝ) / m :=
          Finset.sum_le_sum fun j hj => hshell_desc j (Finset.mem_range.mp hj)
      _ = ∑ a ∈ allA, ∑ m ∈ descendants X a, (1 : ℝ) / m :=
          (Finset.sum_biUnion hshells_disj).symm
      _ = ∑ m ∈ allA.biUnion (descendants X), (1 : ℝ) / m :=
          (Finset.sum_biUnion fun a₁ ha₁ a₂ ha₂ hne => by
            change Disjoint _ _
            exact hdesc_disj X (hallA_mem a₁ ha₁) (hallA_mem a₂ ha₂) hne).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / m :=
          Finset.sum_le_sum_of_subset_of_nonneg hdesc_sub fun _ _ _ => by positivity
  -- On the other hand, `∑ m ∈ Icc 1 X, 1 / m ≤ 1 + log X ≤ 2 * log X`, whereas `R * ε / (4 * C_M) > 2`!
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX_ge4)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h4eq : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4eq, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  have hub : ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / m ≤ 2 * Real.log (X : ℝ) := by
    linarith [sum_Icc_one_div_le_one_add_log (by omega : 1 ≤ X), hlogX_ge1]
  have hR_gt : 2 < (R : ℝ) * (ε / (4 * mertensProdConst)) := by
    have hR_gt_ceil : 8 * mertensProdConst / ε < (R : ℝ) := by
      dsimp [R]
      push_cast
      linarith [Nat.le_ceil (8 * mertensProdConst / ε)]
    have hCM_pos := mertensProdConst_pos
    calc (2 : ℝ) = (8 * mertensProdConst / ε) * (ε / (4 * mertensProdConst)) := by
          field_simp; ring
      _ < (R : ℝ) * (ε / (4 * mertensProdConst)) :=
          mul_lt_mul_of_pos_right hR_gt_ceil (by positivity)
  have hstrict : 2 * Real.log (X : ℝ) < (R : ℝ) * ((ε / (4 * mertensProdConst)) * Real.log (X : ℝ)) := by
    calc 2 * Real.log (X : ℝ) < ((R : ℝ) * (ε / (4 * mertensProdConst))) * Real.log (X : ℝ) :=
          mul_lt_mul_of_pos_right hR_gt hlogX_pos
      _ = (R : ℝ) * ((ε / (4 * mertensProdConst)) * Real.log (X : ℝ)) := by ring
  linarith

end JSP000711
