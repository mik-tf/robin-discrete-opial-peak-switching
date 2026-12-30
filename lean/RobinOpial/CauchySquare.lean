import RobinOpial.PrefixInversion

namespace RobinOpial
noncomputable section

private lemma sum_sq_ge_sq_sum_div_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hs : 0 < s.card) :
    (Finset.sum s f) ^ 2 / (s.card : ℝ) ≤ Finset.sum s (fun i => (f i) ^ 2) := by
  have hcs : (Finset.sum s f) ^ 2 ≤ (s.card : ℝ) * Finset.sum s (fun i => (f i) ^ 2) := by
    simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  rw [div_le_iff₀ hcard]
  linarith

private lemma negDec_eq_zero_of_posInc_pos (N : ℕ) (u : Fin (N + 1) → ℝ) (k : Fin N)
    (hk : 0 < posInc N u k) : negDec N u k = 0 := by
  unfold posInc at hk
  unfold negDec
  have h : 0 < u (Fin.succ k) - u (Fin.castSucc k) := by
    rcases lt_or_ge 0 (u (Fin.succ k) - u (Fin.castSucc k)) with hlt | hge
    · exact hlt
    · simp [max_eq_right hge] at hk
  have hle : -(u (Fin.succ k) - u (Fin.castSucc k)) ≤ 0 := by linarith
  exact max_eq_right hle

private lemma posInc_eq_zero_of_not_mem (N : ℕ) (u : Fin (N + 1) → ℝ) (k : Fin N)
    (hk : ¬ 0 < posInc N u k) : posInc N u k = 0 := by
  have hle : posInc N u k ≤ 0 := not_lt.mp hk
  have hge : 0 ≤ posInc N u k := le_max_right _ _
  exact le_antisymm hle hge

theorem cauchy_square_completion_bound
    (N m : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hu0 : u 0 = 0) (hunonneg : ∀ k : Fin (N + 1), 0 ≤ u k)
    (hq : 1 < q) (hα : 0 ≤ α)
    (hcard : (Finset.univ.filter (fun k : Fin N => 0 < posInc N u k)).card = m) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) ≤
      (P_tot N u) ^ 2 * (2 - F_func N m q α) - 4 * invSum N u := by
  let S_pos : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => 0 < posInc N u k)
  let S_neg : Finset (Fin N) := Finset.univ \ S_pos
  have hSpos_sub : S_pos ⊆ Finset.univ := Finset.filter_subset _ _
  have hSpos_card : S_pos.card = m := hcard
  have hSneg_card : S_neg.card = N - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSpos_card]
  have hP_sub : P_tot N u = Finset.sum S_pos (posInc N u) := by
    rw [P_tot, ← Finset.sum_sdiff hSpos_sub]
    have h0 : Finset.sum S_neg (posInc N u) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_sdiff] at hk
      exact posInc_eq_zero_of_not_mem N u k (by
        intro hpos; apply hk.2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    rw [h0, zero_add]
  have hU_sub : U_sum N u = Finset.sum S_pos (fun k => (posInc N u k) ^ 2) := by
    rw [U_sum, ← Finset.sum_sdiff hSpos_sub]
    have h0 : Finset.sum S_neg (fun k => (posInc N u k) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hp0 := posInc_eq_zero_of_not_mem N u k (by
        intro hpos; apply hk.2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      rw [hp0, zero_pow two_ne_zero]
    rw [h0, zero_add]
  have hU_lb : (P_tot N u) ^ 2 / (m : ℝ) ≤ U_sum N u := by
    rw [hP_sub, hU_sub, ← hSpos_card]
    exact sum_sq_ge_sq_sum_div_card S_pos (posInc N u) (by omega)
  have hD_sub : D_tot N u = Finset.sum S_neg (negDec N u) := by
    rw [D_tot, ← Finset.sum_sdiff hSpos_sub]
    have h0 : Finset.sum S_pos (negDec N u) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      exact negDec_eq_zero_of_posInc_pos N u k hk.2
    rw [h0, add_zero]
  have hV_sub : V_sum N u = Finset.sum S_neg (fun k => (negDec N u k) ^ 2) := by
    rw [V_sum, ← Finset.sum_sdiff hSpos_sub]
    have h0 : Finset.sum S_pos (fun k => (negDec N u k) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [negDec_eq_zero_of_posInc_pos N u k hk.2, zero_pow two_ne_zero]
    rw [h0, add_zero]
  have hR := prefix_sum_inversion_identity N u hu0 hunonneg
  have hE := E_eq_U_add_V N u
  have hz := last_eq_P_sub_D N u hu0
  have h1aq : 0 < 1 + α * q := by nlinarith
  have hh_pos : 0 < h_func q α := div_pos (by linarith) h1aq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  by_cases hmN_eq : m = N
  · have hSneg_empty : S_neg = ∅ := by
      rw [← Finset.card_eq_zero, hSneg_card, hmN_eq, Nat.sub_self]
    have hD0 : D_tot N u = 0 := by rw [hD_sub, hSneg_empty, Finset.sum_empty]
    have hV0 : V_sum N u = 0 := by rw [hV_sub, hSneg_empty, Finset.sum_empty]
    have hzP : u (Fin.last N) = P_tot N u := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [← hmN_eq]; exact hm_pos
    have hFN : F_func N N q α = (q + 1) / (N : ℝ) + (1 + α * q) := by
      unfold F_func h_func
      have hq1 : q - 1 ≠ 0 := by linarith
      field_simp [h1aq.ne', hq1]
      ring
    rw [hmN_eq] at hU_lb ⊢
    rw [hR, hE, hV0, hzP, hFN]
    have hq1_mul : (q + 1) * ((P_tot N u) ^ 2 / (N : ℝ)) ≤ (q + 1) * U_sum N u :=
      mul_le_mul_of_nonneg_left hU_lb (by linarith)
    have hcalc : (P_tot N u) ^ 2 * (2 - ((q + 1) / (N : ℝ) + (1 + α * q))) =
        2 * (P_tot N u) ^ 2 - (P_tot N u) ^ 2 - q * α * (P_tot N u) ^ 2 -
          (q + 1) * ((P_tot N u) ^ 2 / (N : ℝ)) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  · have hm_lt_N : m < N := lt_of_le_of_ne hmN hmN_eq
    have ha_pos : 0 < N - m := Nat.sub_pos_of_lt hm_lt_N
    have hSneg_pos : 0 < S_neg.card := by omega
    have hV_lb : (D_tot N u) ^ 2 / ((N - m : ℕ) : ℝ) ≤ V_sum N u := by
      have h0 := sum_sq_ge_sq_sum_div_card S_neg (negDec N u) hSneg_pos
      rwa [hSneg_card, ← hD_sub, ← hV_sub] at h0
    have ha_cast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub hmN]
    have ha_r_pos : 0 < (N : ℝ) - (m : ℝ) := by rw [← ha_cast]; exact_mod_cast ha_pos
    have hden_pos : 0 < (N : ℝ) - (m : ℝ) + h_func q α := by linarith
    have hsq_comp :
        (q - 1) * ((P_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ) + h_func q α)) ≤
          (q - 1) * V_sum N u + (1 + α * q) * (u (Fin.last N)) ^ 2 := by
      have hV_lb' : (D_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ)) ≤ V_sum N u := by
        rwa [← ha_cast]
      have hq1_pos : 0 < q - 1 := by linarith
      have h1aq_eq : 1 + α * q = (q - 1) / h_func q α := by
        unfold h_func
        have : q - 1 ≠ 0 := by linarith
        field_simp [h1aq.ne', this]
      have hsq_nonneg :
          0 ≤ (q - 1) * (((N : ℝ) - (m : ℝ) + h_func q α) * D_tot N u -
            ((N : ℝ) - (m : ℝ)) * P_tot N u) ^ 2 /
              (((N : ℝ) - (m : ℝ)) * h_func q α * ((N : ℝ) - (m : ℝ) + h_func q α)) := by
        apply div_nonneg
        · exact mul_nonneg hq1_pos.le (sq_nonneg _)
        · positivity
      have hid :
          (q - 1) * ((D_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ))) +
            (1 + α * q) * (P_tot N u - D_tot N u) ^ 2 -
            (q - 1) * ((P_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ) + h_func q α)) =
          (q - 1) * (((N : ℝ) - (m : ℝ) + h_func q α) * D_tot N u -
            ((N : ℝ) - (m : ℝ)) * P_tot N u) ^ 2 /
              (((N : ℝ) - (m : ℝ)) * h_func q α * ((N : ℝ) - (m : ℝ) + h_func q α)) := by
        rw [h1aq_eq]
        field_simp [ha_r_pos.ne', hh_pos.ne', hden_pos.ne']
        ring
      have hV_mul : (q - 1) * ((D_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ))) ≤ (q - 1) * V_sum N u :=
        mul_le_mul_of_nonneg_left hV_lb' hq1_pos.le
      rw [hz]
      linarith
    have hq1_mul : (q + 1) * ((P_tot N u) ^ 2 / (m : ℝ)) ≤ (q + 1) * U_sum N u :=
      mul_le_mul_of_nonneg_left hU_lb (by linarith)
    have hF_expand :
        (P_tot N u) ^ 2 * (2 - F_func N m q α) =
          2 * (P_tot N u) ^ 2 - (q + 1) * ((P_tot N u) ^ 2 / (m : ℝ)) -
            (q - 1) * ((P_tot N u) ^ 2 / ((N : ℝ) - (m : ℝ) + h_func q α)) := by
      unfold F_func
      ring
    rw [hR, hE, hF_expand]
    linarith

end
end RobinOpial
