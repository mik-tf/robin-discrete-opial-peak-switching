import RobinOpial.Defs

namespace RobinOpial
noncomputable section

theorem adjacent_peak_switch_identity
    (N m : ℕ) (q : ℝ)
    (h1 : 2 * (m : ℝ) - q - 1 ≠ 0)
    (h2 : 2 * ((m : ℝ) + 1) - q - 1 ≠ 0) :
    H_func N (m + 1) q - H_func N m q =
      4 * (m : ℝ) * ((m : ℝ) - q) / ((2 * (m : ℝ) - q) ^ 2 - 1) := by
  unfold H_func
  push_cast
  have hprod : (2 * ((m : ℝ) + 1) - q - 1) * (2 * (m : ℝ) - q - 1) = (2 * (m : ℝ) - q) ^ 2 - 1 := by
    ring
  have h3 : (2 * (m : ℝ) - q) ^ 2 - 1 ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero h2 h1
  have h1' : 2 * (m : ℝ) - q - 1 ≠ 0 := h1
  have h2' : 2 * ((m : ℝ) + 1) - q - 1 ≠ 0 := h2
  have hsub : ((m : ℝ) + 1) * (q - 1) / (2 * ((m : ℝ) + 1) - q - 1) - ((N : ℝ) - ((m : ℝ) + 1)) -
      ((m : ℝ) * (q - 1) / (2 * (m : ℝ) - q - 1) - ((N : ℝ) - (m : ℝ))) =
      ((m : ℝ) + 1) * (q - 1) / (2 * ((m : ℝ) + 1) - q - 1) -
      (m : ℝ) * (q - 1) / (2 * (m : ℝ) - q - 1) + 1 := by ring
  rw [hsub, div_sub_div _ _ h2' h1']
  have hadd : (((m : ℝ) + 1) * (q - 1) * (2 * (m : ℝ) - q - 1) -
      (2 * ((m : ℝ) + 1) - q - 1) * ((m : ℝ) * (q - 1))) /
      ((2 * ((m : ℝ) + 1) - q - 1) * (2 * (m : ℝ) - q - 1)) + 1 =
      (((m : ℝ) + 1) * (q - 1) * (2 * (m : ℝ) - q - 1) -
      (2 * ((m : ℝ) + 1) - q - 1) * ((m : ℝ) * (q - 1)) +
      (2 * ((m : ℝ) + 1) - q - 1) * (2 * (m : ℝ) - q - 1)) /
      ((2 * ((m : ℝ) + 1) - q - 1) * (2 * (m : ℝ) - q - 1)) := by
    rw [div_add_one (mul_ne_zero h2' h1')]
  rw [hadd, div_eq_div_iff (mul_ne_zero h2' h1') h3]
  ring

private lemma H_pos_aux (N m : ℕ) (q : ℝ) (_hm1 : 1 ≤ m) (_hmN : m ≤ N) (_hq : 1 < q)
    (h2m : q + 1 < 2 * (m : ℝ)) :
    2 * (m : ℝ) - q - 1 > 0 := by linarith

private lemma F_sub_two_eq (N m : ℕ) (q α : ℝ)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : 1 < q) (hα : 0 ≤ α)
    (h2m : q + 1 < 2 * (m : ℝ)) :
    F_func N m q α - 2 =
      (2 * (m : ℝ) - q - 1) * (H_func N m q - h_func q α) /
        ((m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func q α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h1aq : 0 < 1 + α * q := by nlinarith
  have hh_pos : 0 < h_func q α := div_pos (by linarith) h1aq
  have hN_m : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hden : 0 < (N : ℝ) - (m : ℝ) + h_func q α := by linarith
  have h2m_ne : 2 * (m : ℝ) - q - 1 ≠ 0 := by linarith
  unfold F_func H_func
  have hden_all : (m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func q α) ≠ 0 :=
    (mul_pos hm_pos hden).ne'
  rw [eq_div_iff hden_all]
  have : ((q + 1) / (m : ℝ) + (q - 1) / ((N : ℝ) - (m : ℝ) + h_func q α) - 2) *
      ((m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func q α)) =
      (q + 1) * ((N : ℝ) - (m : ℝ) + h_func q α) + (q - 1) * (m : ℝ) -
        2 * (m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func q α) := by
    field_simp [hm_pos.ne', hden.ne']
  rw [this]
  have hsub : (2 * (m : ℝ) - q - 1) * ((m : ℝ) * (q - 1) / (2 * (m : ℝ) - q - 1) -
      ((N : ℝ) - (m : ℝ)) - h_func q α) =
      (m : ℝ) * (q - 1) - (2 * (m : ℝ) - q - 1) * (((N : ℝ) - (m : ℝ)) + h_func q α) := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h2m_ne]
    ring
  rw [hsub]
  ring

private lemma F_gt_two_of_le (N m : ℕ) (q α : ℝ)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : 1 < q) (hα : 0 ≤ α)
    (h2m : 2 * (m : ℝ) ≤ q + 1) :
    2 < F_func N m q α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h1aq : 0 < 1 + α * q := by nlinarith
  have hh_pos : 0 < h_func q α := div_pos (by linarith) h1aq
  have hN_m : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hden : 0 < (N : ℝ) - (m : ℝ) + h_func q α := by linarith
  have hterm1 : 2 ≤ (q + 1) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    linarith
  have hterm2 : 0 < (q - 1) / ((N : ℝ) - (m : ℝ) + h_func q α) :=
    div_pos (by linarith) hden
  unfold F_func
  linarith

private lemma H_strict_anti_below (N m : ℕ) (q : ℝ) (hq : 1 < q)
    (h2m : q + 1 < 2 * (m : ℝ)) (hmq : (m : ℝ) < q) :
    H_func N (m + 1) q < H_func N m q := by
  have h1 : 2 * (m : ℝ) - q - 1 ≠ 0 := by linarith
  have h2 : 2 * ((m : ℝ) + 1) - q - 1 ≠ 0 := by linarith
  have hden : 0 < (2 * (m : ℝ) - q) ^ 2 - 1 := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h2m; linarith
    · exact_mod_cast hm
  have hid := adjacent_peak_switch_identity N m q h1 h2
  have hneg : 4 * (m : ℝ) * ((m : ℝ) - q) / ((2 * (m : ℝ) - q) ^ 2 - 1) < 0 := by
    apply div_neg_of_neg_of_pos _ hden
    nlinarith
  linarith

private lemma H_strict_mono_above (N m : ℕ) (q : ℝ) (hq : 1 < q)
    (h2m : q + 1 < 2 * (m : ℝ)) (hmq : q < (m : ℝ)) :
    H_func N m q < H_func N (m + 1) q := by
  have h1 : 2 * (m : ℝ) - q - 1 ≠ 0 := by linarith
  have h2 : 2 * ((m : ℝ) + 1) - q - 1 ≠ 0 := by linarith
  have hden : 0 < (2 * (m : ℝ) - q) ^ 2 - 1 := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h2m; linarith
    · exact_mod_cast hm
  have hid := adjacent_peak_switch_identity N m q h1 h2
  have hpos : 0 < 4 * (m : ℝ) * ((m : ℝ) - q) / ((2 * (m : ℝ) - q) ^ 2 - 1) := by
    apply div_pos _ hden
    nlinarith
  linarith

private lemma H_chain_le_of_lt (N : ℕ) (q : ℝ) (a b : ℕ) (hq : 1 < q)
    (ha : q + 1 < 2 * (a : ℝ)) (hb : (b : ℝ) ≤ q) (hab : a ≤ b) :
    H_func N b q ≤ H_func N a q ∧ (a < b → H_func N b q < H_func N a q) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact ⟨le_refl _, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨le_refl _, fun h => False.elim (Nat.lt_irrefl _ h)⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb_le : (b : ℝ) ≤ q := by push_cast at hb ⊢; linarith
      have hb_lt : (b : ℝ) < q := by push_cast at hb ⊢; linarith
      have h2b : q + 1 < 2 * (b : ℝ) := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
        linarith
      have ihb := ih hb_le hab'
      have hstep : H_func N (b + 1) q < H_func N b q := H_strict_anti_below N b q hq h2b hb_lt
      exact ⟨le_trans hstep.le ihb.1, fun _ => lt_of_lt_of_le hstep ihb.1⟩

private lemma H_chain_ge_of_gt (N : ℕ) (q : ℝ) (a b : ℕ) (hq : 1 < q)
    (ha : q < (a : ℝ)) (h2a : q + 1 < 2 * (a : ℝ)) (hab : a ≤ b) :
    H_func N a q ≤ H_func N b q ∧ (a < b → H_func N a q < H_func N b q) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact ⟨le_refl _, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨le_refl _, fun h => False.elim (Nat.lt_irrefl _ h)⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have ihb := ih hab'
      have hqb : q < (b : ℝ) := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
        linarith
      have h2b : q + 1 < 2 * (b : ℝ) := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
        linarith
      have hstep : H_func N b q < H_func N (b + 1) q := H_strict_mono_above N b q hq h2b hqb
      exact ⟨le_trans ihb.1 hstep.le, fun _ => lt_of_le_of_lt ihb.1 hstep⟩

theorem switch_tie_exact
    (N j : ℕ) (hN : 3 ≤ N) (hj_lo : N < 2 * j) (hj_hi : j + 1 ≤ N) :
    F_func N j (j : ℝ) (alpha_crit N j) = 2 ∧
      F_func N (j + 1) (j : ℝ) (alpha_crit N j) = 2 ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ N →
        2 ≤ F_func N m (j : ℝ) (alpha_crit N j) ∧
        (F_func N m (j : ℝ) (alpha_crit N j) = 2 ↔ m = j ∨ m = j + 1) := by
  have hj2 : 2 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have h2j_N : (0 : ℝ) < 2 * (j : ℝ) - (N : ℝ) := by
    have : (N : ℝ) < 2 * (j : ℝ) := by exact_mod_cast hj_lo
    linarith
  have hN_j_1 : (0 : ℝ) ≤ (N : ℝ) - (j : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj_hi
    linarith
  have hα_nonneg : 0 ≤ alpha_crit N j := by
    unfold alpha_crit
    exact div_nonneg hN_j_1 (mul_nonneg hj_pos.le h2j_N.le)
  have hh_val : h_func (j : ℝ) (alpha_crit N j) = 2 * (j : ℝ) - (N : ℝ) := by
    unfold h_func alpha_crit
    have hden1 : (j : ℝ) * (2 * (j : ℝ) - (N : ℝ)) ≠ 0 := mul_ne_zero hj_pos.ne' h2j_N.ne'
    have hden2 : 1 + ((N : ℝ) - (j : ℝ) - 1) / ((j : ℝ) * (2 * (j : ℝ) - (N : ℝ))) * (j : ℝ) ≠ 0 := by
      have hpos : 0 < 1 + ((N : ℝ) - (j : ℝ) - 1) / ((j : ℝ) * (2 * (j : ℝ) - (N : ℝ))) * (j : ℝ) := by
        have := div_nonneg hN_j_1 (mul_nonneg hj_pos.le h2j_N.le)
        nlinarith
      exact hpos.ne'
    rw [div_eq_iff hden2]
    have hmul1 : ((N : ℝ) - (j : ℝ) - 1) / ((j : ℝ) * (2 * (j : ℝ) - (N : ℝ))) * (j : ℝ) =
        ((N : ℝ) - (j : ℝ) - 1) / (2 * (j : ℝ) - (N : ℝ)) := by
      field_simp [hj_pos.ne', h2j_N.ne']
    rw [hmul1]
    have hmul2 : (2 * (j : ℝ) - (N : ℝ)) * (1 + ((N : ℝ) - (j : ℝ) - 1) / (2 * (j : ℝ) - (N : ℝ))) =
        (2 * (j : ℝ) - (N : ℝ)) + ((N : ℝ) - (j : ℝ) - 1) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ h2j_N.ne']
    rw [hmul2]
    ring
  have hHj : H_func N j (j : ℝ) = 2 * (j : ℝ) - (N : ℝ) := by
    unfold H_func
    have hj_sub : (j : ℝ) - 1 ≠ 0 := by linarith
    have : 2 * (j : ℝ) - (j : ℝ) - 1 = (j : ℝ) - 1 := by ring
    rw [this]
    field_simp [hj_sub]
    ring
  have hHj1 : H_func N (j + 1) (j : ℝ) = H_func N j (j : ℝ) := by
    have h1 : 2 * (j : ℝ) - (j : ℝ) - 1 ≠ 0 := by linarith
    have h2 : 2 * ((j : ℝ) + 1) - (j : ℝ) - 1 ≠ 0 := by linarith
    have hid := adjacent_peak_switch_identity N j (j : ℝ) h1 h2
    simp only [sub_self, mul_zero, zero_div] at hid
    linarith
  have hFj : F_func N j (j : ℝ) (alpha_crit N j) = 2 := by
    have hdiff := F_sub_two_eq N j (j : ℝ) (alpha_crit N j) (by omega) (by omega) hj_gt1 hα_nonneg (by linarith)
    rw [hHj, hh_val, sub_self, mul_zero, zero_div] at hdiff
    linarith
  have hFj1 : F_func N (j + 1) (j : ℝ) (alpha_crit N j) = 2 := by
    have hdiff := F_sub_two_eq N (j + 1) (j : ℝ) (alpha_crit N j) (by omega) hj_hi hj_gt1 hα_nonneg
      (by push_cast; linarith)
    rw [hHj1, hHj, hh_val, sub_self, mul_zero, zero_div] at hdiff
    linarith
  refine ⟨hFj, hFj1, ?_⟩
  intro m hm1 hmN
  by_cases h2m : 2 * (m : ℝ) ≤ (j : ℝ) + 1
  · have hgt := F_gt_two_of_le N m (j : ℝ) (alpha_crit N j) hm1 hmN hj_gt1 hα_nonneg h2m
    refine ⟨hgt.le, ⟨fun heq => by linarith, ?_⟩⟩
    rintro (rfl | rfl)
    · linarith
    · push_cast at h2m; linarith
  · push Not at h2m
    have hdiff := F_sub_two_eq N m (j : ℝ) (alpha_crit N j) hm1 hmN hj_gt1 hα_nonneg h2m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h1aq : 0 < 1 + alpha_crit N j * (j : ℝ) := by nlinarith
    have hh_pos : 0 < h_func (j : ℝ) (alpha_crit N j) := div_pos (by linarith) h1aq
    have hN_m : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      linarith
    have hden_pos : 0 < (m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func (j : ℝ) (alpha_crit N j)) := by
      nlinarith
    have h2m_pos : 0 < 2 * (m : ℝ) - (j : ℝ) - 1 := by linarith
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · have hchain := (H_chain_le_of_lt N (j : ℝ) m j hj_gt1 h2m (le_refl _) hlt.le).2 hlt
      have hpos : 0 < F_func N m (j : ℝ) (alpha_crit N j) - 2 := by
        rw [hdiff]
        apply div_pos (mul_pos h2m_pos (by linarith)) hden_pos
      refine ⟨by linarith, ⟨fun heq => by linarith, fun h => by rcases h with rfl | rfl <;> omega⟩⟩
    · exact ⟨le_of_eq hFj.symm, ⟨fun _ => Or.inl rfl, fun _ => hFj⟩⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt1
      · exact ⟨le_of_eq hFj1.symm, ⟨fun _ => Or.inr rfl, fun _ => hFj1⟩⟩
      · have hchain := (H_chain_ge_of_gt N (j : ℝ) (j + 1) m hj_gt1 (by push_cast; linarith)
          (by push_cast; linarith) hgt1.le).2 hgt1
        have hpos : 0 < F_func N m (j : ℝ) (alpha_crit N j) - 2 := by
          rw [hdiff]
          apply div_pos (mul_pos h2m_pos (by linarith)) hden_pos
        refine ⟨by linarith, ⟨fun heq => by linarith, fun h => by rcases h with rfl | rfl <;> omega⟩⟩

theorem non_integer_unique_peak
    (N j : ℕ) (q α : ℝ)
    (_hN : 3 ≤ N) (hj_lo : 1 ≤ j) (hj_hi : j + 1 ≤ N)
    (hq_lo : (j : ℝ) < q) (hq_hi : q < (j : ℝ) + 1) (hα : 0 ≤ α)
    (hroot : F_func N (j + 1) q α = 2) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N → m ≠ j + 1 → 2 < F_func N m q α := by
  have hq : 1 < q := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
    linarith
  have h2j1 : q + 1 < 2 * ((j : ℝ) + 1) := by linarith
  have hj1_pos : 1 ≤ j + 1 := by omega
  have hF_j1 := F_sub_two_eq N (j + 1) q α hj1_pos hj_hi hq hα (by push_cast; exact h2j1)
  have hj1_cast : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have h1aq : 0 < 1 + α * q := by nlinarith
  have hh_pos : 0 < h_func q α := div_pos (by linarith) h1aq
  have hN_j1 : (0 : ℝ) ≤ (N : ℝ) - ((j + 1 : ℕ) : ℝ) := by
    have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj_hi
    linarith
  have hden_j1 : 0 < ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - ((j + 1 : ℕ) : ℝ) + h_func q α) := by
    nlinarith
  have h2j1_pos : 0 < 2 * ((j + 1 : ℕ) : ℝ) - q - 1 := by push_cast; linarith
  have hh_eq : H_func N (j + 1) q = h_func q α := by
    rw [hroot, sub_self] at hF_j1
    have hnum : (2 * ((j + 1 : ℕ) : ℝ) - q - 1) * (H_func N (j + 1) q - h_func q α) = 0 := by
      exact (div_eq_zero_iff.mp hF_j1.symm).resolve_right hden_j1.ne'
    rcases mul_eq_zero.mp hnum with h0 | h0
    · linarith
    · linarith
  intro m hm1 hmN hne
  by_cases h2m : 2 * (m : ℝ) ≤ q + 1
  · exact F_gt_two_of_le N m q α hm1 hmN hq hα h2m
  · push Not at h2m
    have hdiff := F_sub_two_eq N m q α hm1 hmN hq hα h2m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hN_m : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      linarith
    have hden : 0 < (m : ℝ) * ((N : ℝ) - (m : ℝ) + h_func q α) := by nlinarith
    have h2m_pos : 0 < 2 * (m : ℝ) - q - 1 := by linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmj : m ≤ j := Nat.lt_succ_iff.mp hlt
      have hmj_r : (m : ℝ) ≤ q := by
        have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
        linarith
      have hc := H_chain_le_of_lt N q m j hq h2m hq_lo.le hmj
      have hstep : H_func N (j + 1) q < H_func N j q := by
        have h2j : q + 1 < 2 * (j : ℝ) := by
          have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
          linarith
        exact H_strict_anti_below N j q hq h2j hq_lo
      have hh_lt : h_func q α < H_func N m q := by linarith [hc.1]
      have hpos : 0 < F_func N m q α - 2 := by
        rw [hdiff]
        exact div_pos (mul_pos h2m_pos (by linarith)) hden
      linarith
    · have hj1m : j + 1 < m := hgt
      have hc := (H_chain_ge_of_gt N q (j + 1) m hq (by push_cast; exact hq_hi)
        (by push_cast; exact h2j1) hj1m.le).2 hj1m
      have hh_lt : h_func q α < H_func N m q := by linarith
      have hpos : 0 < F_func N m q α - 2 := by
        rw [hdiff]
        exact div_pos (mul_pos h2m_pos (by linarith)) hden
      linarith

end
end RobinOpial
