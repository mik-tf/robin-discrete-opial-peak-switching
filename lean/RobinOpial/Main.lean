import RobinOpial.SignFolding
import RobinOpial.PrefixInversion
import RobinOpial.CauchySquare
import RobinOpial.PeakSwitch

namespace RobinOpial
noncomputable section

private lemma nonneg_of_posInc_zero (N : ℕ) (v : Fin (N + 1) → ℝ)
    (hv0 : v 0 = 0) (hvnonneg : ∀ k : Fin (N + 1), 0 ≤ v k)
    (hcard0 : (Finset.univ.filter (fun k : Fin N => 0 < posInc N v k)).card = 0) :
    ∀ k : Fin (N + 1), v k = 0 := by
  have hall : ∀ k : Fin N, v (Fin.succ k) ≤ v (Fin.castSucc k) := by
    intro k
    have hk : ¬ 0 < posInc N v k := by
      intro hp
      have hmem : k ∈ Finset.univ.filter (fun k : Fin N => 0 < posInc N v k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [Finset.card_eq_zero.mp hcard0] at hmem
      exact Finset.notMem_empty _ hmem
    unfold posInc at hk
    linarith [le_max_left (v (Fin.succ k) - v (Fin.castSucc k)) 0]
  intro k
  obtain ⟨i, hi⟩ := k
  have hle0 : ∀ j : ℕ, ∀ hj : j ≤ N, v ⟨j, Nat.lt_succ_of_le hj⟩ ≤ 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      change v 0 ≤ 0
      rw [hv0]
    | succ j ih =>
      intro hj
      have hj' : j < N := Nat.lt_of_succ_le hj
      have hstep := hall ⟨j, hj'⟩
      have hprev := ih hj'.le
      change v ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤ v ⟨j, Nat.lt_succ_of_le hj'.le⟩ at hstep
      linarith
  exact le_antisymm (hle0 i (Nat.lt_succ_iff.mp hi)) (hvnonneg ⟨i, hi⟩)

private lemma invSum_nonneg (N : ℕ) (v : Fin (N + 1) → ℝ) : 0 ≤ invSum N v := by
  unfold invSum
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact le_refl 0

theorem universal_upper_bound
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (_hN : 1 ≤ N) (hu0 : u 0 = 0) (hq : 1 < q) (hα : 0 ≤ α)
    (hF : ∀ m : ℕ, 1 ≤ m → m ≤ N → 2 ≤ F_func N m q α) :
    R_opial N u ≤ (q / 2) * (E_opial N u + α * (u (Fin.last N)) ^ 2) := by
  let v : Fin (N + 1) → ℝ := fun k => |u k|
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hvnonneg : ∀ k : Fin (N + 1), 0 ≤ v k := fun k => abs_nonneg (u k)
  have hfold := sign_folding_dominates N u q α hq hα
  set S_pos := Finset.univ.filter (fun k : Fin N => 0 < posInc N v k)
  set m := S_pos.card
  have hmN : m ≤ N := by
    calc m ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := Fintype.card_fin N
  have hv_bound : 2 * R_opial N v - q * (E_opial N v + α * (v (Fin.last N)) ^ 2) ≤ 0 := by
    by_cases hm0 : m = 0
    · have hv_zero := nonneg_of_posInc_zero N v hv0 hvnonneg hm0
      have hR0 : R_opial N v = 0 := by
        unfold R_opial
        apply Finset.sum_eq_zero
        intro k _
        simp [hv_zero]
      have hE0 : E_opial N v = 0 := by
        unfold E_opial
        apply Finset.sum_eq_zero
        intro k _
        simp [hv_zero]
      rw [hR0, hE0, hv_zero (Fin.last N)]
      simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hcs := cauchy_square_completion_bound N m v q α hm1 hmN hv0 hvnonneg hq hα rfl
      have hF_m := hF m hm1 hmN
      have h2F : 2 - F_func N m q α ≤ 0 := by linarith
      have hP2 : 0 ≤ (P_tot N v) ^ 2 := sq_nonneg _
      have hinv := invSum_nonneg N v
      nlinarith
  linarith

private lemma R_opial_scale (N : ℕ) (c : ℝ) (s : Fin (N + 1) → ℝ) :
    R_opial N (fun k => c * s k) = c ^ 2 * R_opial N s := by
  unfold R_opial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hsub : c * s (Fin.succ k) - c * s (Fin.castSucc k) =
      c * (s (Fin.succ k) - s (Fin.castSucc k)) := by ring
  rw [hsub, abs_mul, abs_mul]
  have hsq : |c| * |c| = c ^ 2 := by rw [← sq, sq_abs]
  calc |c| * |s (Fin.castSucc k)| * (|c| * |s (Fin.succ k) - s (Fin.castSucc k)|)
      = (|c| * |c|) * (|s (Fin.castSucc k)| * |s (Fin.succ k) - s (Fin.castSucc k)|) := by ring
    _ = c ^ 2 * (|s (Fin.castSucc k)| * |s (Fin.succ k) - s (Fin.castSucc k)|) := by rw [hsq]

private lemma E_opial_scale (N : ℕ) (c : ℝ) (s : Fin (N + 1) → ℝ) :
    E_opial N (fun k => c * s k) = c ^ 2 * E_opial N s := by
  unfold E_opial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma attainingSeq_nonneg (N m : ℕ) (t : ℝ) (hm1 : 1 ≤ m) (_hmN : m ≤ N)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : Fin (N + 1)) :
    0 ≤ attainingSeq N m t k := by
  unfold attainingSeq
  split_ifs with h
  · positivity
  · have hkN : ((k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hm_lt : (m : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_not_le h
    have hNm_pos : 0 < (N : ℝ) - (m : ℝ) := by linarith
    have hfrac : (((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) ≤ 1 := by
      rw [div_le_one hNm_pos]
      linarith
    have h1t : 0 ≤ 1 - t := by linarith
    have hmul : (1 - t) * (((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) =
        (1 - t) * ((((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) := mul_div_assoc _ _ _
    rw [hmul]
    nlinarith

private lemma attainingSeq_step_pos (N m : ℕ) (t : ℝ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (ht1 : t ≤ 1) (k : Fin N) :
    posInc N (attainingSeq N m t) k =
      if (k : ℕ) < m then 1 / (m : ℝ) else 0 := by
  unfold posInc attainingSeq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  by_cases hlt : (k : ℕ) < m
  · have h1 : (k : ℕ) ≤ m := hlt.le
    have h2 : (k : ℕ) + 1 ≤ m := hlt
    simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, hlt, ↓reduceIte]
    have hdiff : (((k : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [hdiff, max_eq_left (by positivity)]
  · have hge : m ≤ (k : ℕ) := Nat.le_of_not_lt hlt
    have h2 : ¬ ((k : ℕ) + 1 ≤ m) := by omega
    have hNm_pos : 0 < (N : ℝ) - (m : ℝ) := by
      have hkN : (k : ℕ) < N := k.isLt
      have : (m : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hge hkN
      linarith
    simp only [Fin.val_castSucc, Fin.val_succ, hlt, h2, ↓reduceIte]
    split_ifs with h1
    · have hkm : (k : ℕ) = m := le_antisymm h1 hge
      rw [hkm]
      have hdiff : 1 - (1 - t) * ((((m : ℕ) + 1 : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) -
          ((m : ℝ) / (m : ℝ)) = -(1 - t) / ((N : ℝ) - (m : ℝ)) := by
        push_cast; field_simp [hm_pos.ne', hNm_pos.ne']; ring
      rw [hdiff]
      apply max_eq_right
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNm_pos.le
    · have hdiff : (1 - (1 - t) * ((((k : ℕ) + 1 : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) -
          (1 - (1 - t) * (((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) =
          -(1 - t) / ((N : ℝ) - (m : ℝ)) := by
        push_cast; field_simp [hNm_pos.ne']; ring
      rw [hdiff]
      apply max_eq_right
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNm_pos.le

private lemma attainingSeq_step_neg (N m : ℕ) (t : ℝ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (ht1 : t ≤ 1) (k : Fin N) :
    negDec N (attainingSeq N m t) k =
      if m ≤ (k : ℕ) then (1 - t) / ((N : ℝ) - (m : ℝ)) else 0 := by
  unfold negDec attainingSeq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  by_cases hlt : (k : ℕ) < m
  · have h1 : (k : ℕ) ≤ m := hlt.le
    have h2 : (k : ℕ) + 1 ≤ m := hlt
    have hge : ¬ (m ≤ (k : ℕ)) := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, hge, ↓reduceIte]
    have hdiff : -((((k : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ)) = -(1 / (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [hdiff]
    apply max_eq_right
    linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  · have hge : m ≤ (k : ℕ) := Nat.le_of_not_lt hlt
    have h2 : ¬ ((k : ℕ) + 1 ≤ m) := by omega
    have hNm_pos : 0 < (N : ℝ) - (m : ℝ) := by
      have hkN : (k : ℕ) < N := k.isLt
      have : (m : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hge hkN
      linarith
    simp only [Fin.val_castSucc, Fin.val_succ, hge, h2, ↓reduceIte]
    split_ifs with h1
    · have hkm : (k : ℕ) = m := le_antisymm h1 hge
      rw [hkm]
      have hdiff : -(1 - (1 - t) * ((((m : ℕ) + 1 : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) -
          ((m : ℝ) / (m : ℝ))) = (1 - t) / ((N : ℝ) - (m : ℝ)) := by
        push_cast; field_simp [hm_pos.ne', hNm_pos.ne']; ring
      rw [hdiff, max_eq_left (div_nonneg (by linarith) hNm_pos.le)]
    · have hdiff : -((1 - (1 - t) * ((((k : ℕ) + 1 : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) -
          (1 - (1 - t) * (((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)))) =
          (1 - t) / ((N : ℝ) - (m : ℝ)) := by
        push_cast; field_simp [hNm_pos.ne']; ring
      rw [hdiff, max_eq_left (div_nonneg (by linarith) hNm_pos.le)]

theorem attaining_equality
    (N m : ℕ) (q α c : ℝ)
    (_hN : 3 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : 1 < q) (hα : 0 ≤ α)
    (hF : F_func N m q α = 2) :
    w_opt N m q α c 0 = 0 ∧
      R_opial N (w_opt N m q α c) =
        (q / 2) * (E_opial N (w_opt N m q α c) + α * (w_opt N m q α c (Fin.last N)) ^ 2) := by
  change (let t := t_opt N m q α
    let w : Fin (N + 1) → ℝ := fun k => c * attainingSeq N m t k
    w 0 = 0 ∧ R_opial N w = (q / 2) * (E_opial N w + α * (w (Fin.last N)) ^ 2))
  dsimp only
  set t : ℝ := t_opt N m q α
  let s : Fin (N + 1) → ℝ := attainingSeq N m t
  let w : Fin (N + 1) → ℝ := fun k => c * s k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h1aq : 0 < 1 + α * q := by nlinarith
  have hh_pos : 0 < h_func q α := div_pos (by linarith) h1aq
  have ht0 : 0 ≤ t := by
    dsimp [t]; unfold t_opt; split_ifs with h
    · norm_num
    · have : 0 < (N : ℝ) - (m : ℝ) := by
        have : m < N := lt_of_le_of_ne hmN h
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
        linarith
      positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]; unfold t_opt; split_ifs with h
    · norm_num
    · have hNm : 0 < (N : ℝ) - (m : ℝ) := by
        have : m < N := lt_of_le_of_ne hmN h
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
        linarith
      rw [div_le_one (by linarith)]
      linarith
  have hs0 : s 0 = 0 := by
    simp [s, attainingSeq]
  have hw0 : w 0 = 0 := by simp [w, hs0]
  refine ⟨hw0, ?_⟩
  have hs_nonneg : ∀ k : Fin (N + 1), 0 ≤ s k := attainingSeq_nonneg N m t hm1 hmN ht0 ht1
  have hs_last : s (Fin.last N) = t := by
    unfold s attainingSeq
    simp only [Fin.val_last]
    by_cases h : N ≤ m
    · have hNm : m = N := le_antisymm hmN h
      have ht_eq : t = 1 := by simp [t, t_opt, hNm]
      rw [ht_eq]
      simp only [h, ↓reduceIte]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [hNm]
      exact div_self hN0
    · simp only [h, ↓reduceIte]
      have hNm_ne : (N : ℝ) - (m : ℝ) ≠ 0 := by
        have : m < N := lt_of_not_ge h
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
        linarith
      field_simp [hNm_ne]
      ring
  have hP : P_tot N s = 1 := by
    rw [P_tot]
    have hcongr : Finset.sum (Finset.univ : Finset (Fin N)) (posInc N s) =
        Finset.sum (Finset.univ : Finset (Fin N)) (fun k => if (k : ℕ) < m then 1 / (m : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      exact attainingSeq_step_pos N m t hm1 hmN ht1 k
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun x : ℕ => if x < m then 1 / (m : ℝ) else 0) N,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.filter (fun x : ℕ => x < m) (Finset.range N)).card = m := by
      have hfilt : Finset.filter (fun x : ℕ => x < m) (Finset.range N) = Finset.range m := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    rw [hcard]
    field_simp [hm_pos.ne']
  have hU : U_sum N s = 1 / (m : ℝ) := by
    rw [U_sum]
    have hcongr : Finset.sum (Finset.univ : Finset (Fin N)) (fun k => (posInc N s k) ^ 2) =
        Finset.sum (Finset.univ : Finset (Fin N))
          (fun k => if (k : ℕ) < m then (1 / (m : ℝ)) ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [attainingSeq_step_pos N m t hm1 hmN ht1 k]
      split_ifs <;> simp
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun x : ℕ => if x < m then (1 / (m : ℝ)) ^ 2 else 0) N,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.filter (fun x : ℕ => x < m) (Finset.range N)).card = m := by
      have hfilt : Finset.filter (fun x : ℕ => x < m) (Finset.range N) = Finset.range m := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    rw [hcard]
    field_simp [hm_pos.ne']
  have hV : V_sum N s = if m = N then 0 else (1 - t) ^ 2 / ((N : ℝ) - (m : ℝ)) := by
    rw [V_sum]
    have hcongr : Finset.sum (Finset.univ : Finset (Fin N)) (fun k => (negDec N s k) ^ 2) =
        Finset.sum (Finset.univ : Finset (Fin N))
          (fun k => if m ≤ (k : ℕ) then ((1 - t) / ((N : ℝ) - (m : ℝ))) ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [attainingSeq_step_neg N m t hm1 hmN ht1 k]
      split_ifs <;> simp
    rw [hcongr, Fin.sum_univ_eq_sum_range
          (fun x : ℕ => if m ≤ x then ((1 - t) / ((N : ℝ) - (m : ℝ))) ^ 2 else 0) N,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.filter (fun x : ℕ => m ≤ x) (Finset.range N)).card = N - m := by
      have hfilt : Finset.filter (fun x : ℕ => m ≤ x) (Finset.range N) = Finset.Ico m N := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]
    rw [hcard]
    by_cases hmN_eq : m = N
    · simp only [hmN_eq, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul]
    · simp only [hmN_eq, ↓reduceIte, Nat.cast_sub hmN]
      have hNm_pos : 0 < (N : ℝ) - (m : ℝ) := by
        have : m < N := lt_of_le_of_ne hmN hmN_eq
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
        linarith
      field_simp [hNm_pos.ne']
  have hInv : invSum N s = 0 := by
    unfold invSum
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hij
    · rw [attainingSeq_step_neg N m t hm1 hmN ht1 i, attainingSeq_step_pos N m t hm1 hmN ht1 j]
      split_ifs with hi hj
      · exfalso; have hij' : (i : ℕ) < (j : ℕ) := hij; omega
      · simp
      · simp
      · simp
    · rfl
  have hR := prefix_sum_inversion_identity N s hs0 hs_nonneg
  have hE := E_eq_U_add_V N s
  have hs_eq : 2 * R_opial N s = q * (E_opial N s + α * (s (Fin.last N)) ^ 2) := by
    rw [hR, hE, hP, hU, hV, hInv, hs_last]
    by_cases hmN_eq : m = N
    · have ht_eq : t = 1 := by simp [t, t_opt, hmN_eq]
      simp only [hmN_eq, ↓reduceIte]
      rw [ht_eq]
      have hFN : F_func N m q α = (q + 1) / (N : ℝ) + (1 + α * q) := by
        rw [hmN_eq]
        unfold F_func h_func
        have hq1 : q - 1 ≠ 0 := by linarith
        field_simp [h1aq.ne', hq1]
        ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [hFN] at hF
      field_simp [hN_pos.ne'] at hF ⊢
      linarith
    · have ht_eq : t = h_func q α / ((N : ℝ) - (m : ℝ) + h_func q α) := by
        simp [t, t_opt, hmN_eq]
      have hNm_pos : 0 < (N : ℝ) - (m : ℝ) := by
        have : m < N := lt_of_le_of_ne hmN hmN_eq
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
        linarith
      have hden : 0 < (N : ℝ) - (m : ℝ) + h_func q α := by linarith
      simp only [hmN_eq, ↓reduceIte]
      rw [ht_eq]
      unfold F_func h_func at hF
      unfold h_func
      field_simp [hm_pos.ne', hNm_pos.ne', h1aq.ne', hden.ne'] at hF ⊢
      nlinarith
  have hw_last : (w (Fin.last N)) ^ 2 = c ^ 2 * (s (Fin.last N)) ^ 2 := by
    dsimp [w]; ring
  have hs_eq' : R_opial N s = (q / 2) * (E_opial N s + α * (s (Fin.last N)) ^ 2) := by linarith
  rw [R_opial_scale, E_opial_scale, hw_last, hs_eq']
  ring

end
end RobinOpial
