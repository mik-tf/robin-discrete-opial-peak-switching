import RobinOpial.Defs

namespace RobinOpial
noncomputable section

private lemma edge_fold_gain (x y q : ℝ) (hq : 1 < q) :
    2 * |x| * |y - x| - q * (y - x) ^ 2 ≤
      2 * |x| * |(|y| - |x|)| - q * (|y| - |x|) ^ 2 := by
  by_cases hxy : 0 ≤ x * y
  · have habs : |y - x| = |(|y| - |x|)| := by
      rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      · have : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hy.le
        have h0 : x * y = 0 := le_antisymm this hxy
        rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
      · have : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le hy
        have h0 : x * y = 0 := le_antisymm this hxy
        rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
      · rw [abs_of_neg hx, abs_of_neg hy]
        have : -y - -x = -(y - x) := by ring
        rw [this, abs_neg]
    have hsq : (y - x) ^ 2 = (|y| - |x|) ^ 2 := by
      have : (y - x) ^ 2 = |y - x| ^ 2 := (sq_abs _).symm
      have : (|y| - |x|) ^ 2 = |(|y| - |x|)| ^ 2 := (sq_abs _).symm
      rw [‹(y - x) ^ 2 = |y - x| ^ 2›, ‹(|y| - |x|) ^ 2 = |(|y| - |x|)| ^ 2›, habs]
    rw [habs, hsq]
  · push Not at hxy
    have hx_ne : x ≠ 0 := by intro hx; rw [hx, zero_mul] at hxy; exact lt_irrefl 0 hxy
    have hy_ne : y ≠ 0 := by intro hy; rw [hy, mul_zero] at hxy; exact lt_irrefl 0 hxy
    have hdiff : |y - x| = |x| + |y| := by
      rcases lt_or_gt_of_ne hx_ne with hx | hx
      · have hy : 0 < y := by nlinarith
        rw [abs_of_neg hx, abs_of_pos hy, abs_of_pos (by linarith)]
        ring
      · have hy : y < 0 := by nlinarith
        rw [abs_of_pos hx, abs_of_neg hy, abs_of_neg (by linarith)]
        ring
    have hsq1 : (y - x) ^ 2 = (|x| + |y|) ^ 2 := by
      rw [← sq_abs (y - x), hdiff]
    have hsq2 : (|y| - |x|) ^ 2 = |x| ^ 2 - 2 * |x| * |y| + |y| ^ 2 := by ring
    have h1 : |(|y| - |x|)| ≤ |x| + |y| := by
      rcases le_total |x| |y| with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [abs_nonneg x]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [abs_nonneg y]
    have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
    have hy_pos : 0 < |y| := abs_pos.mpr hy_ne
    have hmin : 2 * |x| * |(|y| - |x|)| - 2 * |x| * (|x| + |y|) ≥ -4 * |x| * |y| := by
      rcases le_total |x| |y| with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        nlinarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        nlinarith
    rw [hdiff, hsq1]
    nlinarith [mul_pos hx_pos hy_pos]

private lemma edge_fold_strict (x y q : ℝ) (hq : 1 < q) (hxy : x * y < 0) :
    2 * |x| * |y - x| - q * (y - x) ^ 2 <
      2 * |x| * |(|y| - |x|)| - q * (|y| - |x|) ^ 2 := by
  have hx_ne : x ≠ 0 := by intro hx; rw [hx, zero_mul] at hxy; exact lt_irrefl 0 hxy
  have hy_ne : y ≠ 0 := by intro hy; rw [hy, mul_zero] at hxy; exact lt_irrefl 0 hxy
  have hdiff : |y - x| = |x| + |y| := by
    rcases lt_or_gt_of_ne hx_ne with hx | hx
    · have hy : 0 < y := by nlinarith
      rw [abs_of_neg hx, abs_of_pos hy, abs_of_pos (by linarith)]
      ring
    · have hy : y < 0 := by nlinarith
      rw [abs_of_pos hx, abs_of_neg hy, abs_of_neg (by linarith)]
      ring
  have hsq1 : (y - x) ^ 2 = (|x| + |y|) ^ 2 := by rw [← sq_abs (y - x), hdiff]
  have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
  have hy_pos : 0 < |y| := abs_pos.mpr hy_ne
  have hmin : 2 * |x| * |(|y| - |x|)| - 2 * |x| * (|x| + |y|) ≥ -4 * |x| * |y| := by
    rcases le_total |x| |y| with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; nlinarith
  rw [hdiff, hsq1]
  nlinarith [mul_pos hx_pos hy_pos]

theorem sign_folding_dominates
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hq : 1 < q) (hα : 0 ≤ α) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) ≤
      2 * R_opial N (fun k => |u k|) -
        q * (E_opial N (fun k => |u k|) + α * (|u (Fin.last N)|) ^ 2) := by
  have hlast : (|u (Fin.last N)|) ^ 2 = (u (Fin.last N)) ^ 2 := sq_abs _
  rw [hlast]
  have hsum :
      Finset.sum (Finset.univ : Finset (Fin N))
        (fun k => 2 * |u (Fin.castSucc k)| * |u (Fin.succ k) - u (Fin.castSucc k)| -
          q * (u (Fin.succ k) - u (Fin.castSucc k)) ^ 2) ≤
      Finset.sum (Finset.univ : Finset (Fin N))
        (fun k => 2 * |(|u (Fin.castSucc k)|)| * |(|u (Fin.succ k)| - |u (Fin.castSucc k)|)| -
          q * (|u (Fin.succ k)| - |u (Fin.castSucc k)|) ^ 2) := by
    apply Finset.sum_le_sum
    intro k _
    rw [abs_abs]
    exact edge_fold_gain (u (Fin.castSucc k)) (u (Fin.succ k)) q hq
  simp only [R_opial, E_opial, mul_add, Finset.mul_sum, mul_assoc, abs_abs] at *
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linarith

theorem sign_folding_strict_on_crossing
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hq : 1 < q) (hα : 0 ≤ α)
    (hcross : ∃ k : Fin N, u (Fin.castSucc k) * u (Fin.succ k) < 0) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) <
      2 * R_opial N (fun k => |u k|) -
        q * (E_opial N (fun k => |u k|) + α * (|u (Fin.last N)|) ^ 2) := by
  have hlast : (|u (Fin.last N)|) ^ 2 = (u (Fin.last N)) ^ 2 := sq_abs _
  rw [hlast]
  rcases hcross with ⟨k₀, hk₀⟩
  have hsum :
      Finset.sum (Finset.univ : Finset (Fin N))
        (fun k => 2 * |u (Fin.castSucc k)| * |u (Fin.succ k) - u (Fin.castSucc k)| -
          q * (u (Fin.succ k) - u (Fin.castSucc k)) ^ 2) <
      Finset.sum (Finset.univ : Finset (Fin N))
        (fun k => 2 * |(|u (Fin.castSucc k)|)| * |(|u (Fin.succ k)| - |u (Fin.castSucc k)|)| -
          q * (|u (Fin.succ k)| - |u (Fin.castSucc k)|) ^ 2) := by
    apply Finset.sum_lt_sum
    · intro k _
      rw [abs_abs]
      exact edge_fold_gain (u (Fin.castSucc k)) (u (Fin.succ k)) q hq
    · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
      rw [abs_abs]
      exact edge_fold_strict (u (Fin.castSucc k₀)) (u (Fin.succ k₀)) q hq hk₀
  simp only [R_opial, E_opial, mul_add, Finset.mul_sum, mul_assoc, abs_abs] at *
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linarith

end
end RobinOpial
