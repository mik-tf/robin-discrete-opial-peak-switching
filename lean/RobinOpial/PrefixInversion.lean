import RobinOpial.Defs

namespace RobinOpial
noncomputable section

private lemma pos_neg_parts_mul (d : ℝ) : max d 0 * max (-d) 0 = 0 := by
  rcases le_total d 0 with h | h
  · simp [max_eq_right h]
  · have : -d ≤ 0 := by linarith
    simp [max_eq_right this]

private lemma abs_eq_pos_add_neg (d : ℝ) : |d| = max d 0 + max (-d) 0 := by
  rcases le_total d 0 with h | h
  · have : 0 ≤ -d := by linarith
    rw [abs_of_nonpos h, max_eq_right h, max_eq_left this]; ring
  · have : -d ≤ 0 := by linarith
    rw [abs_of_nonneg h, max_eq_left h, max_eq_right this]; ring

private lemma sub_eq_pos_sub_neg (d : ℝ) : d = max d 0 - max (-d) 0 := by
  rcases le_total d 0 with h | h
  · have : 0 ≤ -d := by linarith
    rw [max_eq_right h, max_eq_left this]; ring
  · have : -d ≤ 0 := by linarith
    rw [max_eq_left h, max_eq_right this]; ring

private lemma sq_eq_pos_sq_add_neg_sq (d : ℝ) : d ^ 2 = (max d 0) ^ 2 + (max (-d) 0) ^ 2 := by
  rcases le_total d 0 with h | h
  · have : 0 ≤ -d := by linarith
    rw [max_eq_right h, max_eq_left this]; ring
  · have : -d ≤ 0 := by linarith
    rw [max_eq_left h, max_eq_right this]; ring

private lemma range_prefix_diff (s : ℕ → ℝ) (hs0 : s 0 = 0) :
    ∀ n : ℕ, s n =
      Finset.sum (Finset.range n) (fun k => max (s (k + 1) - s k) 0) -
      Finset.sum (Finset.range n) (fun k => max (-(s (k + 1) - s k)) 0) := by
  intro n
  induction n with
  | zero => simp [hs0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hd := sub_eq_pos_sub_neg (s (n + 1) - s n)
    linarith

private lemma double_sum_range_succ (p d : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun i =>
      Finset.sum (Finset.range (n + 1)) (fun j => if i < j then d i * p j else 0)) =
    Finset.sum (Finset.range n) (fun i =>
      Finset.sum (Finset.range n) (fun j => if i < j then d i * p j else 0)) +
    (Finset.sum (Finset.range n) d) * p n := by
  rw [Finset.sum_range_succ]
  have h0 : Finset.sum (Finset.range (n + 1)) (fun j => if n < j then d n * p j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    simp [Nat.not_lt.mpr (Nat.le_of_lt_succ hj)]
  rw [h0, add_zero]
  have h1 : ∀ i ∈ Finset.range n,
      Finset.sum (Finset.range (n + 1)) (fun j => if i < j then d i * p j else 0) =
      Finset.sum (Finset.range n) (fun j => if i < j then d i * p j else 0) + d i * p n := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_range_succ, if_pos hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma range_inversion_id (s : ℕ → ℝ) (hs0 : s 0 = 0) :
    ∀ n : ℕ,
      2 * Finset.sum (Finset.range n) (fun k =>
        s k * (max (s (k + 1) - s k) 0 + max (-(s (k + 1) - s k)) 0)) =
        2 * (Finset.sum (Finset.range n) (fun k => max (s (k + 1) - s k) 0)) ^ 2 - (s n) ^ 2 -
        Finset.sum (Finset.range n) (fun k => (max (s (k + 1) - s k) 0) ^ 2) +
        Finset.sum (Finset.range n) (fun k => (max (-(s (k + 1) - s k)) 0) ^ 2) -
        4 * Finset.sum (Finset.range n) (fun i =>
          Finset.sum (Finset.range n) (fun j =>
            if i < j then max (-(s (i + 1) - s i)) 0 * max (s (j + 1) - s j) 0 else 0)) := by
  intro n
  induction n with
  | zero => simp [hs0]
  | succ n ih =>
    have hsn : s n = Finset.sum (Finset.range n) (fun k => max (s (k + 1) - s k) 0) -
        Finset.sum (Finset.range n) (fun k => max (-(s (k + 1) - s k)) 0) :=
      range_prefix_diff s hs0 n
    have hstep : s (n + 1) = s n + max (s (n + 1) - s n) 0 - max (-(s (n + 1) - s n)) 0 := by
      have := sub_eq_pos_sub_neg (s (n + 1) - s n)
      linarith
    have hmul : max (s (n + 1) - s n) 0 * max (-(s (n + 1) - s n)) 0 = 0 :=
      pos_neg_parts_mul (s (n + 1) - s n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, double_sum_range_succ]
    have hs_sq : (s (n + 1)) ^ 2 = (s n + max (s (n + 1) - s n) 0 - max (-(s (n + 1) - s n)) 0) ^ 2 :=
      congrArg (· ^ 2) hstep
    rw [hs_sq]
    linear_combination ih + 4 * max (s (n + 1) - s n) 0 * hsn - 2 * hmul

theorem prefix_sum_inversion_identity
    (N : ℕ) (u : Fin (N + 1) → ℝ)
    (hu0 : u 0 = 0) (hunonneg : ∀ k : Fin (N + 1), 0 ≤ u k) :
    2 * R_opial N u =
      2 * (P_tot N u) ^ 2 - (u (Fin.last N)) ^ 2 - U_sum N u + V_sum N u - 4 * invSum N u := by
  let s : ℕ → ℝ := fun k => if hk : k ≤ N then u ⟨k, Nat.lt_succ_of_le hk⟩ else u (Fin.last N)
  have hs0 : s 0 = 0 := by simp [s, hu0]
  have hslast : s N = u (Fin.last N) := by
    dsimp only [s]; rw [dif_pos (le_refl N)]; rfl
  have hs_range : ∀ k : Fin N, s k = u (Fin.castSucc k) := by
    intro k; dsimp only [s]; rw [dif_pos (Nat.le_of_lt k.isLt)]; rfl
  have hs_succ : ∀ k : Fin N, s (k + 1) = u (Fin.succ k) := by
    intro k; dsimp only [s]; rw [dif_pos (Nat.succ_le_of_lt k.isLt)]; rfl
  have hid := range_inversion_id s hs0 N
  have hR : R_opial N u =
      Finset.sum (Finset.range N) (fun k =>
        s k * (max (s (k + 1) - s k) 0 + max (-(s (k + 1) - s k)) 0)) := by
    rw [R_opial, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs_range k, hs_succ k, abs_of_nonneg (hunonneg (Fin.castSucc k)), abs_eq_pos_add_neg]
  have hP : P_tot N u = Finset.sum (Finset.range N) (fun k => max (s (k + 1) - s k) 0) := by
    rw [P_tot, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [posInc, hs_range k, hs_succ k]
  have hU : U_sum N u = Finset.sum (Finset.range N) (fun k => (max (s (k + 1) - s k) 0) ^ 2) := by
    rw [U_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [posInc, hs_range k, hs_succ k]
  have hV : V_sum N u = Finset.sum (Finset.range N) (fun k => (max (-(s (k + 1) - s k)) 0) ^ 2) := by
    rw [V_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [negDec, hs_range k, hs_succ k]
  have hInv : invSum N u = Finset.sum (Finset.range N) (fun i =>
      Finset.sum (Finset.range N) (fun j =>
        if i < j then max (-(s (i + 1) - s i)) 0 * max (s (j + 1) - s j) 0 else 0)) := by
    rw [invSum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [negDec, posInc, hs_range i, hs_succ i, hs_range j, hs_succ j, Fin.lt_def]
  rw [hR, hP, hU, hV, hInv, ← hslast]
  exact hid

lemma E_eq_U_add_V (N : ℕ) (u : Fin (N + 1) → ℝ) :
    E_opial N u = U_sum N u + V_sum N u := by
  rw [E_opial, U_sum, V_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact sq_eq_pos_sq_add_neg_sq _

lemma last_eq_P_sub_D (N : ℕ) (u : Fin (N + 1) → ℝ) (hu0 : u 0 = 0) :
    u (Fin.last N) = P_tot N u - D_tot N u := by
  let s : ℕ → ℝ := fun k => if hk : k ≤ N then u ⟨k, Nat.lt_succ_of_le hk⟩ else u (Fin.last N)
  have hs0 : s 0 = 0 := by simp [s, hu0]
  have hslast : s N = u (Fin.last N) := by
    dsimp only [s]; rw [dif_pos (le_refl N)]; rfl
  have hs_range : ∀ k : Fin N, s k = u (Fin.castSucc k) := fun k => by
    dsimp only [s]; rw [dif_pos (Nat.le_of_lt k.isLt)]; rfl
  have hs_succ : ∀ k : Fin N, s (k + 1) = u (Fin.succ k) := fun k => by
    dsimp only [s]; rw [dif_pos (Nat.succ_le_of_lt k.isLt)]; rfl
  have hP : P_tot N u = Finset.sum (Finset.range N) (fun k => max (s (k + 1) - s k) 0) := by
    rw [P_tot, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [posInc, hs_range k, hs_succ k]
  have hD : D_tot N u = Finset.sum (Finset.range N) (fun k => max (-(s (k + 1) - s k)) 0) := by
    rw [D_tot, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [negDec, hs_range k, hs_succ k]
  rw [← hslast, hP, hD]
  exact range_prefix_diff s hs0 N

end
end RobinOpial
