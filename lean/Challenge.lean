import Mathlib

namespace RobinOpial
noncomputable section

def R_opial (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N))
    (fun k => |u (Fin.castSucc k)| * |u (Fin.succ k) - u (Fin.castSucc k)|)

def E_opial (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N))
    (fun k => (u (Fin.succ k) - u (Fin.castSucc k)) ^ 2)

def posInc (N : ℕ) (u : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  max (u (Fin.succ k) - u (Fin.castSucc k)) 0

def negDec (N : ℕ) (u : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  max (-(u (Fin.succ k) - u (Fin.castSucc k))) 0

def P_tot (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (posInc N u)

def D_tot (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (negDec N u)

def U_sum (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun k => (posInc N u k) ^ 2)

def V_sum (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun k => (negDec N u k) ^ 2)

def invSum (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun i =>
    Finset.sum (Finset.univ : Finset (Fin N)) (fun j =>
      if i < j then negDec N u i * posInc N u j else 0))

def h_func (q α : ℝ) : ℝ := (q - 1) / (1 + α * q)

def F_func (N m : ℕ) (q α : ℝ) : ℝ :=
  (q + 1) / (m : ℝ) + (q - 1) / ((N : ℝ) - (m : ℝ) + h_func q α)

def H_func (N m : ℕ) (q : ℝ) : ℝ :=
  (m : ℝ) * (q - 1) / (2 * (m : ℝ) - q - 1) - ((N : ℝ) - (m : ℝ))

def alpha_crit (N j : ℕ) : ℝ :=
  ((N : ℝ) - (j : ℝ) - 1) / ((j : ℝ) * (2 * (j : ℝ) - (N : ℝ)))

def attainingSeq (N m : ℕ) (t : ℝ) (k : Fin (N + 1)) : ℝ :=
  if (k : ℕ) ≤ m then ((k : ℕ) : ℝ) / (m : ℝ)
  else 1 - (1 - t) * (((k : ℕ) : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))

def t_opt (N m : ℕ) (q α : ℝ) : ℝ :=
  if m = N then (1 : ℝ) else h_func q α / ((N : ℝ) - (m : ℝ) + h_func q α)

def w_opt (N m : ℕ) (q α c : ℝ) (k : Fin (N + 1)) : ℝ :=
  c * attainingSeq N m (t_opt N m q α) k

theorem sign_folding_dominates
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hq : 1 < q) (hα : 0 ≤ α) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) ≤
      2 * R_opial N (fun k => |u k|) -
        q * (E_opial N (fun k => |u k|) + α * (|u (Fin.last N)|) ^ 2) := by
  sorry

theorem sign_folding_strict_on_crossing
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hq : 1 < q) (hα : 0 ≤ α)
    (hcross : ∃ k : Fin N, u (Fin.castSucc k) * u (Fin.succ k) < 0) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) <
      2 * R_opial N (fun k => |u k|) -
        q * (E_opial N (fun k => |u k|) + α * (|u (Fin.last N)|) ^ 2) := by
  sorry

theorem prefix_sum_inversion_identity
    (N : ℕ) (u : Fin (N + 1) → ℝ)
    (hu0 : u 0 = 0) (hunonneg : ∀ k : Fin (N + 1), 0 ≤ u k) :
    2 * R_opial N u =
      2 * (P_tot N u) ^ 2 - (u (Fin.last N)) ^ 2 - U_sum N u + V_sum N u - 4 * invSum N u := by
  sorry

theorem cauchy_square_completion_bound
    (N m : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hu0 : u 0 = 0) (hunonneg : ∀ k : Fin (N + 1), 0 ≤ u k)
    (hq : 1 < q) (hα : 0 ≤ α)
    (hcard : (Finset.univ.filter (fun k : Fin N => 0 < posInc N u k)).card = m) :
    2 * R_opial N u - q * (E_opial N u + α * (u (Fin.last N)) ^ 2) ≤
      (P_tot N u) ^ 2 * (2 - F_func N m q α) - 4 * invSum N u := by
  sorry

theorem adjacent_peak_switch_identity
    (N m : ℕ) (q : ℝ)
    (h1 : 2 * (m : ℝ) - q - 1 ≠ 0)
    (h2 : 2 * ((m : ℝ) + 1) - q - 1 ≠ 0) :
    H_func N (m + 1) q - H_func N m q =
      4 * (m : ℝ) * ((m : ℝ) - q) / ((2 * (m : ℝ) - q) ^ 2 - 1) := by
  sorry

theorem switch_tie_exact
    (N j : ℕ) (hN : 3 ≤ N) (hj_lo : N < 2 * j) (hj_hi : j + 1 ≤ N) :
    F_func N j (j : ℝ) (alpha_crit N j) = 2 ∧
      F_func N (j + 1) (j : ℝ) (alpha_crit N j) = 2 ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ N →
        2 ≤ F_func N m (j : ℝ) (alpha_crit N j) ∧
        (F_func N m (j : ℝ) (alpha_crit N j) = 2 ↔ m = j ∨ m = j + 1) := by
  sorry

theorem non_integer_unique_peak
    (N j : ℕ) (q α : ℝ)
    (hN : 3 ≤ N) (hj_lo : 1 ≤ j) (hj_hi : j + 1 ≤ N)
    (hq_lo : (j : ℝ) < q) (hq_hi : q < (j : ℝ) + 1) (hα : 0 ≤ α)
    (hroot : F_func N (j + 1) q α = 2) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N → m ≠ j + 1 → 2 < F_func N m q α := by
  sorry

theorem universal_upper_bound
    (N : ℕ) (u : Fin (N + 1) → ℝ) (q α : ℝ)
    (hN : 1 ≤ N) (hu0 : u 0 = 0) (hq : 1 < q) (hα : 0 ≤ α)
    (hF : ∀ m : ℕ, 1 ≤ m → m ≤ N → 2 ≤ F_func N m q α) :
    R_opial N u ≤ (q / 2) * (E_opial N u + α * (u (Fin.last N)) ^ 2) := by
  sorry

theorem attaining_equality
    (N m : ℕ) (q α c : ℝ)
    (hN : 3 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : 1 < q) (hα : 0 ≤ α)
    (hF : F_func N m q α = 2) :
    w_opt N m q α c 0 = 0 ∧
      R_opial N (w_opt N m q α c) =
        (q / 2) * (E_opial N (w_opt N m q α c) + α * (w_opt N m q α c (Fin.last N)) ^ 2) := by
  sorry

end
end RobinOpial
