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

end
end RobinOpial
