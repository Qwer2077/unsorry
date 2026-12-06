import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem putnam_1968_a4 (n : ℕ)
(S : Fin n → (EuclideanSpace ℝ (Fin 3)))
(hS : ∀ i : Fin n, dist 0 (S i) = 1)
: ∑ i : Fin n, ∑ j : Fin n, (if i < j then (dist (S i) (S j))^2 else (0 : ℝ)) ≤ n^2 := by
  -- Count each unordered pair twice by interchanging the two indices.
  let f (i j : Fin n) : ℝ := if i < j then dist (S i) (S j) ^ 2 else 0
  have hpair (i j : Fin n) : f i j + f j i = dist (S i) (S j) ^ 2 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [f, h, not_lt_of_ge h.le]
    · simp [f]
    · simp [f, h, not_lt_of_ge h.le, dist_comm (S j) (S i)]
  have hdouble : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, dist (S i) (S j) ^ 2 := by
    calc
      _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) :=
        congrArg ((∑ i, ∑ j, f i j) + ·) Finset.sum_comm
      _ = _ := by simp_rw [← Finset.sum_add_distrib, hpair]
  have hunit (i : Fin n) : ‖S i‖ = 1 := by simpa using hS i
  have hdist (i j : Fin n) :
      dist (S i) (S j) ^ 2 = 2 - 2 * inner ℝ (S i) (S j) := by
    rw [dist_eq_norm, norm_sub_sq_real, hunit, hunit]
    ring
  -- The inner products in the full double sum combine into a single squared norm.
  have hsum : (∑ i, ∑ j, dist (S i) (S j) ^ 2) =
      2 * (n : ℝ) ^ 2 - 2 * inner ℝ (∑ i, S i) (∑ j, S j) := by
    simp_rw [hdist, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← sum_inner]
    simp [pow_two]
    ring
  change (∑ i, ∑ j, f i j) ≤ _
  linarith [real_inner_self_nonneg (x := ∑ i, S i)]
