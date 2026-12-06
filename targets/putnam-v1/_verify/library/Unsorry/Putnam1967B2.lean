import Mathlib

theorem putnam_1967_b2 (p r A B C α β γ : ℝ)
(prbound : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1)
(id1 : ∀ x y : ℝ, (p * x + (1 - p) * y) ^ 2 = A * x ^ 2 + B * x * y + C * y ^ 2)
(id2 : ∀ x y : ℝ, (p * x + (1 - p) * y) * (r * x + (1 - r) * y) = α * x ^ 2 + β * x * y + γ * y ^ 2)
: max (max A B) C ≥ 4 / 9 ∧ max (max α β) γ ≥ 4 / 9 := by
  obtain ⟨hp₀, hp₁, hr₀, hr₁⟩ := prbound
  have bound (u v a b c : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
      (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
      (h : ∀ x y : ℝ, (u * x + (1 - u) * y) * (v * x + (1 - v) * y) =
        a * x ^ 2 + b * x * y + c * y ^ 2) :
      4 / 9 ≤ max (max a b) c := by
    have ha : a = u * v := by simpa using (h 1 0).symm
    have hc : c = (1 - u) * (1 - v) := by simpa using (h 0 1).symm
    have hsum : a + b + c = 1 := by nlinarith only [h 1 1]
    have hb : b = u * (1 - v) + (1 - u) * v := by nlinarith only [ha, hc, hsum]
    have hb₀ : 0 ≤ b := by
      rw [hb]
      exact add_nonneg (mul_nonneg hu₀ (sub_nonneg.mpr hv₁))
        (mul_nonneg (sub_nonneg.mpr hu₁) hv₀)
    -- The discriminant of the product of the two linear factors is (u - v)².
    have hdisc : 4 * a * c ≤ b ^ 2 := by
      rw [ha, hb, hc]
      nlinarith only [sq_nonneg (u - v)]
    by_contra! hmax
    rw [max_lt_iff, max_lt_iff] at hmax
    obtain ⟨⟨ha', hb'⟩, hc'⟩ := hmax
    have hprod := mul_pos (sub_pos.mpr ha') (sub_pos.mpr hc')
    have hbnd := mul_pos (sub_pos.mpr hb') (show 0 < 4 / 9 + b by linarith)
    nlinarith only [hprod, hbnd, hdisc, hsum, hb']
  constructor
  · apply bound p p A B C hp₀ hp₁ hp₀ hp₁
    intro x y
    simpa only [pow_two] using id1 x y
  · exact bound p r α β γ hp₀ hp₁ hr₀ hr₁ id2
