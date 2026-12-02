import M7Periodic.LocalParent

/-! The uniform direct gap for the actual periodic Potts and clock PEPS. -/

open scoped Matrix

namespace M7Lean.PeriodicSiteCouplings

variable {m n : ℕ} [NeZero m] [NeZero n] {β : ℝ} (J : PeriodicSiteCouplings m n β)

/-- Every positive spectral value of the original periodic 3-state Potts
parent Hamiltonian is at least 3/4, independently of either period. -/
theorem potts_periodic_gap (hm : 3 ≤ m) (hn : 3 ≤ n) (hβ : 0 ≤ β) (hc : β ≤ 1/12)
    {q : ℝ} (hq : q ∈ spectrum ℝ (J.localTensorParent Couplings.pottsShape (1/2)))
    (hq0 : 0 < q) : 3/4 ≤ q := by
  refine J.localTensorParent_gap hm hn hβ hc Couplings.pottsShape (1/2) ?_ ?_ hq hq0
  · intro a b
    simp [Couplings.pottsShape,eq_comm]
  · intro a b
    unfold Couplings.pottsShape
    split_ifs <;> norm_num

/-- Every positive spectral value of the original periodic 6-state clock
parent Hamiltonian is at least 3/4, independently of either period. -/
theorem clock_periodic_gap (hm : 3 ≤ m) (hn : 3 ≤ n) (hβ : 0 ≤ β) (hc : β ≤ 1/12)
    {q : ℝ} (hq : q ∈ spectrum ℝ (J.localTensorParent Couplings.clockShape 0))
    (hq0 : 0 < q) : 3/4 ≤ q := by
  refine J.localTensorParent_gap hm hn hβ hc Couplings.clockShape 0 ?_ ?_ hq hq0
  · intro a b
    unfold Couplings.clockShape
    rw [show 2 * Real.pi * ((a.val : ℝ) - b.val) / 6 =
      -(2 * Real.pi * ((b.val : ℝ) - a.val) / 6) by ring, Real.cos_neg]
  · intro a b
    unfold Couplings.clockShape
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num)

end M7Lean.PeriodicSiteCouplings
