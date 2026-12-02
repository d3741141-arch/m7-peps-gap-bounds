import M7SquareCut.RectangleGapInduction
import M7SquareCut.VerticalScaleGap

/-! A uniform gap of the physical square PEPS by the boundary-response recursion. -/

open scoped Matrix MatrixOrder ComplexOrder

namespace M7Lean.SquareSiteCouplings

variable {x y : ℤ} {n h : ℕ} {β : ℝ}

/-- The actual positive parent spectrum has a size-independent lower bound
strictly above the target (3/1280). The seed is used on the initial scale. -/
theorem kastoryano_rectangle_gap {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (J : SquareSiteCouplings (squareRectangle x y n h) β)
    (hq : Fintype.card S ≤ 6) (hβ : 0 ≤ β) (hsmall : β ≤ 1/12)
    (shape : S → S → ℝ) (shift : ℝ)
    (hsym : ∀ a b, shape a b = shape b a) (hw : ∀ a b, |shape a b| ≤ 1/2)
    {u : ℝ} (hu : u ∈ spectrum ℝ (J.localTensorParent shape shift)) (hu₀ : 0 < u) :
    (243/102400 : ℝ) ≤ u := by
  have hscale := squareGapOrder_at_scale shape shift hq hβ hsmall hsym hw (by
    intro j x y n h K h₀ h₁ hn g hg hchild
    have v := K.verticalScale_gap_order j h₀ h₁ hn hq hβ hsmall shape shift hsym hw g hg hchild
    dsimp only at v
    rw [classicalScaleFactor_mul_eq] at v
    exact v)
  have ho := squareUniformOrder_of_scales shape shift hscale x y n h J
  rw [J.localTensorParent_eq] at hu
  exact (J.squareGroundProjection_order_iff shape shift (243/102400)).mp ho u hu hu₀

/-- The three-state Potts model on the original four-register site basis. -/
theorem potts_open_rectangle_kastoryano_gap (J : SquareSiteCouplings (squareRectangle x y n h) β)
    (hβ : 0 ≤ β) (hsmall : β ≤ 1/12)
    {u : ℝ} (hu : u ∈ spectrum ℝ (J.localTensorParent (S := Fin 3) Couplings.pottsShape (1/2)))
    (hu₀ : 0 < u) : (3/1280 : ℝ) < u := by
  have h := J.kastoryano_rectangle_gap (by decide : Fintype.card (Fin 3) ≤ 6) hβ hsmall
    Couplings.pottsShape (1/2)
    (fun a b => by simp [Couplings.pottsShape,eq_comm])
    (fun a b => by unfold Couplings.pottsShape; split_ifs <;> norm_num) hu hu₀
  exact lt_of_lt_of_le (by norm_num : (3/1280:ℝ) < 243/102400) h

/-- The six-state clock model on the original four-register site basis. -/
theorem clock_open_rectangle_kastoryano_gap (J : SquareSiteCouplings (squareRectangle x y n h) β)
    (hβ : 0 ≤ β) (hsmall : β ≤ 1/12)
    {u : ℝ} (hu : u ∈ spectrum ℝ (J.localTensorParent (S := Fin 6) Couplings.clockShape 0))
    (hu₀ : 0 < u) : (3/1280 : ℝ) < u := by
  have h := J.kastoryano_rectangle_gap (by decide : Fintype.card (Fin 6) ≤ 6) hβ hsmall
    Couplings.clockShape 0 (fun a b => by
      unfold Couplings.clockShape
      rw [show 2 * Real.pi * ((a.val : ℝ) - b.val) / 6 =
        -(2 * Real.pi * ((b.val : ℝ) - a.val) / 6) by ring, Real.cos_neg])
    (fun a b => by
      unfold Couplings.clockShape
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num)) hu hu₀
  exact lt_of_lt_of_le (by norm_num : (3/1280:ℝ) < 243/102400) h

end M7Lean.SquareSiteCouplings
