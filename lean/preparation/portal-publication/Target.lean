import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    let Op := H →L[ℂ] H
    ∀ M : StarSubalgebra ℂ Op,
      let commutesWithM : Op → Prop :=
        fun x => ∀ y : Op, y ∈ M → x * y = y * x
      let isPositive : M → Prop := fun x => ∃ y : M, star y * y = x
      let leOperator : M → M → Prop := fun x y => isPositive (y - x)
      let isProjection : M → Prop := fun p => star p = p ∧ p * p = p
      let isLubOperator : Set M → M → Prop := fun S s =>
        (∀ x ∈ S, leOperator x s) ∧
          ∀ t : M, (∀ x ∈ S, leOperator x t) → leOperator s t
      (∀ x : Op, x ∈ M ↔ ∀ y : Op, commutesWithM y → x * y = y * x) →
      (∀ z : M, commutesWithM (z : Op) → ∃ c : ℂ, (z : Op) = c • (1 : Op)) →
      (∀ p : M, isProjection p → p ≠ 0 →
        ∃ q : M, isProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ q * p = q) →
      ∀ τ : M →ₗ[ℂ] ℂ,
        τ 1 = 1 →
        (∀ x y : M, τ (x * y) = τ (y * x)) →
        (∀ x : M, isPositive x → (τ x).im = 0 ∧ 0 ≤ (τ x).re) →
        (∀ x : M, isPositive x → τ x = 0 → x = 0) →
        (∀ (S : Set M) (s : M), S.Nonempty →
          (∀ x ∈ S, isPositive x) →
          (∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, leOperator x z ∧ leOperator y z) →
          isLubOperator S s → IsLUB ((fun x : M => (τ x).re) '' S) (τ s).re) →
        ∀ ρ inverse : M,
          isPositive ρ → ρ * inverse = 1 → inverse * ρ = 1 →
          let kappa : ℝ := ‖(ρ : Op)‖ * ‖(inverse : Op)‖
          let G : ℝ := (1 + kappa) / (2 * Real.sqrt kappa)
          let phi : M → ℝ := fun x => (τ (ρ * x)).re
          let values : Set ℝ :=
            { r | ∃ A B : M,
              let X : M := A + Complex.I • B
              isPositive A ∧ star B = B ∧ X ≠ 0 ∧
                ∃ P : M, isPositive P ∧ P * P = star X * X ∧ r = phi A / phi P }
          IsLUB values G
