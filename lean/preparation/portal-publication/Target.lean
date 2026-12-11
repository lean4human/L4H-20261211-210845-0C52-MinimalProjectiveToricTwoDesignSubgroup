import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (X : Finset (Fin n → Real.Angle))
    (w : (Fin n → Real.Angle) → ℝ),
    (∀ φ ∈ X, φ ⟨0, hn⟩ = 0) →
    X.card = n * (n - 1) + 1 →
    (∀ φ ∈ X, 0 ≤ w φ) →
    (∀ a₁ a₂ b₁ b₂ : Fin n,
      let samePair := (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)
      let moment : ℂ :=
        Finset.sum X (fun φ =>
          (w φ : ℂ) * (Real.Angle.toCircle (φ a₁ + φ a₂ - φ b₁ - φ b₂) : ℂ))
      (samePair → moment = 1) ∧ (¬ samePair → moment = 0)) →
    ∃ H : AddSubgroup (Fin n → Real.Angle),
      (H : Set (Fin n → Real.Angle)) = (X : Set (Fin n → Real.Angle))
