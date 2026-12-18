import Target

private noncomputable def phi0 : Fin 2 → Real.Angle :=
  fun i => if i = 0 then 0 else ((Real.pi / 3 : ℝ) : Real.Angle)

private noncomputable def phi1 : Fin 2 → Real.Angle :=
  fun i => if i = 0 then 0 else ((Real.pi : ℝ) : Real.Angle)

private noncomputable def phi2 : Fin 2 → Real.Angle :=
  fun i => if i = 0 then 0 else ((-(Real.pi / 3) : ℝ) : Real.Angle)

private lemma toCircle_pi_div_three :
    (Real.Angle.toCircle ((Real.pi / 3 : ℝ) : Real.Angle) : ℂ) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma toCircle_pi :
    (Real.Angle.toCircle ((Real.pi : ℝ) : Real.Angle) : ℂ) = -1 := by
  rw [Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_pi, Real.sin_pi]
  push_cast
  ring

private lemma toCircle_neg_pi_div_three :
    (Real.Angle.toCircle ((-(Real.pi / 3) : ℝ) : Real.Angle) : ℂ) =
      (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma phi0_ne_phi1 : phi0 ≠ phi1 := by
  intro h
  have h1 : (Real.Angle.toCircle (phi0 1) : ℂ) = (Real.Angle.toCircle (phi1 1) : ℂ) := by
    rw [h]
  simp only [phi0, phi1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    toCircle_pi_div_three, toCircle_pi] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma phi0_ne_phi2 : phi0 ≠ phi2 := by
  intro h
  have h1 : (Real.Angle.toCircle (phi0 1) : ℂ) = (Real.Angle.toCircle (phi2 1) : ℂ) := by
    rw [h]
  simp only [phi0, phi2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    toCircle_pi_div_three, toCircle_neg_pi_div_three] at h1
  have him := congrArg Complex.im h1
  norm_num at him
  have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma phi1_ne_phi2 : phi1 ≠ phi2 := by
  intro h
  have h1 : (Real.Angle.toCircle (phi1 1) : ℂ) = (Real.Angle.toCircle (phi2 1) : ℂ) := by
    rw [h]
  simp only [phi1, phi2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    toCircle_pi, toCircle_neg_pi_div_three] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma zero_ne_phi0 : (0 : Fin 2 → Real.Angle) ≠ phi0 := by
  intro h
  have h1 : (Real.Angle.toCircle ((0 : Fin 2 → Real.Angle) 1) : ℂ) =
      (Real.Angle.toCircle (phi0 1) : ℂ) := by rw [h]
  simp only [Pi.zero_apply, Real.Angle.toCircle_zero,
    phi0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, toCircle_pi_div_three] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma zero_ne_phi1 : (0 : Fin 2 → Real.Angle) ≠ phi1 := by
  intro h
  have h1 : (Real.Angle.toCircle ((0 : Fin 2 → Real.Angle) 1) : ℂ) =
      (Real.Angle.toCircle (phi1 1) : ℂ) := by rw [h]
  simp only [Pi.zero_apply, Real.Angle.toCircle_zero,
    phi1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, toCircle_pi] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma zero_ne_phi2 : (0 : Fin 2 → Real.Angle) ≠ phi2 := by
  intro h
  have h1 : (Real.Angle.toCircle ((0 : Fin 2 → Real.Angle) 1) : ℂ) =
      (Real.Angle.toCircle (phi2 1) : ℂ) := by rw [h]
  simp only [Pi.zero_apply, Real.Angle.toCircle_zero,
    phi2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, toCircle_neg_pi_div_three] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma toCircle_neg_eq_conj (θ : Real.Angle) :
    (Real.Angle.toCircle (-θ) : ℂ) = star (Real.Angle.toCircle θ : ℂ) := by
  rw [Real.Angle.coe_toCircle, Real.Angle.coe_toCircle, Real.Angle.cos_neg, Real.Angle.sin_neg]
  simp [Complex.conj_ofReal]

private lemma sum_k1 :
    (Real.Angle.toCircle ((Real.pi / 3 : ℝ) : Real.Angle) : ℂ) +
      (Real.Angle.toCircle ((Real.pi : ℝ) : Real.Angle) : ℂ) +
      (Real.Angle.toCircle ((-(Real.pi / 3) : ℝ) : Real.Angle) : ℂ) = 0 := by
  rw [toCircle_pi_div_three, toCircle_pi, toCircle_neg_pi_div_three]
  ring

private lemma sum_k2 :
    (Real.Angle.toCircle (((Real.pi / 3 : ℝ) : Real.Angle) + ((Real.pi / 3 : ℝ) : Real.Angle)) : ℂ) +
      (Real.Angle.toCircle (((Real.pi : ℝ) : Real.Angle) + ((Real.pi : ℝ) : Real.Angle)) : ℂ) +
      (Real.Angle.toCircle (((-(Real.pi / 3) : ℝ) : Real.Angle) + ((-(Real.pi / 3) : ℝ) : Real.Angle)) : ℂ) = 0 := by
  simp only [Real.Angle.toCircle_add, Circle.coe_mul,
    toCircle_pi_div_three, toCircle_pi, toCircle_neg_pi_div_three]
  have h3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  linear_combination ((Real.sqrt 3 : ℂ) ^ 2 / 2) * Complex.I_sq - (1 / 2 : ℂ) * h3

private lemma sum_km1 :
    (Real.Angle.toCircle (-((Real.pi / 3 : ℝ) : Real.Angle)) : ℂ) +
      (Real.Angle.toCircle (-((Real.pi : ℝ) : Real.Angle)) : ℂ) +
      (Real.Angle.toCircle (-((-(Real.pi / 3) : ℝ) : Real.Angle)) : ℂ) = 0 := by
  rw [toCircle_neg_eq_conj, toCircle_neg_eq_conj, toCircle_neg_eq_conj,
    ← star_add, ← star_add, sum_k1, star_zero]

private lemma sum_km2 :
    (Real.Angle.toCircle (-(((Real.pi / 3 : ℝ) : Real.Angle) + ((Real.pi / 3 : ℝ) : Real.Angle))) : ℂ) +
      (Real.Angle.toCircle (-(((Real.pi : ℝ) : Real.Angle) + ((Real.pi : ℝ) : Real.Angle))) : ℂ) +
      (Real.Angle.toCircle (-(((-(Real.pi / 3) : ℝ) : Real.Angle) + ((-(Real.pi / 3) : ℝ) : Real.Angle))) : ℂ) = 0 := by
  rw [toCircle_neg_eq_conj, toCircle_neg_eq_conj, toCircle_neg_eq_conj,
    ← star_add, ← star_add, sum_k2, star_zero]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let X : Finset (Fin 2 → Real.Angle) := {phi0, phi1, phi2}
  let w : (Fin 2 → Real.Angle) → ℝ := fun _ => 1 / 3
  have hX0 : ∀ φ ∈ X, φ ⟨0, by decide⟩ = 0 := by
    intro φ hφ
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl <;> rfl
  have hXcard : X.card = 2 * (2 - 1) + 1 := by
    simp [X, phi0_ne_phi1, phi0_ne_phi2, phi1_ne_phi2]
  have hw : ∀ φ ∈ X, 0 ≤ w φ := by
    intro _ _
    norm_num [w]
  have hmom : ∀ a₁ a₂ b₁ b₂ : Fin 2,
      let samePair := (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)
      let moment : ℂ :=
        Finset.sum X (fun φ =>
          (w φ : ℂ) * (Real.Angle.toCircle (φ a₁ + φ a₂ - φ b₁ - φ b₂) : ℂ))
      (samePair → moment = 1) ∧ (¬ samePair → moment = 0) := by
    intro a₁ a₂ b₁ b₂
    have hsum : ∀ f : (Fin 2 → Real.Angle) → ℂ,
        Finset.sum X f = f phi0 + f phi1 + f phi2 := by
      intro f
      simp [X, phi0_ne_phi1, phi0_ne_phi2, phi1_ne_phi2, add_assoc]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      constructor <;> intro hsp
    all_goals try (exfalso; simp at hsp; done)
    all_goals
      dsimp only
      rw [hsum]
      simp only [w, phi0, phi1, phi2, Fin.zero_eta, Fin.mk_one,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        zero_add, add_zero, sub_zero, zero_sub, sub_self, add_sub_cancel_right,
        Real.Angle.toCircle_zero]
    all_goals try (push_cast; ring; done)
    all_goals
      rw [← mul_add, ← mul_add]
      try (rw [sum_k1, mul_zero])
      try (rw [sum_km1, mul_zero])
      try (rw [sum_k2, mul_zero])
      try (
        have hsub : ∀ x : Real.Angle, -x - x = -(x + x) := fun x => by abel
        simp only [hsub]
        rw [sum_km2, mul_zero])
  rcases h 2 (by decide) X w hX0 hXcard hw hmom with ⟨H, hH⟩
  have h0mem : (0 : Fin 2 → Real.Angle) ∈ (X : Set (Fin 2 → Real.Angle)) := by
    rw [← hH]
    exact H.zero_mem
  simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h0mem
  rcases h0mem with h0 | h0 | h0
  · exact zero_ne_phi0 h0
  · exact zero_ne_phi1 h0
  · exact zero_ne_phi2 h0
