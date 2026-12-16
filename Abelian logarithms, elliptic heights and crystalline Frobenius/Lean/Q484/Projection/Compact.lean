import Q484.Projection.CompactGrowth

namespace Q484.Projection
variable {F σ : Type} [Field F] [Algebra F ℂ]
    (B : Type) [CommRing B] [Algebra F B]

theorem closedCharacters : IsClosed {x : B → ℂ | ∃ φ : B →ₐ[F] ℂ, ⇑φ = x} := by
  have he : {x : B → ℂ | ∃ φ : B →ₐ[F] ℂ, ⇑φ = x} =
      {x : B → ℂ | x 0 = 0 ∧ x 1 = 1 ∧ (∀ a b, x (a + b) = x a + x b) ∧
        (∀ a b, x (a * b) = x a * x b) ∧ ∀ a : F, x (algebraMap F B a) = algebraMap F ℂ a} := by
    ext x
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨map_zero φ, map_one φ, map_add φ, map_mul φ, φ.commutes⟩
    · rintro ⟨h0, h1, ha, hm, hc⟩
      exact ⟨{ toFun := x
               map_zero' := h0
               map_one' := h1
               map_add' := ha
               map_mul' := hm
               commutes' := hc }, rfl⟩
  rw [he]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
    ((isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const

variable [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]

theorem compactPointsRadius (r : ℝ) :
    IsCompact {x : B → ℂ | (∃ φ : B →ₐ[F] ℂ, ⇑φ = x) ∧
      ∀ i, ‖x (algebraMap (MvPolynomial σ F) B (MvPolynomial.X i))‖ ≤ r} := by
  choose C hc d hd using fun b : B =>
    polynomialGrowth (F := F) (σ := σ) B (fun _ : Unit => b)
  let S (b : B) := Metric.closedBall (0 : ℂ) (C b * (max 1 r) ^ d b)
  apply (isCompact_pi_infinite (s := S) (fun b => isCompact_closedBall _ _)).of_isClosed_subset
  · rw [Set.ofPred_and, Set.ofPred_forall]
    exact (closedCharacters (F := F) B).inter (isClosed_iInter fun i =>
      isClosed_le (continuous_apply _).norm continuous_const)
  · rintro _ ⟨⟨φ, rfl⟩, hφ⟩ b
    change φ b ∈ Metric.closedBall (0 : ℂ) _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hd b _ (le_max_left _ _) φ (fun i => (hφ i).trans (le_max_right _ _)) ()

theorem compactPoints :
    IsCompact {x : B → ℂ | (∃ φ : B →ₐ[F] ℂ, ⇑φ = x) ∧
      ∀ i, ‖x (algebraMap (MvPolynomial σ F) B (MvPolynomial.X i))‖ ≤ 1} :=
  compactPointsRadius (F := F) (σ := σ) B 1

end Q484.Projection
