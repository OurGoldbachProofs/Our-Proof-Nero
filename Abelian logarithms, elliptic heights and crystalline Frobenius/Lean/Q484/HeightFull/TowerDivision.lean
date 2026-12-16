import Q484.HeightFull.TowerCoordinate
import Q484.HeightFull.Tower
import Q484.Height.AlgebraicPeriod

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)


/-- Every complex division point of an L-point descends if the complex
kernel is finite. Its conjugates differ by elements of that kernel. -/
theorem descendDivisionPoint (N : ℕ) [Finite (killedBy N (Point ((W.baseChange L).baseChange ℂ)))] (P : El) (Q : (Point ((W.baseChange L).baseChange ℂ)))
    (he : N • Q = complexPointEmbedding W L P) :
    ∃ R : El, complexPointEmbedding W L R = Q := by
  let d (σ : ℂ →ₐ[L] ℂ) : killedBy N (Point ((W.baseChange L).baseChange ℂ)) :=
    ⟨Point.map (W' := W.baseChange L) σ Q - Q, by
      change N • (Point.map (W' := W.baseChange L) σ Q - Q) = 0
      rw [smul_sub, ← map_nsmul, he, sub_eq_zero]
      exact Point.map_baseChange (W' := W.baseChange L) σ P⟩
  have hd (σ τ : ℂ →ₐ[L] ℂ) (h : d σ = d τ) :
      Point.map (W' := W.baseChange L) σ Q = Point.map (W' := W.baseChange L) τ Q :=
    sub_left_inj.mp (congrArg Subtype.val h)
  cases Q with
  | zero => exact ⟨0, rfl⟩
  | some x y hxy =>
    have hc (σ τ : ℂ →ₐ[L] ℂ) (h : d σ = d τ) : σ x = τ x ∧ σ y = τ y :=
      Point.some.inj (hd σ τ h)
    obtain ⟨a, ha⟩ := descendFiniteCoordinate d x (fun σ τ h => (hc σ τ h).1)
    obtain ⟨b, hb⟩ := descendFiniteCoordinate d y (fun σ τ h => (hc σ τ h).2)
    subst x
    subst y
    have hab : (W.baseChange L).Nonsingular a b :=
      ((W.baseChange L).baseChange_nonsingular (Algebra.ofId L ℂ).injective a b).mp hxy
    exact ⟨Point.some a b hab, rfl⟩

/-- Complex uniformization supplies both divisibility and finiteness
of the fibres, so no algebraic torsion count is needed for this step. -/
theorem divisionOfPeriods
    (exp : ℂ →+ (Point ((W.baseChange L).baseChange ℂ))) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : 0 < N) :
    Function.Surjective (fun a : El => N • a) := by
  have hc := complexTorsion_card_of_basis N (periodBasis exp Λ hexp hinj exactness N hn.ne') hn.ne'
  let : Finite (killedBy N (Point ((W.baseChange L).baseChange ℂ))) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hn.ne')
  intro P
  obtain ⟨v, hv⟩ := hexp (complexPointEmbedding W L P)
  have hd : N • exp ((N : ℚ)⁻¹ • v) = complexPointEmbedding W L P := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul, hv]
  obtain ⟨R, hR⟩ := descendDivisionPoint W N P _ hd
  refine ⟨R, complexPointEmbedding_injective W L ?_⟩
  rw [map_nsmul, hR, hd]

/-- The same descent applied over the origin recovers the algebraic
torsion count directly from the complex period lattice. -/
theorem torsionCountOfPeriods
    (exp : ℂ →+ (Point ((W.baseChange L).baseChange ℂ))) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : N ≠ 0) :
    Nat.card (killedBy N El) = N ^ 2 := by
  have hc := complexTorsion_card_of_basis N (periodBasis exp Λ hexp hinj exactness N hn) hn
  let : Finite (killedBy N (Point ((W.baseChange L).baseChange ℂ))) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hn)
  have hb : Function.Bijective (torsionProjection N (complexPointEmbedding W L)) := by
    constructor
    · exact fun x y h => Subtype.ext (complexPointEmbedding_injective W L (congrArg Subtype.val h))
    · intro Q
      have hQ : N • Q.val = complexPointEmbedding W L 0 := by
        rw [map_zero]
        exact Q.property
      obtain ⟨R, hR⟩ := descendDivisionPoint W N 0 Q.val hQ
      have hzero : N • R = 0 := by
        apply complexPointEmbedding_injective W L
        rw [map_nsmul, hR, hQ]
      exact ⟨⟨R, hzero⟩, Subtype.ext hR⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).trans hc

end
end Q484.Height


