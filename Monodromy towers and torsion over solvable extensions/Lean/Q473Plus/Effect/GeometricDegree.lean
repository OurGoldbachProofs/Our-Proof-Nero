import Q473Plus.Effect.InitialIsogeny

namespace Q473Plus.Effect.CornerTransport

open Isogeny

/-- On geometric points the images of the two projectors are the two
factors. The degree counts the geometric kernel in characteristic zero. -/
theorem geometric_degree {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    {tables : List HomTable} {t : HomTable} (ht : t ∈ tables)
    (E : Coordinates e t.rank) (F : Coordinates f t.rank)
    (h : ∀ i k, t.maps k * E.action i = F.action i * t.maps k)
    (span : ∀ X : Matrix (Fin t.rank) (Fin t.rank) ℤ,
      (∀ i, X * E.action i = F.action i * X) →
        ∃ v, ∃ c : ℤ, c ≠ 0 ∧ linearCombination t.maps v = c • X)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → ∀ Q : M, f • Q = Q →
      ∃ U : M, f • U = U ∧ a • U = Q) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ isogenyBound tables g := by
  obtain ⟨v, hv⟩ := initial_witness E F t.maps span x₀ y₀ a₀ ha₀ hx₀ hyx₀
  obtain ⟨a, x, y, ha, hb, hx, hy, h₁, h₂⟩ := bounded_corner E F he hf t.maps h v hv
  have sub : {P : M | e • P = P ∧ x • P = 0} ⊆ {P : M | e • P = P ∧ a • P = 0} := by
    rintro P ⟨hP, h0⟩
    refine ⟨hP, ?_⟩
    have hzero : (y * x) • P = 0 := by rw [mul_smul, h0, smul_zero]
    rwa [h₁, smul_assoc, hP] at hzero
  obtain ⟨fin, card⟩ := torsion a ha
  refine ⟨x, hx, ?_, fin.subset sub, degree_bound ht hn hb ((Set.ncard_le_ncard sub fin).trans card)⟩
  intro Q hQ
  obtain ⟨U, hu, hau⟩ := divisible a ha Q hQ
  refine ⟨y • U, ?_, ?_⟩
  · have hey : e * y = y := by
      calc
        e * y = e * (e * y * f) := congrArg (e * ·) hy.symm
        _ = y := by rw [← mul_assoc, ← mul_assoc, he, hy]
    rw [← mul_smul, hey]
  · rw [← mul_smul, h₂, smul_assoc, hu, hau]

end Q473Plus.Effect.CornerTransport
