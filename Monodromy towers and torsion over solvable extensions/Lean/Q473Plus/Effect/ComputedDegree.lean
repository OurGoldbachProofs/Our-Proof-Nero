import Q473Plus.Effect.ActionLists
import Q473Plus.Effect.GeometricDegree
import Q473Plus.Effect.IdealCoordinates

namespace Q473Plus.Effect.CornerTransport

open Matrix Isogeny

variable {R : Type*} [Ring R] {e f : R} {r k : ℕ}

def actionHom (E : Coordinates e r) : R →+ Matrix (Fin r) (Fin r) ℤ where
  toFun := E.action
  map_zero' := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
    rw [← E.roundtrip (E.action 0 *ᵥ v), E.right, mul_zero, map_zero]
  map_add' a b := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, Matrix.add_mulVec]
    rw [← E.roundtrip (E.action (a+b) *ᵥ v), E.right, mul_add, map_add,
      ← E.right, ← E.right, E.roundtrip, E.roundtrip]

theorem extend_action (E : Coordinates e r) (F : Coordinates f r)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i)
    (X : Matrix (Fin r) (Fin r) ℤ) (h : ∀ i, X * E.action (b i) = F.action (b i) * X)
    (z : R) : X * E.action z = F.action z * X := by
  change X * actionHom E z = actionHom F z * X
  obtain ⟨v, rfl⟩ := basis z
  rw [map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, mul_smul_comm, smul_mul_assoc]
  exact congrArg (fun Y => v i • Y) (h i)

/-- Only the two integer action tables and the original isogeny are
needed. The finite system of Hom equations is solved internally. -/
theorem computed_degree {M : Type*} [AddCommGroup M] [Module R M]
    (he : e * e = e) (hf : f * f = f)
    {blocks : List ActionLists.Block} {block : ActionLists.Block} (hb : block ∈ blocks)
    (basisE : ideal e ≃+ (Fin block.rank → ℤ)) (basisF : ideal f ≃+ (Fin block.rank → ℤ))
    (b : Fin block.arity → R)
    (basis : ∀ z : R, ∃ v : Fin block.arity → ℤ, z = ∑ i, v i • b i)
    (hE : (coordinates basisE he).action ∘ b ∈ block.actions)
    (hF : (coordinates basisF hf).action ∘ b ∈ block.actions)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → Function.Surjective (fun P : M => a • P)) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ ActionLists.degreeBound blocks g := by
  let E := coordinates basisE he
  let F := coordinates basisF hf
  have ht := ActionLists.contains hb hE hF
  refine geometric_degree he hf ht E F ?_ ?_ x₀ y₀ a₀ ha₀ hx₀ hyx₀ hn torsion ?_
  · intro z p
    exact extend_action E F b basis _ (fun i =>
      HomGenerators.intertwines (E.action ∘ b) (F.action ∘ b) i p) z
  · intro X h
    exact HomGenerators.spans (E.action ∘ b) (F.action ∘ b) X (fun i => h (b i))
  · intro a ha Q hQ
    obtain ⟨P, hP⟩ := divisible a ha Q
    change a • P = Q at hP
    exact ⟨f • P, by rw [← mul_smul, hf], by rw [smul_comm a f, hP, hQ]⟩

end Q473Plus.Effect.CornerTransport
