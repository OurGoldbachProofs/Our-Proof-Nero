import Q473Plus.Effect.BasisSearch
import Q473Plus.Effect.ComputedDegree

namespace Q473Plus.Effect.ActionBlock

open Matrix BasisCertificate CornerTransport

variable {k r : ℕ}

def encodeAction (X : Fin k → Matrix (Fin r) (Fin r) ℤ) : ℕ :=
  Encodable.encode (List.ofFn fun i => pack (X i))

def decodeAction (k r n : ℕ) (i : Fin k) : Matrix (Fin r) (Fin r) ℤ :=
  let rows := (Encodable.decode n : Option (List (List (List ℤ)))).getD []
  unpack r ((rows[i.val]?).getD [])

theorem decode_encode (X : Fin k → Matrix (Fin r) (Fin r) ℤ) :
    decodeAction k r (encodeAction X) = X := by
  funext i
  simp [decodeAction, encodeAction, Encodable.encodek, unpack_pack]

abbrev block (A : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ)) : ActionLists.Block :=
  ⟨k, r, ((A.image encodeAction).sort (· ≤ ·)).map (decodeAction k r)⟩

theorem member {R : Type*} [Ring R] {e : R} (he : e * e = e)
    (b : Fin k → R) (A : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ))
    (cover : ∃ Y ∈ A, ∃ E : ideal e ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul e (b i) x) = Y i *ᵥ E x) :
    ∃ E : ideal e ≃+ (Fin r → ℤ), (coordinates E he).action ∘ b ∈ (block A).actions := by
  obtain ⟨Y, hY, E, hE⟩ := cover
  have heq : (coordinates E he).action ∘ b = Y := by
    funext i
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (rightMatrix E (b i)).toMatrix' *ᵥ v = Y i *ᵥ v
    rw [LinearMap.toMatrix'_mulVec]
    change E (rightMul e (b i) (E.symm v)) = Y i *ᵥ v
    rw [hE, E.apply_symm_apply]
  refine ⟨E, ?_⟩
  rw [heq]
  refine List.mem_map.mpr ⟨encodeAction Y, ?_, decode_encode Y⟩
  simp only [Finset.mem_sort]
  exact Finset.mem_image.mpr ⟨Y, hY, rfl⟩

theorem degree {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (A : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ))
    {blocks : List ActionLists.Block} (hb : block A ∈ blocks)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i)
    (left : ∃ Y ∈ A, ∃ E : ideal e ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul e (b i) x) = Y i *ᵥ E x)
    (right : ∃ Y ∈ A, ∃ E : ideal f ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul f (b i) x) = Y i *ᵥ E x)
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
  obtain ⟨E, hE⟩ := member he b A left
  obtain ⟨F, hF⟩ := member hf b A right
  exact computed_degree he hf hb E F b basis hE hF x₀ y₀ a₀ ha₀ hx₀ hyx₀ hn torsion divisible

end Q473Plus.Effect.ActionBlock
