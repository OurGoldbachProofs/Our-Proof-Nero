import Q473Plus.Effect.GeometricExceptional
import Q473Plus.Effect.ChartSearch
namespace Q473Plus.Effect
open Matrix
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    {m n a : ℕ}

def sectionCoordinates [DecidableEq R] [Encodable K]
    (F : (Fin m → K) →ₗ[K] R) (u : R) (hu : u ∈ LinearMap.range F) :
    {v : Fin m → K // F v = u} :=
  let decode := fun i => (Encodable.decode (α := Fin m → K) i).getD 0
  have onto : Function.Surjective decode := fun v => ⟨Encodable.encode v,by simp [decode]⟩
  let check := fun v => decide (F v = u)
  have hit : ∃ v, check v = true := by
    obtain ⟨v,hv⟩ := hu
    exact ⟨v,decide_eq_true hv⟩
  let answer := certificate decode onto check hit
  ⟨answer.val,of_decide_eq_true answer.property⟩

def multiplicationTable [DecidableEq R] [Encodable K]
    (F : (Fin m → K) →ₗ[K] R) (P : Fin n → R)
    (products : ∀ w : Fin a → Fin n, (∏ i, P (w i)) ∈ LinearMap.range F) :
    {A : Matrix (Fin m) (Fin a → Fin n) K // ∀ w, F (A.col w) = ∏ i, P (w i)} :=
  ⟨Matrix.of fun i w => (sectionCoordinates F _ (products w)).val i,
    fun w => (sectionCoordinates F _ (products w)).property⟩

def productVectors [DecidableEq R] [Encodable K] {I J : Type}
    (F : (Fin m → K) →ₗ[K] R) (s : R) (H : I → R) (T : J → R)
    (products : ∀ i j, s * (H i * T j ^ a) ∈ LinearMap.range F) :
    {v : I × J → Fin m → K // ∀ i j, F (v (i,j)) = s * (H i * T j ^ a)} :=
  ⟨fun ij => (sectionCoordinates F _ (products ij.1 ij.2)).val,
    fun i j => (sectionCoordinates F _ (products i j)).property⟩

theorem transport_columns [Field S] [Algebra K S] (g : R →ₐ[K] S)
    (F : (Fin m → K) →ₗ[K] R) (P : Fin n → R)
    (A : Matrix (Fin m) (Fin a → Fin n) K)
    (cols : ∀ w, F (A.col w) = ∏ i, P (w i)) :
    ∀ w, (g.toLinearMap.comp F) (A.col w) = ∏ i, (g ∘ P) (w i) := by
  intro w
  change g (F (A.col w)) = _
  rw [cols,map_prod]
  rfl
end Q473Plus.Effect
