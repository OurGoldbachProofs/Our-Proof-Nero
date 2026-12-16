import Q484.Tensor.ProjectionPlanar

/-! OpenAI, Euclidean geometry in the asymptotic spectrum of tensors,
24 November, work/ref484/ATGRef32.txt lines 1204–1213, 1302–1313,
1389–1399. We use the restriction of Theorem 5.3 to an isometrically
embedded Euclidean plane. The normalization is the price of a binary
diagonal, with base-two logarithms. Proposition 5.2 below is specialized
to a binary diagonal on V whose common label is read on I ⊆ V.
The spectral systems, their compatibility and comparison are separate
inputs to the constructor. -/

namespace Q484.Perimeter
open Q484.Spectral
noncomputable section

def ExternalFlatPrice (price : Set (ℝ × ℝ) → ℝ) : Prop :=
  ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price V = Q484.Tensor.δ V

def ExternalDiagonalCopy (price : Set (ℝ × ℝ) → ℝ) : Prop :=
  ∀ I V : Set (ℝ × ℝ), I.Finite → I.Nonempty → V.Finite → I ⊆ V →
    ∀ z, z ∉ I → price (insert z V) ≤ price V + (price (insert z I) - price I)

variable {price : Set (ℝ × ℝ) → ℝ}

theorem ExternalFlatPrice.hull (h : ExternalFlatPrice price)
    (A B : Set (ℝ × ℝ)) (ha : A.Finite) (na : A.Nonempty)
    (hb : B.Finite) (nb : B.Nonempty) (e : convexHull ℝ A = convexHull ℝ B) :
    price A = price B := by
  rw [h A ha na, h B hb nb]
  exact Q484.Tensor.δ_hull A B ha na hb nb e

theorem ExternalFlatPrice.extension (h : ExternalFlatPrice price)
    (A : Set (ℝ × ℝ)) (ha : A.Finite) (na : A.Nonempty) :
    finiteHullExtension price A = finiteHullExtension Q484.Tensor.δ A := by
  rw [finiteHullExtension_eq price h.hull A ha na,
    finiteHullExtension_eq Q484.Tensor.δ Q484.Tensor.δ_hull A ha na]
  exact h A ha na

theorem ExternalDiagonalCopy.pair (hc : ExternalDiagonalCopy price)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) {a b : ℝ × ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (z : ℝ × ℝ) :
    price (insert z V) ≤ price V + (price {a,b,z} - price {a,b}) := by
  have hs : ({a,b} : Set (ℝ × ℝ)) ⊆ V := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ hb
  have he : insert z ({a,b} : Set (ℝ × ℝ)) = {a,b,z} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← he]
  by_cases hz : z ∈ ({a,b} : Set (ℝ × ℝ))
  · rw [Set.insert_eq_of_mem hz, Set.insert_eq_of_mem (hs hz), sub_self, add_zero]
  · exact hc _ V (by simp) (by simp) hv hs z hz

theorem ExternalFlatPrice.twoReaders (h : ExternalFlatPrice price)
    (hc : ExternalDiagonalCopy price) (V : Set (ℝ × ℝ)) (hv : V.Finite)
    {a b : ℝ × ℝ} (ha : a ∈ V) (hb : b ∈ V) (z : ℝ × ℝ) :
    price (insert z V) ≤ price V +
      (cartesianLength z a + cartesianLength b z - cartesianLength b a) / 2 := by
  have hi := hc.pair V hv ha hb z
  rw [h {a,b,z} (by simp) (by simp), h {a,b} (by simp) (by simp),
    Q484.Tensor.δ_triple, Q484.Tensor.δ_pair] at hi
  linarith only [hi]

def ExternalFlatPrice.planar (h : ExternalFlatPrice price) {Γ : Type*} [Nonempty Γ]
    (system : Γ → WholePlane (finiteHullExtension price))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : fullComparison system) : PlanarInput Γ := by
  refine PlanarInput.ofFiniteATG price h.hull ?_ ?_ ?_ ?_ system shared support comparison
  · intro p q
    rw [h {p,q} (by simp) (by simp), Q484.Tensor.δ_pair]
  · intro p q r
    rw [h {p,q,r} (by simp) (by simp), Q484.Tensor.δ_triple]
  · intro p q r v
    rw [h {p,q,r,v} (by simp) (by simp)]
    exact Q484.Tensor.δ_lower p q r v
  · intro p q r v
    rw [h {p,q,r,v} (by simp) (by simp)]
    exact Q484.Tensor.δ_tree p q r v

end
end Q484.Perimeter

