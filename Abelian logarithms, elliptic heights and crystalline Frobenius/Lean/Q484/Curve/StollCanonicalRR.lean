import Q484.Curve.StollCanonicalProduct
import Q484.Curve.StollCanonicalMinus

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollCanonicalRR (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K : Pts →₀ ℤ) [∀ D, FiniteDimensional k (stollSections C π irr D)]
    (rr : ∀ d, (finrank k (stollSections C π irr d) : ℤ) -
      finrank k (stollSections C π irr (K-d)) =
      stollDegree d + 1 - finrank k (stollSections C π irr K))
    (G : Submodule k (PowerSeries k)) (E : G ≃ₗ[k] stollSections C π irr K)
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (jet : Pts → G →ₗ[k] PowerSeries k) (compat : ∀ x w, jet x w = expand x (germ x w))
    (a : Pts → Fˣ) (relation : ∀ x w,
      algebraMap (stollStalk C x) F (germ x w) = (a x).val * (E w).val)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = K x)
    (o : Pts) (atOrigin : ∀ w : G, jet o w = w.val)
    (D : Pts → ℕ) (s : Finset Pts) (ho : D o = 0) (hs : ∀ x, x ∈ s ↔ D x ≠ 0) :
    ∃ W : Submodule k (PowerSeries k), FiniteDimensional k W ∧
      (∀ u ∈ canonicalMinus G jet D, ∀ f ∈ W, u*f ∈ G) ∧
      finrank k W + finrank k G =
        (∑ x ∈ s, D x) + 1 + finrank k (canonicalMinus G jet D) := by
  obtain ⟨d,hd,deg⟩ := stollCanonicalDegree D s hs
  have mem := stollCanonicalMinus C hxC π irr K G E expand param germ jet compat a relation ord D d hd
  have sub : canonicalMinus G jet D ≤ G := fun _ h => h.choose
  have sub' := stollSections_sub_le C π irr K d (fun x => by rw [hd]; omega)
  have dim := stollCanonicalRank E sub sub' mem
  obtain ⟨W,fd,mul,rank⟩ := stollCanonicalProduct C π irr K d G _ sub E mem o
    (by rw [hd,ho]; rfl) (expand o) (param o) (germ o)
    (fun w => (compat o w).symm.trans (atOrigin w)) (a o) (relation o)
  refine ⟨W,fd,mul,?_⟩
  rw [rank,E.finrank_eq,dim]
  have h := rr d
  rw [deg] at h
  omega

end Q484.Curve
