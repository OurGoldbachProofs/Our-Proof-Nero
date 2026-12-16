import Q484.Projection.Embedding
import Q484.Projection.Fixed

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [CharZero F]

theorem presentation {A : AbelianVariety F} {V : A.variety.left.Opens}
    (hV : IsAffineOpen V) [Algebra F Γ(A.variety.left, V)]
    [Algebra.FiniteType F Γ(A.variety.left, V)] [IsDomain Γ(A.variety.left, V)]
    {n : ℕ} {i : Fin n} (q : poly F i →ₐ[F] Γ(A.variety.left, V))
    (hq : Function.Surjective q) :
    ∃ (d r : ℕ) (t : Fin d → Γ(A.variety.left, V)) (w : Fin r → Γ(A.variety.left, V))
      (δ : Γ(A.variety.left, V)), δ ≠ 0 ∧
      IsAffineOpen (A.variety.left.basicOpen δ) ∧
      Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
      (∃ (k : ℕ) (g : MvPolynomial (Fin n) F), g.IsHomogeneous k ∧
        q (specialize F i g) = δ) ∧
      Function.Surjective (aeval (R := F) (Sum.elim
        (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (t j))
        (Sum.elim (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (w j))
          (fun _ : Unit => IsLocalization.Away.invSelf δ)))) ∧
      SectionBounds F (fun j => q (X j)) t w δ := by
  obtain ⟨d, r, t, w, δ, hδ, hgen, hbound⟩ := fixed_chart F (fun j => q (X j))
  obtain ⟨ha, hd⟩ := dense_affine_basicOpen A hV δ hδ
  obtain ⟨p, hp⟩ := hq δ
  obtain ⟨g, hg, hs⟩ := exists_homogeneous_specialize i p le_rfl
  exact ⟨d, r, t, w, δ, hδ, ha, hd,
    ⟨p.totalDegree, g, hg, (congrArg q hs).trans hp⟩, hgen, hbound⟩

end Q484.Projection

