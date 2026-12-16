import Q484.Projection.Veronese
import Q484.Projection.VeroneseDiag
import Q484.Projection.VeroneseEval
import Q484.Main.Corpet

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Projection.Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {I F : Type} [Field F] {L : Type} [NormedField L]

theorem diag_value {X : Scheme.{0}} (e : X ⟶ space I F) (i : I)
    (g : MvPolynomial I F) (d : ℕ) (f : space I F ⟶ space (Coord I) F)
    (hf : (U F i).ι ≫ f = fromChart F i (diag i) (chartMap (MvPolynomial.X i * g) d i))
    (y : Spec (.of L) ⟶ X) (hi : inChart (y ≫ e) i)
    (hj : inChart (y ≫ e ≫ f) (diag i)) :
    affineCoord (y ≫ e ≫ f) (diag i) hj none =
      sectionValue (e ⁻¹ᵁ U F i) (e.app (U F i) (chartEquiv F i (specialize F i g))) y hi := by
  rw [sectionValue_pull, affineCoord_coord _ _ hj (chart_top (e ≫ f) y _ hj),
    diag_coord i g d f hf (y ≫ e) _ (Category.assoc y e f) (chart_top e y i hi)]
  rfl

theorem section_separation (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K] [IsAlgClosed K]
    [NumberField F] [Algebra F K] [Fintype I]
    (A : AbelianVariety F) (e : A.variety.left ⟶ space I F) [IsClosedImmersion e]
    (he : e ≫ projection I F = A.variety.hom)
    (i : I) (g : MvPolynomial I F) {d : ℕ} (hg : g.IsHomogeneous d)
    (δ : Γ(A.variety.left, e ⁻¹ᵁ U F i))
    (hδ : e.app (U F i) (chartEquiv F i (specialize F i g)) = δ)
    (cor : corpetModel) (dense : Dense {z : K | IsAlgebraic ℚ_[p] z}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : A.pointsOver K) (n : ℕ), 0 < n → n • P = 0 →
      ∀ hi : inChart (P.toMul.left ≫ e) i,
      sectionValue _ δ P.toMul.left hi ≠ 0 → c ≤ ‖sectionValue _ δ P.toMul.left hi‖ := by
  classical
  have hp : (X i * g).IsHomogeneous (d+1) := by
    rw [Nat.add_comm]
    exact (isHomogeneous_X F i).mul hg
  obtain ⟨f, hc, hf, hchart, hpre⟩ := reembed_map A e he (X i * g) hp
  obtain ⟨c, hcpos, hsep⟩ := global_separation p K A (e ≫ f) cor dense hf none
  refine ⟨c, hcpos, ?_⟩
  intro P n hn hP hi hne
  have hj : inChart (P.toMul.left ≫ e ≫ f) (diag i) := by
    change (P.toMul.left ≫ e) (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ U F (diag i)
    rw [hpre, basicOpen_forms_diag]
    exact hi
  have hv := diag_value e i g d f (hchart i) P.toMul.left hi hj
  rw [hδ] at hv
  obtain ⟨x, hx⟩ := normalized_exists (P.toMul.left ≫ e ≫ f)
  have hx0 := hx.chart (diag i) hj none
  rw [hv] at hx0
  have hxne : x none ≠ 0 := by
    rw [hx0]
    exact mul_ne_zero ((hx.mem _).mpr hj) hne
  have h := hsep P n hn hP ((hx.mem _).mp hxne) x hx
  rw [hx0, norm_mul] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hx.bound _))

end Q484.Projection.Veronese
