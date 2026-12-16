import Q484.Curve.StollPointPair
import Q484.Geometry.Trivial

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L] [Algebra F L]

private theorem stollEvalComp {X Z : Scheme.{0}} (p : Z ⟶ X)
    (U : X.Opens) (W : Z.Opens) (hp : W ≤ p ⁻¹ᵁ U) (a : Γ(X, U))
    (b : Spec (.of L) ⟶ Z) (hb : b (⊥ : PrimeSpectrum L) ∈ W)
    (x : Spec (.of L) ⟶ X) (hx : x (⊥ : PrimeSpectrum L) ∈ U)
    (he : b ≫ p = x) :
    sectionValue W (p.appLE U W hp a) b hb = sectionValue U a x hx := by
  subst x
  exact sectionValue_pullLE p U W hp a b hb

private theorem stollDerivDiff {d : ℕ} (f r : L → Fin d → L) (z : L)
    (hc : ContinuousAt r z) (h : ∀ᶠ w in 𝓝 z, f w = (w - z) • r w) :
    HasDerivAt f (r z) z := by
  have hz : f z = 0 := by simpa using h.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hc.continuousWithinAt (s := {z}ᶜ)).tendsto.congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn
  have hn' : w ≠ z := hn
  change r w = (w - z)⁻¹ • (f w - f z)
  rw [hz, sub_zero, hw, inv_smul_smul₀ (sub_ne_zero.mpr hn')]

set_option maxHeartbeats 1500000 in
theorem stollPointDerivative (X : Over (Spec (.of F))) (V : X.left.Opens)
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X)) (z : L) (t : Γ(X.left,V))
    (ht : ∀ᶠ w in 𝓝 z, ∃ hw : (x w).left (⊥ : PrimeSpectrum L) ∈ V,
      sectionValue V t (x w).left hw = w)
    {J : AbelianVariety F} (Y : VectorExtension J) {d : ℕ} (C : Y.parameters (Fin d))
    (y : L → Y.ambientPoints L)
    (Z : Scheme.{0}) (W : Z.Opens) (p q : Z ⟶ X.left) (D : Z ⟶ Y.total.left)
    (hp : W ≤ p ⁻¹ᵁ V) (hq : W ≤ q ⁻¹ᵁ V) (hD : W ≤ D ⁻¹ᵁ C.U)
    (r : Fin d → Γ(Z,W))
    (hfactor : ∀ i, D.appLE C.U W hD (C.coord i) =
      (p.appLE V W hp t - q.appLE V W hq t) * r i)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (h₁ : ∀ w z, pair w z ≫ p = (x w).left)
    (h₂ : ∀ w z, pair w z ≫ q = (x z).left)
    (hdiff : ∀ w z, pair w z ≫ D = (y w - y z).toMul.left)
    (hw : ∀ᶠ w in 𝓝 z, pair w z (⊥ : PrimeSpectrum L) ∈ W)
    (hr : ContinuousAt (fun w i => diagonalValue W (r i) (pair w z)) z) :
    HasDerivAt (fun w => Y.ambientCoord C (y w - y z))
      (fun i => diagonalValue W (r i) (pair z z)) z := by
  obtain ⟨hz,htz⟩ := ht.self_of_nhds
  apply stollDerivDiff _ _ z hr
  filter_upwards [ht,hw] with w htw hw'
  obtain ⟨hx,he⟩ := htw
  have hy : (y w - y z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← hdiff w z]
    exact hD hw'
  funext i
  unfold VectorExtension.ambientCoord
  rw [dite_eq_left hy, Pi.smul_apply, smul_eq_mul, diagonalValue, dite_eq_left hw']
  unfold RegularChart.eval
  rw [← stollEvalComp D C.U W hD (C.coord i) (pair w z) hw' _ hy (hdiff w z), hfactor i]
  have hmul (a b c : Γ(Z, W)) :
      sectionValue W ((a - b) * c) (pair w z) hw' =
      (sectionValue W a (pair w z) hw' - sectionValue W b (pair w z) hw') *
        sectionValue W c (pair w z) hw' := by
    unfold sectionValue
    rw [map_mul, map_mul, map_sub, map_sub]
  rw [hmul, stollEvalComp p V W hp t _ hw' _ hx (h₁ w z),
    stollEvalComp q V W hq t _ hw' _ hz (h₂ w z),he,htz]

end Q484.Curve
