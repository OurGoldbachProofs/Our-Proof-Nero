import Q484.Curve.AffineGerm
import Q484.Geometry.CoordProject

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L] [Algebra F L]

private theorem eval_comp_eq {X Z : Scheme.{0}} (p : Z ⟶ X)
    (U : X.Opens) (W : Z.Opens) (hp : W ≤ p ⁻¹ᵁ U) (a : Γ(X, U))
    (b : Spec (.of L) ⟶ Z) (hb : b (⊥ : PrimeSpectrum L) ∈ W)
    (x : Spec (.of L) ⟶ X) (hx : x (⊥ : PrimeSpectrum L) ∈ U)
    (he : b ≫ p = x) :
    sectionValue W (p.appLE U W hp a) b hb = sectionValue U a x hx := by
  subst x
  exact sectionValue_pullLE p U W hp a b hb

private theorem deriv_of_difference {d : ℕ} (f r : L → Fin d → L) (z : L)
    (hc : ContinuousAt r z) (h : ∀ᶠ w in 𝓝 z, f w = (w - z) • r w) :
    HasDerivAt f (r z) z := by
  have hz : f z = 0 := by simpa using h.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hc.continuousWithinAt (s := {z}ᶜ)).tendsto.congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn
  have hn' : w ≠ z := hn
  change r w = (w - z)⁻¹ • (f w - f z)
  rw [hz, sub_zero, hw, inv_smul_smul₀ (sub_ne_zero.mpr hn')]

noncomputable def diagonalValue {Z : Scheme.{0}} (W : Z.Opens) (a : Γ(Z, W))
    (b : Spec (.of L) ⟶ Z) : L :=
  if h : b (⊥ : PrimeSpectrum L) ∈ W then sectionValue W a b h else 0

set_option maxHeartbeats 2000000 in
theorem diagonal_derivative
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (hg : Function.Injective (ambientEval U (x 0) (hx 0)))
    (hd : ∀ a, DifferentiableAt L (fun z => ambientEval U (x z) (hx z) a) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)
    {J : AbelianVariety F} (Y : VectorExtension J) {d : ℕ} (C : Y.parameters (Fin d))
    (y : L → Y.ambientPoints L)
    (Z : Scheme.{0}) (W : Z.Opens) (p q : Z ⟶ X.left) (D : Z ⟶ Y.total.left)
    (Δ : X.left ⟶ Z) (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ U)
    (hD : W ≤ D ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (r : Fin d → Γ(Z, W))
    (hfactor : ∀ i, D.appLE C.U W hD (C.coord i) =
      (p.appLE U W hp t - q.appLE U W hq t) * r i)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (h₁ : ∀ w z, pair w z ≫ p = (x w).left)
    (h₂ : ∀ w z, pair w z ≫ q = (x z).left)
    (hdiff : ∀ w z, pair w z ≫ D = (y w - y z).toMul.left)
    (hdiag : ∀ z, pair z z = (x z).left ≫ Δ)
    (hw : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 z, pair w z (⊥ : PrimeSpectrum L) ∈ W)
    (hr : ∀ᶠ z in 𝓝 0, ContinuousAt (fun w i => diagonalValue W (r i) (pair w z)) z) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => Y.ambientCoord C (y w - y z))
      (fun i => affineGermEval (fun v => ambientEval U (x v) (hx v)) z
        (algebraMap Γ(X.left, U) K (Δ.appLE W U hΔ (r i)))) z := by
  have hreg := Filter.eventually_all.mpr (fun i => affineGermEval_regular (K := K)
    (fun v => ambientEval U (x v) (hx v)) hg hd (Δ.appLE W U hΔ (r i)))
  filter_upwards [ht.eventually_nhds, hw, hr, hreg] with z htz hwz hrz hz
  have he : (fun i => affineGermEval (fun v => ambientEval U (x v) (hx v)) z
      (algebraMap Γ(X.left, U) K (Δ.appLE W U hΔ (r i)))) =
      (fun i => diagonalValue W (r i) (pair z z)) := by
    funext i
    rw [hz i, diagonalValue, dite_eq_left hwz.self_of_nhds]
    exact eval_comp_eq Δ W U hΔ (r i) (x z).left (hx z) (pair z z)
      hwz.self_of_nhds (hdiag z).symm
  rw [he]
  apply deriv_of_difference _ _ z hrz
  filter_upwards [htz, hwz] with w htw hw'
  have hy : (y w - y z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← hdiff w z]
    exact hD hw'
  funext i
  unfold VectorExtension.ambientCoord
  rw [dite_eq_left hy, Pi.smul_apply, smul_eq_mul, diagonalValue, dite_eq_left hw']
  unfold RegularChart.eval
  rw [← eval_comp_eq D C.U W hD (C.coord i) (pair w z) hw' _ hy (hdiff w z), hfactor i]
  have hmul (a b c : Γ(Z, W)) :
      sectionValue W ((a - b) * c) (pair w z) hw' =
      (sectionValue W a (pair w z) hw' - sectionValue W b (pair w z) hw') *
        sectionValue W c (pair w z) hw' := by
    unfold sectionValue
    rw [map_mul, map_mul, map_sub, map_sub]
  rw [hmul, eval_comp_eq p U W hp t _ hw' _ (hx w) (h₁ w z),
    eval_comp_eq q U W hq t _ hw' _ (hx z) (h₂ w z), htw, htz.self_of_nhds,
    add_sub_add_left_eq_sub]

end Q484.Curve

