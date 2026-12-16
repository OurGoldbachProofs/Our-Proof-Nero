import Q484.Curve.DiagonalDerivative
import Q484.Geometry.ContinuousPull
import Q484.Geometry.TensorContinuous

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped TensorProduct Classical
variable {F R L : Type} [Field F] [CommRing R] [Algebra F R]
    [NontriviallyNormedField L] [Algebra F L] {Z : Scheme.{0}}

theorem eventually_continuous_sections [CompleteSpace L] (g : L → R →ₐ[F] L)
    (S : Finset R) (hs : Algebra.adjoin F (S : Set R) = ⊤)
    (ha : ∀ a ∈ S, AnalyticAt L (fun z => g z a) 0) :
    ∀ᶠ z in 𝓝 0, ∀ a, ContinuousAt (fun w => g w a) z := by
  have he : ∀ᶠ z in 𝓝 0, ∀ a : (S : Set R), AnalyticAt L (fun w => g w a.val) z :=
    Filter.eventually_all.mpr fun a => (ha a.val a.property).eventually_analyticAt
  filter_upwards [he] with z hz a
  have hm : a ∈ Algebra.adjoin F (S : Set R) := by rw [hs]; trivial
  induction hm using Algebra.adjoin_induction with
  | mem a ha => exact (hz ⟨a,ha⟩).continuousAt
  | algebraMap b => simp only [AlgHom.commutes]; exact continuousAt_const
  | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul a b _ _ ha hb => simp only [map_mul]; exact ha.mul hb

noncomputable def diagonalPair (g : L → R →ₐ[F] L) (f : Spec (.of (R ⊗[F] R)) ⟶ Z)
    (w z : L) : Spec (.of L) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (g w) (g z)
    (fun _ _ => Commute.all _ _)).toRingHom) ≫ f

theorem diagonal_continuity (g : L → R →ₐ[F] L) (f : Spec (.of (R ⊗[F] R)) ⟶ Z)
    (W : Z.Opens) {d : ℕ} (r : Fin d → Γ(Z, W))
    (hc : ∀ᶠ z in 𝓝 0, ∀ a, ContinuousAt (fun w => g w a) z)
    (h : ∀ z, diagonalPair g f z z (⊥ : PrimeSpectrum L) ∈ W) :
    (∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 z, diagonalPair g f w z (⊥ : PrimeSpectrum L) ∈ W) ∧
    (∀ᶠ z in 𝓝 0, ContinuousAt (fun w i => diagonalValue W (r i) (diagonalPair g f w z)) z) := by
  suffices hboth : ∀ᶠ z in 𝓝 0,
      (∀ᶠ w in 𝓝 z, diagonalPair g f w z (⊥ : PrimeSpectrum L) ∈ W) ∧
      ContinuousAt (fun w i => diagonalValue W (r i) (diagonalPair g f w z)) z from
    ⟨hboth.mono (fun _ hz => hz.1), hboth.mono (fun _ hz => hz.2)⟩
  filter_upwards [hc] with z hz
  let ev := fun w => (Algebra.TensorProduct.lift (g w) (g z)
    (fun _ _ => Commute.all _ _)).toRingHom
  have he (a) : ContinuousAt (fun w => ev w a) z :=
    continuousAt_tensor_lift z g (fun _ => g z) hz (fun _ => continuousAt_const) a
  have hp (s : Γ(Z, W)) := continuousPull f W s ev z he (h z)
    (fun w => diagonalValue W s (diagonalPair g f w z))
    (Eventually.of_forall fun _ hw => dite_eq_left hw)
  exact ⟨(hp 0).2, continuousAt_pi.mpr fun i => (hp (r i)).1⟩

end Q484.Curve



