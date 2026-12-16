import Q484.Mixed.OrderedGauss
import Q484.Mixed.DirectionCompare
import Q484.Mixed.ExplicitMulti


open Filter Topology Q484.Local
namespace Q484.Mixed
open Q484.AddGauss
noncomputable section

variable {K R G σ : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [CommRing R] [Algebra K R] [AddCommGroup G] {d : ℕ}

set_option maxHeartbeats 1500000 in
theorem descended_axes (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Fintype σ]
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (S : G → Prop) (ev : G → R → K)
    (bound : ∀ y, S y → ∀ f s, ChartBound (K := K) X w f s → ‖ev y f‖ ≤ s)
    (e : (Fin d → K) → G)
    (ha : ∀ᶠ z in 𝓝 (0 : Fin d → K), e z = ∑ i, e (Pi.single i (z i)))
    (D : Fin d → R →+ R)
    (constants : ∀ i (a : K), D i (algebraMap K R a) = 0)
    (leibniz : ∀ i a b, D i (a*b) = D i a * b + a * D i b)
    (axes : ∀ i, ∀ᶠ z : K in 𝓝 0, ∀ y, S y →
      S (y + e (Pi.single i z)) ∧ ∀ f, ev (y + e (Pi.single i z)) f =
        ∑' n : ℕ, ev y (algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] f) * z ^ n)
    {U : Type} (val : G → U → K) (D₀ : Fin d → U → U) (X₀ : σ → U)
    (scale : ℕ → U → U)
    (hK : ∀ i y, S y → ∀ s, HasDerivAt (fun t => val (y + e (Pi.single i t)) s) (val y (D₀ i s)) 0)
    (hx : ∀ i y, S y → ev y (X i) = val y (X₀ i))
    (hscale : ∀ (n : ℕ) f g, (∀ y, S y → ev y f = val y g) → ∀ y, S y →
      ev y (algebraMap K R (n.factorial : K)⁻¹ * f) = val y (scale n g)) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, S y →
      (∀ z, ‖z‖ ≤ r → S (y + e z)) ∧
      ∀ i, orderedGauss (fun z => ev (y + e z) (X i)) r (w i)
        (fun m => val y (orderedDeriv (fun j n f => scale n ((D₀ j)^[n] f)) m (X₀ i))) := by
  obtain ⟨r,hr,H⟩ := ordered_gauss_of_axes p X w hw gen S ev bound e ha D constants leibniz axes
  let P : R → U → Prop := fun f g => ∀ y, S y → ev y f = val y g
  have diff (i : Fin d) (f : R) (g : U) (h : P f g) : P (D i f) (D₀ i g) :=
    direction_compare p X w hw gen S ev bound (fun j t => e (Pi.single j t)) D constants
      leibniz axes val D₀ hK i f g h
  let B := fun i (n : ℕ) f => algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] f
  let B₀ := fun i (n : ℕ) f => scale n ((D₀ i)^[n] f)
  have same (i : Fin d) (n : ℕ) (f : R) (g : U) (h : P f g) : P (B i n f) (B₀ i n g) :=
    divided_compare P (D i) (D₀ i) (diff i)
      (fun n f => algebraMap K R (n.factorial : K)⁻¹ * f) scale hscale n h
  refine ⟨r,hr,fun y hy => ⟨(H y hy).1, fun i => ?_⟩⟩
  have eq : (fun m => ev y (orderedDeriv B m (X i))) =
      (fun m => val y (orderedDeriv B₀ m (X₀ i))) :=
    funext fun m => orderedDeriv_compare P B B₀ same m (hx i) y hy
  rw [← eq]
  exact (H y hy).2 i

end
end Q484.Mixed
