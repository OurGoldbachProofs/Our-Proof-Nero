import Q484.AddGauss.Operator
import Q484.Local.FlowTangent
import Q484.Geometry.LocalNorm

open Filter Topology Q484.Local Q484.AddGauss Q484.Geometry
namespace Q484.Mixed

theorem direction_compare (p : ℕ) [Fact p.Prime]
    {L R G σ U : Type} [NontriviallyNormedField L] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [CommRing R] [Algebra L R] [AddCommGroup G]
    [Fintype σ] {d : ℕ}
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : Function.Surjective (MvPolynomial.aeval (R := L) X))
    (S : G → Prop) (ev : G → R → L)
    (bound : ∀ y, S y → ∀ f s, ChartBound (K := L) X w f s → ‖ev y f‖ ≤ s)
    (a : Fin d → L → G) (B : Fin d → R →+ R)
    (constants : ∀ i (l : L), B i (algebraMap L R l) = 0)
    (leibniz : ∀ i f g, B i (f*g) = B i f * g + f * B i g)
    (step : ∀ i, ∀ᶠ z : L in 𝓝 0, ∀ y, S y →
      S (y + a i z) ∧ ∀ f, ev (y + a i z) f =
        ∑' n : ℕ, ev y (algebraMap L R (n.factorial : L)⁻¹ * (B i)^[n] f) * z ^ n)
    (val : G → U → L) (D : Fin d → U → U)
    (hK : ∀ i y, S y → ∀ s, HasDerivAt (fun t => val (y + a i t) s) (val y (D i s)) 0)
    (i : Fin d) (f : R) (s : U) (heq : ∀ y, S y → ev y f = val y s)
    (y : G) (hy : S y) : ev y (B i f) = val y (D i s) := by
  obtain ⟨δ,hδ,op⟩ := operatorRadius p X w hw gen B constants leibniz
  obtain ⟨P,hP⟩ := gen f
  obtain ⟨M,hM⟩ := generatedChartBound X w P
  rw [hP] at hM
  let b := fun n : ℕ => ev y (algebraMap L R (n.factorial : L)⁻¹ * (B i)^[n] f)
  have hb (n : ℕ) : ‖b n‖ * δ ^ n ≤ M := by
    refine (mul_le_mul_of_nonneg_right (bound y hy _ _ (op i n f M hM))
      (pow_nonneg hδ.le n)).trans_eq ?_
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
  have h := flowSeriesDeriv (local_norm p L).2.1 b hδ hb
  have hd : HasDerivAt (fun t => val (y + a i t) s) (b 1) 0 := by
    apply h.congr_of_eventuallyEq
    filter_upwards [step i] with t ht
    exact (heq _ (ht y hy).1).symm.trans ((ht y hy).2 f)
  simpa [b] using hd.unique (hK i y hy s)

end Q484.Mixed
