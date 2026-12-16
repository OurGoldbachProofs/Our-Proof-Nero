import Q484.FourierCut.Data
namespace Q484.FourierCut

open Matrix UnitAddTorus Q484.Arch

/-- A chart function, sampled away from the excluded set, yields an
operator decomposition on the same grid. Values in excluded rows
are arbitrary. The only algebraic inputs are the character basis and
its multiplication rule for every finite coefficient family. -/
theorem chart_grid_localization {A : Type*} [CommRing A] [Algebra ℂ A]
    {d N L R m H q J B : ℕ} {K η ρ δ : ℝ}
    {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hη : 0 < η)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (G : (Fin d → ℝ) → (Fin d → ℂ) → ℂ)
    (hthick : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ (G x) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      (∀ z ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖G x z‖ ≤ (2 : ℝ) ^ H) ∧
      F =ᶠ[nhds x] (fun y => G x (fun j => (y j : ℂ))))
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (hl : 0 < L) (hR : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (point : (Fin d → Fin N) → Fin d → ℝ)
    (a : (Fin d → Fin N) → (Fin d → ℕ) → ℂ) (bad : Finset (Fin d → Fin N))
    (hbad : bad.card * R ^ 40 ≤ Fintype.card (Fin d → Fin N))
    (hpoint : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ)
    (hjet : ∀ x ∉ bad, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      a x k = holoMultiDeriv v k (G (point x)) (fun j => (point x j : ℂ)) / ∏ i, ((k i).factorial : ℂ))
    (χ : (Fin d → ℤ) → A) (hχ : ∀ u w, χ (u + w) = χ u * χ w)
    (coord : A →ₗ[ℂ] ((↥S × (Fin d → Fin N)) → ℂ))
    (U V : Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ)
    (hinv : U * V = 1)
    (hv : ∀ x, (fun y => V y x) = coord (χ (frequency (fun j : ↥S => j.val) x)))
    (hf : ∀ (c : (Fin d → ℤ) → ℂ) t, swappedGridJet S
      (gridFourier L (fun x u => c u * realPhase (point x) u)
        (complexSymbol v axisFrequency)) *ᵥ coord t =
        coord ((∑ u ∈ retainedModes d L, c u • χ u) * t)) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S × (Fin d → Fin N))
    let n := Fintype.card (↥S × (Fin d → Fin N))
    let G := swappedGridJet S a
    ∃ E D P : Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ,
      U * (G - E) * V = D + P ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → D x y = 0) ∧
      P.rank * R ^ 40 ≤ (2 * d + 1) * n ∧
      ‖T E‖ ≤ n * (1 / 2 : ℝ) ^ q ∧
      ‖T D‖ ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H ∧
      ‖T P‖ ≤ ‖T U‖ * (‖T G‖ + n * (1 / 2 : ℝ) ^ q) * ‖T V‖ +
        (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  obtain ⟨g, hcoeff, hdec, hs⟩ :=
    chart_fourier_data hη hρ hδ hu G hthick hl ha hcut cost hB hd v hK hdir
  have hC : 0 ≤ (q : ℝ) / ρ + 2 * q / η := by positivity
  refine grid_localization S hj hl hR hn hm ha hC hcut cost hB hd (mFourierCoeff g)
    hcoeff (fun x => realPhase (point x)) (fun x => norm_realPhase (point x))
    (complexSymbol v axisFrequency) (norm_complexSymbol hdir) hdec a bad hbad ?_
    χ hχ coord U V hinv hv (hf _)
  intro x hx k hk
  rw [hjet x hx k hk]
  exact hs (point x) (hpoint x hx) k hk

end Q484.FourierCut
