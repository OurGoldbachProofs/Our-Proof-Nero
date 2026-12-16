import Q484.HeightGrid.PairedSite
import Q484.HeightGrid.NetworkSelect

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Polynomial Real
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

structure SiteNetwork (places : Finset V) (t m : ℕ) (lift : V → N → F)
    (model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (base overhead β : ℝ) where
  S : Type
  [fs : Fintype S]
  B : S → Type
  [fb : ∀ i, Fintype (B i)]
  A : Type
  [na : Nonempty A]
  [nl : Nonempty (↥places × N × (F →ₐ[L] ℂ))]
  σ : Type
  reindex : ((Fin t → X) × (Fin t → Y)) ≃ (∀ i, B i)
  d : ℕ
  r : ℕ
  z : σ → ℂ
  mask : σ → Option Bool
  masked : ∀ i b, mask i = some b → z i = if b then 1 else 0
  hm : m ≤ r*d
  a : ↥places × N × (F →ₐ[L] ℂ) → MvPolynomial σ ℤ
  T : ↥places × N × (F →ₐ[L] ℂ) → X × Y → MvPolynomial σ ℤ
  ha : ∀ k, MvPolynomial.eval₂ (Int.castRingHom ℂ) z (a k) = k.2.2 (lift k.1.val k.2.1)
  hT : ∀ k j, MvPolynomial.eval₂ (Int.castRingHom ℂ) z (T k j) =
        model k.1.val k.2.1 k.2.2 j.1 j.2
  degree : ∀ x, (networkPower t a T x).totalDegree ≤ d
  φ : A → ((∀ i, B i) → ℂ) → ℝ
  χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ
  mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n
  sumSites : ∀ b, SiteSum B (PairedIndex r d (↥places × N × (F →ₐ[L] ℂ))) (φ b)
  powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n * u + 1)) (χ b n)
  D : ℝ
  hD : 0 < D
  hb : 0 ≤ base
  ho : D * (log (Fintype.card (PairedIndex r d (↥places × N × (F →ₐ[L] ℂ)))) / log 2) ≤ overhead
  hv : ∀ Z, value Z = ⨆ b, D * (log (φ b (fun j => (Z (reindex.symm j) : ℂ))) / log 2)
  bound : ℝ
  mass : ℝ
  hM : 0 ≤ mass
  hb' : 1 ≤ bound
  hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ bound
  hr : ∀ i, ‖z i‖ ≤ 2^r
  hmass : ∀ x, let Q := networkPower t a T x
    (∑ i ∈ Q.support, ‖(Q.coeff i : ℂ)‖) ≤ mass
  budget : Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((d : ℝ) * (2 / (2 : ℝ)^r) * bound^d))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (r : ℝ) + 1))^d) / (2 : ℝ)^m) ≤ β
  degenerate : ∀ u v : σ → Fin (2*r+1) → ℤ,
    (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) →
    (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
      radixEval r (fun i => gaussianDigit r (u i) (v i)) y (MvPolynomial.X i) =
        if b then 1 else 0) →
    ∃ (p : PairedIndex r d (↥places × N × (F →ₐ[L] ℂ)) → X × Y → ℂ[X])
      (e : PairedIndex r d (↥places × N × (F →ₐ[L] ℂ)) → ℕ),
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k : Fin (2*r*d+1) × (↥places × N × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
        radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j)) ∧
      (∀ k : Fin (2*r*d+1) × (↥places × N × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
        star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j))) ∧
      (∀ b k, ∀ w : ℂ, w ≠ 0 →
        D * (log (φ b (fun j => ∏ i, (p k ((reindex.symm j).1 i,(reindex.symm j).2 i)).eval w))
          / log 2) ≤ base)

set_option maxHeartbeats 1800000 in
theorem SiteNetwork.select (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    {places : Finset V} {t m : ℕ} {lift : V → N → F}
    {model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ}
    {value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ}
    {base overhead β : ℝ} (s : SiteNetwork places t m lift model value base overhead β) :
    ∃ (support : ((Fin t → X) × (Fin t → Y)) → Finset ℤ)
      (coeff : ((Fin t → X) × (Fin t → Y)) → ℤ → ℤ)
      (rounded : ((Fin t → X) × (Fin t → Y)) → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖(∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob slotCoord t
          (fun l k => pairedCoordinates (model v i) τ (l,k))) - traceVector rounded‖ ≤ β ∧
      Nonempty (ModelData ((Fin t → X) × (Fin t → Y)) rounded (value rounded) base overhead) := by
  letI := s.fs
  letI := s.fb
  letI := s.na
  letI := s.nl
  refine marked_network_select s.reindex t s.d s.r m s.z s.hm s.mask s.masked s.a s.T s.degree
    (fun j i => ((s.reindex.symm j).1 i,(s.reindex.symm j).2 i))
    s.φ s.χ s.mult s.sumSites s.powSites s.D base overhead s.hD s.hb s.ho value s.hv
    _ s.bound s.mass β s.hM s.hb' s.hz s.hr s.hmass ?_ s.budget s.degenerate
  simpa only [Equiv.symm_apply_apply] using paired_site imag hi places t lift model s.z s.a s.T s.ha s.hT

end Q484.HeightGrid

