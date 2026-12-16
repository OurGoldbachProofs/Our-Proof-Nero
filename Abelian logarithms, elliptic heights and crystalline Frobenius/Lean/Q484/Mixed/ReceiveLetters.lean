import Q484.Mixed.ReceiveWaves
import Q484.Mixed.WaveLetter

namespace Q484.Mixed
open IsDedekindDomain Q484.Division Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField

set_option maxHeartbeats 1800000 in
theorem receive_letters {K F L V G D : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [NormedField L] [CompleteSpace L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F a ≤ 1)
    (point : ∀ v, V → closureField (σ v))
    {m₀ s₀ : ℕ} {y : ℝ}
    (M : ∀ v, waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (closureField (σ v)))
    (raw : waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (MvPolynomial V F))
    (π : ↥(primesOverFinset place (𝓞 F)) → Equiv.Perm (G × D))
    {d : ℕ} {m prec : ℝ}
    (block : ∀ u i j, i.1 ≠ j.1 → raw u i j = 0)
    (h : ∀ v u i j, (raw u i j).totalDegree ≤ d ∧
      ‖(M v u - ((waveShear (π v) (raw u)).map
        (MvPolynomial.map (closureFieldMap (σ v)).toRingHom)).map (eval (point v))) i j‖ ≤
        (2:ℝ)^(-40 * prec) ∧ ‖M v u i j‖ ≤ (2:ℝ)^m) :
    let places := primesOverFinset place (𝓞 F)
    let B := receiveField F p place
    ∃ e : ∀ v, B v ≃+* closureField (σ v), ∃ x : ∀ v, V → B v,
    ∃ original : ∀ v, waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (B v),
    (∀ v, Isometry (e v) ∧ (∀ a : F, e v (algebraMap F (B v) a) = closureFieldMap (σ v) a) ∧
      e v ∘ x v = point v ∧ ∀ u, (original v u).map (e v) = M v u) ∧
    (∀ q z (i j : G × D), i.1 ≠ j.1 → letterRaw raw q z i j = 0) ∧
    (∀ (u : waveDomain m₀ s₀ y) i j, (letterRaw raw u.1.1 u.1.2 i j).totalDegree ≤ d) ∧
    (∀ v : ↥places, ∀ (u : waveDomain m₀ s₀ y) i j,
      ‖(original v u - ((waveShear (letterPermutation places π v.val)
        (letterRaw raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (B v)))).map
          (eval (x v))) i j‖ ≤ (2:ℝ)^(-40 * prec)) ∧
    (∀ v u i j, ‖original v u i j‖ ≤ (2:ℝ)^m) := by
  intro places B
  choose e he ha x hx original ho hb using fun v =>
    receive_waves p place v (σ v) hn (hc v) (point v) (M v) raw (π v)
      ((2:ℝ)^(-40 * prec)) ((2:ℝ)^m) (fun u i j => (h v u i j).2)
  refine ⟨e,x,original,fun v => ⟨he v,ha v,hx v,ho v⟩,?_⟩
  exact wave_letter places (placesAbove_nonempty (NeZero.ne place)) B
    (fun v => algebraMap F (B v)) x π raw original (m := m) (prec := prec) block
    (fun v u i j => ⟨(h v u i j).1,hb v u i j⟩)

end Q484.Mixed

