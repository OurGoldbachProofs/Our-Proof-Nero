import Q484.Signed.CMMarkRaw
import Q484.Signed.CMMarkDyadicCoeff

namespace Q484.Signed
open Q484.Local Q484.Readout Q484.Arch Q484.HeightGrid Q484.Division MvPolynomial
open NumberField IsDedekindDomain
open scoped Classical

variable {I J F Base V Λ Y : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [DecidableEq Λ]
    [Nonempty (MarkParam I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (w : ↥(primesOverFinset place (𝓞 F)))
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* receiveField F p place w}
    {R : MarkParam I J → ℝ}
    {base N factor cut d e j r l bits u v : ℕ} {A : ℝ}

set_option maxHeartbeats 2400000 in
theorem cm_mark_raw_receive (S : Finset (Fin l → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (idx : Y ≃ Λ × ↥S) (π : Equiv.Perm Λ)
    (q : MvPolynomial V F) (a : Λ → V → (Fin l → ℕ) → F)
    (U : Matrix Y Y F) (hu : U = shiftedJet S idx π (fun i => letterCoeff q (a i)))
    (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (root : F) (hr : root^2 = -1)
    (hden : ∀ m, ∃ a b : ℤ, (2:F)^bits * q.coeff m = (a:F)+(b:F)*root)
    (h₁ : u ≤ e+r) (h₂ : v ≤ e+r) (hd : 2^bits ∣ base^u*N^v)
    (hM : ∀ i b, MatrixExpansion c φ R base N factor cut d j A
      (cmJetMatrix S (fun t => algebraMap F (receiveField F p place w) (a i b t))))
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) :
    MatrixExpansion c φ R base N factor cut (q.totalDegree*d+e) (q.totalDegree*j+r)
      (A^q.totalDegree*((if p = 2 then (2:ℝ) else 1)^bits))
      (U.map (algebraMap F (receiveField F p place w))) := by
  refine cm_mark_raw _ S hS idx π q a U hu hM ?_ hR hA (pow_nonneg (by split <;> norm_num) _)
  exact cm_mark_dyadic_coeff p place w (↥S) c φ R hφ q root hr hden h₁ h₂ hd

end Q484.Signed
