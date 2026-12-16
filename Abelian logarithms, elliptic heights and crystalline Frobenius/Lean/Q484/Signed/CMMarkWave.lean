import Q484.Signed.CMMarkJet
import Q484.Division.Receive

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth Q484.Division NumberField IsDedekindDomain MvPolynomial

variable {F Base I J X Y : Type} [Field F] [NumberField F]
    [Nonempty (MarkParam I J)]

theorem cm_mark_wave_constant {L : Type} [NormedField L] [IsUltrametricDist L]
    (p : ℕ) [hp : Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* L)
    (R : MarkParam I J → ℝ) (σ : F →+* L) (hφ : ∀ x, φ (C x) = σ x)
    (M : Matrix X Y F) {base N factor cut deg jet u v k e : ℕ}
    (hk : k ≤ jet) (hu : u ≤ deg+jet) (hv : v ≤ deg+jet)
    (hd : p^(2*e) ∣ base^u*k.factorial*N^v)
    {D : Ideal (𝓞 F)} (hD : D = Ideal.span {(↑(p^(2*e)) : 𝓞 F)})
    (hint : ∀ i j, IdealClears D (M i j)) :
    MatrixExpansion c φ R base N factor cut deg jet ((p : ℝ)^(2*e)) (M.map σ) := by
  subst D
  refine cm_constant_den c φ R σ hφ M hk hu hv (by positivity) hd hint ?_
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [Nat.cast_pow,norm_pow,hn,inv_pow,inv_mul_cancel₀ (pow_pos pos _).ne']

variable [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (w : ↥(primesOverFinset place (𝓞 F)))

theorem cm_mark_wave_factorial
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* receiveField F p place w)
    (R : MarkParam I J → ℝ) (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (M : Matrix X Y F) {base N factor cut deg jet u v k e : ℕ}
    (hk : k ≤ jet) (hu : u ≤ deg+jet) (hv : v ≤ deg+jet)
    (hd : p^(2*e) ∣ base^u*k.factorial*N^v)
    {D : Ideal (𝓞 F)} (hD : D = Ideal.span {(↑(p^(2*e)) : 𝓞 F)})
    (hint : ∀ i j, IdealClears D (M i j)) :
    MatrixExpansion c φ R base N factor cut deg jet ((p : ℝ)^(2*e))
      (M.map (algebraMap F (receiveField F p place w))) :=
  cm_mark_wave_constant p (receive_norm_cast F p place w) c φ R _ hφ M hk hu hv hd hD hint

theorem cm_mark_wave
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* receiveField F p place w)
    (R : MarkParam I J → ℝ) (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (M : Matrix X Y F) {base N factor cut deg jet u v e : ℕ}
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hd : p^(2*e) ∣ base^u*N^v)
    {D : Ideal (𝓞 F)} (hD : D = Ideal.span {(↑(p^(2*e)) : 𝓞 F)})
    (hint : ∀ i j, IdealClears D (M i j)) :
    MatrixExpansion c φ R base N factor cut deg jet ((p : ℝ)^(2*e))
      (M.map (algebraMap F (receiveField F p place w))) :=
  cm_mark_wave_factorial p place w c φ R hφ M (Nat.zero_le _) hu hv
    (by simpa using hd) hD hint

end Q484.Signed
