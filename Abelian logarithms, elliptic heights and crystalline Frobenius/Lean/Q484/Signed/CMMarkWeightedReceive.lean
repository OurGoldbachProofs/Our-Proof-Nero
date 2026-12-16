import Q484.Signed.CMMarkWeightedRaw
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
    {base N factor cut d e j r l bits u v g h n : ℕ} {A B : ℝ}

set_option maxHeartbeats 2400000 in
theorem cm_mark_weighted_receive (S : Finset (Fin l → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (idx : Y ≃ Λ × ↥S) (π : Equiv.Perm Λ)
    (q : MvPolynomial V F) (a : Λ → V → (Fin l → ℕ) → receiveField F p place w)
    (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (root : F) (hr : root^2 = -1)
    (hden : ∀ m, ∃ a b : ℤ, (2:F)^bits * q.coeff m = (a:F)+(b:F)*root)
    (h₁ : u ≤ e+r) (h₂ : v ≤ e+r) (hd : 2^bits ∣ base^u*N^v)
    (hM : ∀ i b, CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d j A g h B
      (cmJetMatrix S (a i b)))
    (hn : ∀ t ∈ S, (∑ k, t k) ≤ n) (hb : 1 ≤ B)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) :
    MatrixExpansion c φ R base N factor cut (q.totalDegree*d+e+g*n) (q.totalDegree*j+r+h*n)
      (A^q.totalDegree*((if p = 2 then (2:ℝ) else 1)^bits)*B^n)
      (shiftedJet S idx π (fun i => letterCoeff (MvPolynomial.map (algebraMap F (receiveField F p place w)) q) (a i))) := by
  refine cm_mark_weighted_raw (algebraMap F (receiveField F p place w)) S hS idx π q a hM ?_ hn hb hR hA (pow_nonneg (by split <;> norm_num) _)
  intro m hm
  have eq : (Matrix.of fun _ _ : Unit => algebraMap F (receiveField F p place w) (q.coeff m)) =
      algebraMap F (receiveField F p place w) (q.coeff m) •
        (1 : Matrix Unit Unit (receiveField F p place w)) := by
    ext i j : 1
    cases i
    cases j
    simp
  rw [eq]
  exact cm_mark_dyadic_coeff p place w Unit c φ R hφ q root hr hden h₁ h₂ hd m hm

end Q484.Signed
