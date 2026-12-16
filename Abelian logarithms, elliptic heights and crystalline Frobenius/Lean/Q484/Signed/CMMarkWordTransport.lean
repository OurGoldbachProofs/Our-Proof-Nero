import Q484.HeightGrid.MarkWord
import Q484.Signed.CMMarkTransportOver

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Readout Q484.Division
  MvPolynomial NumberField IsDedekindDomain

variable {I J F X Y L M : Type} [Field F] [NumberField F]
    [NormedField L] [NormedField M]
    {c : I → F} {R : MarkParam I J → ℝ} {base N factor cut d j : ℕ} {B : ℝ}

theorem cm_mark_word_transport_iff (ρ : L →+* M) (hρ : Isometry ρ)
    (σ : F →+* L) (x : MarkParam I J → L) (A : Matrix X Y L) :
    MatrixExpansion c ((eval (ρ ∘ x)).comp (MvPolynomial.map (ρ.comp σ))) R
      base N factor cut d j B (A.map ρ) ↔
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut d j B A := by
  have hn (a : L) : ‖ρ a‖ = ‖a‖ := by
    simpa only [map_zero,dist_zero_right] using hρ.dist_eq a 0
  have he (P : MvPolynomial (MarkParam I J) F) :
      eval (ρ ∘ x) (MvPolynomial.map (ρ.comp σ) P) = ρ (eval x (MvPolynomial.map σ P)) := by
    rw [eval_map,eval_map,eval₂_comp_left]
  have hs (f : ℕ → L) (a : L) :
      HasSum (fun i => ρ (f i)) (ρ a) ↔ HasSum f a :=
    hρ.isUniformInducing.isInducing.hasSum_iff (g := ρ) f a
  unfold MatrixExpansion
  simp only [Matrix.map_apply,RingHom.comp_apply,he,hn,hs]

theorem cm_mark_word_transport (ρ : L →+* M) (hρ : Isometry ρ)
    (σ : F →+* L) (τ : F →+* M) (hσ : ρ.comp σ = τ)
    (x : MarkParam I J → L) (y : MarkParam I J → M) (hy : ρ ∘ x = y)
    (A : Matrix X Y L)
    (h : MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut d j B A) :
    MatrixExpansion c ((eval y).comp (MvPolynomial.map τ)) R base N factor cut d j B (A.map ρ) := by
  rw [← hσ,← hy]
  exact (cm_mark_word_transport_iff ρ hρ σ x A).mpr h

end Q484.Signed
