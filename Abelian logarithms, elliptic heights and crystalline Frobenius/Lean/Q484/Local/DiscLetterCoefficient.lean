import Q484.Local.DiscLetter
import Q484.Local.DiscCoordinates
import Q484.Local.DiscCoefficient
import Q484.Local.DiscLetterGauss

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread MvPolynomial

theorem discLetterCoefficient {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NormedField L] {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ) (x : FullGrid (Fin n) N) (σ : F →+* L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {δ H M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H)
    (hx : ‖σ ((x.1.val : F) / N)‖ ≤ 1)
    (hb : ∀ (keep : chartKeep C 0 label x) (r : Option (Fin n)) (t : ρ) (m : Fin n → ℕ),
      ‖σ (sectionJet C D (gridBlock 0 label x r) (keep r) (C.coord t) m)‖ *
        δ ^ (∑ u, m u) ≤ H)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (j : Fin l → ℕ) (b : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    ‖σ ((discLetter h C label i e D q A J x j).coeff b)‖ ≤
      M * H ^ q.totalDegree / δ ^ (A+J) := by
  have hc := letterCoordinates_gauss C 0 label i e D x σ hd.le hd1 hH hx hb
  have hp := discLetterGauss σ ultra q _ hd.le hH hc hq
  rw [← MvPolynomial.coeff_map, discLetter_map]
  by_cases keep : chartKeep C 0 label x
  · rw [if_pos keep]
    simp only [map_div₀, map_natCast] at hx
    exact discCoefficient h _ _ A J ultra hd hd1 hx hp j b
  have hm := (norm_nonneg _).trans (hq 0)
  simpa [keep] using (show (0 : ℝ) ≤ M * H ^ q.totalDegree / δ ^ (A+J) by positivity)

end Q484.Local
