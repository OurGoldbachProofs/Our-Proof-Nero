import Q484.Local.WeightedLetterIdentity
import Q484.Readout.KeepTube
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000
include h hD in
theorem nodeLetterGerm {N d : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (x : FullGrid (Fin n) N) (hx : chartKeep C 0 label x)
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L) :
    ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => ψ (letterCoeff q (letterCoordinates C 0 label i e D x) k) *
        ∏ j, ξ j ^ k j)
        (MvPolynomial.eval (Sum.elim (fun _ => (x.1.val : ℂ) / N + ξ i)
          (fun ji : Option (Fin n) × ρ => sectionAt C (C.coord ji.2)
            (restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x ji.1) +
              exp (t.symm (fun r => ξ (e ji.1 r))))))
          (MvPolynomial.map ψ.toRingHom q)) := by
  have hs : ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ), ∀ j u,
      HasSum (fun k => ψ (sectionJet C D (gridBlock 0 label x j) (hx j) (C.coord u) k) *
        ∏ r, ξ (e j r) ^ k r)
        (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow ψ)
          (gridBlock 0 label x j) + exp (t.symm (fun r => ξ (e j r))))) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro u
    obtain ⟨R,hR,hr⟩ := sectionJet_hasSum C h t D hD ψ _ (hx j) (C.coord u)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨R,hR,?_⟩
    intro ξ hξ
    apply hr
    rw [dist_zero_right] at hξ
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr
      (fun r => norm_le_pi_norm ξ (e j r))) hξ
  filter_upwards [hs] with ξ hξ
  apply letterCoeff_sum ψ.toRingHom q (letterCoordinates C 0 label i e D x) ξ
  intro u
  rw [letterCoordinates, dif_pos hx]
  rcases u with ⟨⟩ | ⟨j,v⟩
  · simpa only [Sum.elim_inl, map_div₀, map_natCast] using
      affineJet_hasSum ((x.1.val : L) / N) i ψ.toRingHom ξ
  · exact inflateJet_hasSum ψ.toRingHom (e j) _ ξ (hξ j v)

end
end Q484.Readout

