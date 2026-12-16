import Q484.CrystalFull.ResidueConjugate
import Q484.CrystalFull.ResidueSquares
import Q484.CrystalFull.ResidueSurjective
import Q484.CrystalFull.ResidueStabilizer

namespace Q484.CrystalFull
open IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsGalois ℚ K]

set_option maxHeartbeats 900000 in
theorem lift_residue_automorphism (V : ValuationSubring K) (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField V) p] (ρ : ResidueField V ≃+* ResidueField V) :
    ∃ (g : K ≃ₐ[ℚ] K) (σ : V ≃+* V),
      (residue V).comp σ.toRingHom = ρ.toRingHom.comp (residue V) ∧
      V.toSubring.subtype.comp σ.toRingHom = g.toRingEquiv.toRingHom.comp V.toSubring.subtype := by
  let f := integral_reduction V
  have surj : Function.Surjective f := integral_reduction_surjective V p
  let e := RingHom.quotientKerEquivOfSurjective surj
  obtain ⟨g,hg⟩ := integral_stabilizer_lift (RingHom.ker f) ((e.trans ρ).trans e.symm)
  have action (x : integralClosure ℤ K) :
      ∃ y : integralClosure ℤ K, g x.val = y.val ∧ f y = ρ (f x) := by
    obtain ⟨y,hy,eq⟩ := hg x
    refine ⟨y,hy,?_⟩
    change e (Ideal.Quotient.mk (RingHom.ker f) y) = ρ (e (Ideal.Quotient.mk (RingHom.ker f) x))
    rw [eq]
    exact e.apply_symm_apply _
  have center (x : integralClosure ℤ K) :
      x ∈ valuation_center V ↔ ∃ y : integralClosure ℤ K, g x.val = y.val ∧ y ∈ valuation_center V := by
    obtain ⟨y,hy,eq⟩ := action x
    rw [← integral_reduction_ker]
    constructor
    · intro hx
      refine ⟨y,hy,?_⟩
      change f x = 0 at hx
      change f y = 0
      rw [eq,hx,map_zero]
    · rintro ⟨z,hz,hz'⟩
      have ey : y = z := Subtype.ext (hy.symm.trans hz)
      subst z
      change f y = 0 at hz'
      change f x = 0
      exact ρ.injective (eq.symm.trans (hz'.trans (map_zero ρ).symm))
  let σ := valuation_ring_transport V V g (valuation_of_center_conjugate V V g center)
  refine ⟨g,σ,?_,RingHom.ext fun _ => rfl⟩
  apply RingHom.ext
  intro a
  obtain ⟨x,hx⟩ := surj (residue V a)
  obtain ⟨y,hy,eq⟩ := action x
  have he : σ (integral_in_valuation V x) = integral_in_valuation V y := Subtype.ext hy
  have hσ : ResidueField.mapEquiv σ (residue V (integral_in_valuation V x)) = ρ (f x) := by
    change residue V (σ (integral_in_valuation V x)) = _
    rw [he]
    exact eq
  change ResidueField.mapEquiv σ (f x) = ρ (f x) at hσ
  rw [hx] at hσ
  exact hσ

end Q484.CrystalFull
