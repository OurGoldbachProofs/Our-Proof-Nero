import Q484.Spectral.MeshFlux
import Q484.Spectral.PlanarDirection

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {J : Type} {r : ℕ} (P : ∀ R, J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
  (i : J → Bool × ℝ → Fin r) (δ : ℝ) (R : ℕ) (d : Bool × ℝ)

abbrev MeshInputLeg :=
  Σ e : J, Σ j : ↥((P R e).sites.erase (i e d)),
    Fin (R^3) × ↥(freeChecks R (P R e).sites j.val)

theorem meshLegFlux [Fintype J]
    (hs : ∀ a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ a, (P R a).m = (P 0 a).m) :
    (∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (P 0 e).sites.erase (i e d),
      ∑ y ∈ freeChecks R (P 0 e).sites j,
        direction d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) *
          (log ((P 0 e).m : ℝ) / log 2)) =
    ∑ z : MeshInputLeg P i R d,
      direction d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin z.2.2.2.val)) *
        (log (Fintype.card (ZMod (P R z.1).m) : ℝ) / log 2) := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ZMod.card]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hs a, ← hm a, Finset.sum_comm]
  rw [← Finset.sum_attach ((P R a).sites.erase (i a d))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_attach (freeChecks R (P R a).sites j.val)] <;> rfl

end
end Q484.Spectral
