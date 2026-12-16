import Q484.Local.DiscJet
import Q484.Local.DiscPowers

namespace Q484.Local
open MvPolynomial

variable {n l : ℕ} {F : Type} [CommRing F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)

theorem discSubstitution_coeff_zero (i : Fin l) :
    (discSubstitution h x i).coeff 0 = 0 := by
  change constantCoeff (discSubstitution h x i) = 0
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with _ | ⟨_ | c,r⟩ <;> simp [discSubstitution]

theorem discOrder (v : Fin n → F) (k j : Fin l → ℕ) (a : Fin n → ℕ)
    (hk : (∑ i, j i) + (∑ i, a i) < ∑ i, k i) :
    (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a) = 0 := by
  have hz := discMonomial_coeff_zero (discSubstitution h x) k
    (discSubstitution_coeff_zero h x) (discIndex j a) (by rwa [discIndex_degree])
  have he := congrArg (eval (discParameter v)) hz
  rw [← MvPolynomial.coeff_map, discMonomial_map, map_zero] at he
  simpa only [discSubstitution_eval] using he

end Q484.Local
