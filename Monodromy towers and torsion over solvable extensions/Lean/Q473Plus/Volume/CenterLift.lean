import Q473Plus.Volume.Subdivision
import Q473Plus.Volume.BranchIdeal

namespace Q473Plus.Volume.Cartier.RefinedCone

open MvPolynomial
variable {r k d : ℕ} {L : AddSubgroup (Fin r → ℤ)} [Finite ((Fin r → ℤ) ⧸ L)]
    {v : Fin r → ℕ} (U : RefinedCone L v k d)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (g : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R)
    (f : R →ₐ[ℂ] MvPolynomial (Fin d) ℂ)

noncomputable def liftCenter : Ideal R :=
  Ideal.comap f.toRingHom (Ideal.span {X U.a})

theorem center_coordinates
    (comm : f.comp g = toricMap U.w X (fun _ => 1)) (i : Fin k) :
    g (X i) ∈ U.liftCenter f ↔ i = U.b := by
  rw [← U.center i]
  unfold liftCenter toricCenter
  rw [Ideal.mem_comap, Ideal.mem_comap, ← comm]
  rfl

theorem liftCenter_prime : (U.liftCenter f).IsPrime := by
  have h : (Ideal.span ({X U.a} : Set (MvPolynomial (Fin d) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero U.a)).mpr prime_X
  exact h.comap f.toRingHom

theorem unique_branch (comm : f.comp g = toricMap U.w X (fun _ => 1))
    {J : Ideal R} (least : IsLeast
      {Q : Ideal R | Q.IsPrime ∧ g (X U.b) ∈ Q} J) :
    ∃! c : (Ideal.span ({g (X U.b)} : Set R)).minimalPrimes, c.val ≤ U.liftCenter f := by
  have : (U.liftCenter f).IsPrime := U.liftCenter_prime f
  have hx := (U.center_coordinates g f comm U.b).mpr rfl
  exact branch_existsUnique (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    (branch_principal_least hx least)

end Q473Plus.Volume.Cartier.RefinedCone
