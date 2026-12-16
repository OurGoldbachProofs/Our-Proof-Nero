import Q473Plus.Cad.CoverLang
import Q473Plus.Cad.EtaleFiber

open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set

namespace Q473Plus.Cad

variable {k : Type} [Field k] {R S B G : Type*} [CommRing R] [CommRing S]
  [Algebra R S] [CommRing B] [Group G] {N : ℕ}

theorem fiber_coordinates (F : Type) [Field F] [Algebra F k]
    (K : IntermediateField F k) [IsGalois K k] [Algebra K B]
    [MulAction G (B →ₐ[K] k)] (σ : (k ≃ₐ[K] k) →* G)
    (y : B →ₐ[K] k) (T : Subgroup G)
    (stabilizer : ∀ g : G, g ∈ T ↔ g • y = y)
    (action : ∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b)
    (inc : σ.range ≤ T)
    (q : MvPolynomial (Fin N) k →+* S) (surj : Function.Surjective q)
    (v : S →+* k) (base : R →+* k) (pull : ∀ r, v (algebraMap R S r) = base r)
    (c : Fin N → B) (coords : ∀ i, v (q (X i)) = y (c i))
    (const : ∀ a, v (q (C a)) = a)
    (Y : Set (Fin N → k)) (cut : ∀ z, (∀ P, q P = 0 → eval z P = 0) → z ∈ Y)
    (ev : (Fin N → k) → S →+* k)
    (he : ∀ z ∈ Y, ∀ P, ev z (q P) = eval z P) :
    ∃ z ∈ points (K : Set k) Y, ∀ r, ev z (algebraMap R S r) = base r := by
  obtain ⟨u,hu⟩ := descend_fiber y (fun ω b => by
    rw [action, (stabilizer _).mp (inc ⟨ω,rfl⟩)])
  let z := fun i => y (c i)
  have eq : v.comp q = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, const, eval_C]
    · intro i
      rw [RingHom.comp_apply, coords, eval_X]
  have hz : z ∈ Y := cut z (fun P hp => by rw [← eq, RingHom.comp_apply, hp, map_zero])
  refine ⟨z, ⟨hz, fun i => ?_⟩, fun r => ?_⟩
  · exact (show (u (c i) : k) = z i from hu (c i)) ▸ (u (c i)).property
  · obtain ⟨P,hP⟩ := surj (algebraMap R S r)
    rw [← pull, ← hP, he z hz, ← eq, RingHom.comp_apply]

end Q473Plus.Cad
