import Q473Plus.Surface.BracketFullSim

namespace Q473Plus.Surface
open Matrix Filter Topology

variable {R : Type*} [CommRing R] [IsDomain R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem surface_open (D c a b p v w e f q : R) (L j : ℕ)
    (hj : 4*L ≤ j) (hp : p ≠ 0) (he : (v^2-D*w^2)*e = 1)
    (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ p^L)
    (exp : Module.End R (Fin 4 → R) → G)
    (chart : ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End R (Fin 4 → R),
      standardSimLie N ∧ exp (p^(j+6*L) • N) = g)
    (scalar : ∀ T : Module.End R (Fin 4 → R), standardLie T → ∀ s : R,
      exp (p^(j+6*L) • (T + s • LinearMap.id)) =
        exp (p^(j+6*L) • T) * exp ((p^(j+6*L)*s) • LinearMap.id))
    (U Z : Subgroup G)
    (mem : ∀ M, ∀ hM : M ∈ scaledF D (p^L) c a b p j,
      exp (frameAction (symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq)
        M (scaled_preserves D c a b p v w L j hj hM)) ∈ U)
    (center : ∀ s : R, exp ((p^j*s) • LinearMap.id) ∈ Z) :
    IsOpen ((U ⊔ Z : Subgroup G) : Set G) := by
  let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  filter_upwards [chart] with g hg
  obtain ⟨N,hN,rfl⟩ := hg
  obtain ⟨T,s,hT,rfl⟩ := standardSim_split q hq N hN
  obtain ⟨M,hM,hX⟩ := scaled_standard_lift D c a b p v w e f q L j hp he hf hq hc T hT
  have eq : frameAction E M (scaled_preserves D c a b p v w L j hj hM) =
      p^(j+6*L) • T := by
    apply LinearMap.ext
    intro X
    apply E.injective
    apply Subtype.ext
    rw [frameAction_eq]
    exact hX X
  rw [scalar T hT s]
  apply Subgroup.mul_mem
  · apply (show U ≤ U ⊔ Z from le_sup_left)
    rw [← eq]
    exact mem M hM
  · apply (show Z ≤ U ⊔ Z from le_sup_right)
    rw [pow_add,mul_assoc]
    exact center _

end Q473Plus.Surface
