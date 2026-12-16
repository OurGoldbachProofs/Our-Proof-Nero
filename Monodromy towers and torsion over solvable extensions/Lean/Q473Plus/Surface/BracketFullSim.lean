import Q473Plus.Surface.BracketFullTransport

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R]

def standardSimLie (N : Module.End R (Fin 4 → R)) : Prop :=
  ∃ μ : R, ∀ X Y, standardPair (N X) Y + standardPair X (N Y) = μ*standardPair X Y

theorem standardSim_split (q : R) (hq : 2*q = 1)
    (N : Module.End R (Fin 4 → R)) (hN : standardSimLie N) :
    ∃ (T : Module.End R (Fin 4 → R)) (s : R), standardLie T ∧ N = T+s • LinearMap.id := by
  obtain ⟨μ,hμ⟩ := hN
  refine ⟨N-(q*μ) • LinearMap.id,q*μ,?_,(sub_add_cancel _ _).symm⟩
  intro X Y
  have H := hμ X Y
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,standardPair,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at H ⊢
  linear_combination H - μ*(X 0*Y 2+X 1*Y 3-(Y 0*X 2+Y 1*X 3))*hq

theorem scaled_similitude_lift (D c a b p v w e f q : R) (L j k : ℕ)
    (hk : k ≤ j+6*L) (hp : p ≠ 0) (he : (v^2-D*w^2)*e = 1)
    (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ p^L)
    (N : Module.End R (Fin 4 → R)) (hN : standardSimLie N) :
    let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
    ∃ M ∈ scaledF D (p^L) c a b p j, ∃ s : R,
      ∀ X, (M+(p^k*s) • (1 : Matrix (Fin 4) (Fin 4) R)) *ᵥ (E X).val =
        (E (p^(j+6*L) • N X)).val := by
  let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
  obtain ⟨T,s,hT,rfl⟩ := standardSim_split q hq N hN
  obtain ⟨M,hM,hX⟩ := scaled_standard_lift D c a b p v w e f q L j hp he hf hq hc T hT
  refine ⟨M,hM,p^(j+6*L-k)*s,?_⟩
  intro X
  have depth : p^k*(p^(j+6*L-k)*s) = p^(j+6*L)*s := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [add_mulVec,hX,depth,smul_mulVec,one_mulVec,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,smul_add,map_add,← mul_smul (p^(j+6*L)) s X]
  change _ = (E (p^(j+6*L) • T X) + E ((p^(j+6*L)*s) • X)).val
  rw [map_smul E (p^(j+6*L)*s)]
  rfl

end Q473Plus.Surface

