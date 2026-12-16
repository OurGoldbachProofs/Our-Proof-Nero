import Q484.Geometry.LieFinite
import Q484.Geometry.Augmentation

open CategoryTheory AlgebraicGeometry Q484.Geometry IsLocalRing Module
namespace Q484.Local
noncomputable section

set_option maxHeartbeats 900000 in
theorem cotangent_le_derivations {K R : Type*} [Field K] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra K R] [Module R K] [SMulCommClass K R K]
    (f : R →+* K) (hf : ∀ k, f (algebraMap K R k) = k)
    (hs : ∀ a k, a • k = f a * k) [FiniteDimensional K (Derivation K R K)] :
    finrank (ResidueField R) (CotangentSpace R) ≤ finrank K (Derivation K R K) := by
  have hk := IsLocalRing.ker_eq_maximalIdeal f (fun k => ⟨_, hf k⟩)
  have hm (x : R) : x ∈ maximalIdeal R ↔ f x = 0 := by
    rw [← hk, RingHom.mem_ker]
  let d : R → maximalIdeal R := fun x =>
    ⟨x - algebraMap K R (f x), (hm _).mpr (by rw [map_sub, hf, sub_self])⟩
  have hres : Function.Surjective (algebraMap K (ResidueField R)) := by
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective (R := R) x
    refine ⟨f a, ?_⟩
    change residue R (algebraMap K R (f a)) = residue R a
    exact (sub_eq_zero.mp (by rw [← map_sub, residue_eq_zero_iff, hm, map_sub, hf, sub_self]))
  have hdim : finrank K (ResidueField R) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap K (ResidueField R)).injective, hres⟩
  letI : FiniteDimensional K (ResidueField R) :=
    Module.Finite.of_surjective (Algebra.linearMap K (ResidueField R)) hres
  letI : IsScalarTower K (ResidueField R) (CotangentSpace R) :=
    IsScalarTower.of_algebraMap_smul fun k x => by
      rw [IsScalarTower.algebraMap_apply K R (ResidueField R), IsScalarTower.algebraMap_smul,
        IsScalarTower.algebraMap_smul]
  letI : FiniteDimensional K (CotangentSpace R) :=
    Module.Finite.trans (ResidueField R) _
  let δ : R →ₗ[K] CotangentSpace R :=
    { toFun := fun x => (maximalIdeal R).toCotangent (d x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply congrArg (maximalIdeal R).toCotangent
        apply Subtype.ext
        change x + y - algebraMap K R (f (x + y)) =
          x - algebraMap K R (f x) + (y - algebraMap K R (f y))
        rw [map_add, map_add]
        ring
      map_smul' := by
        intro k x
        change (maximalIdeal R).toCotangent (d (k • x)) =
          k • (maximalIdeal R).toCotangent (d x)
        rw [← IsScalarTower.algebraMap_smul R k ((maximalIdeal R).toCotangent (d x)), ← map_smul]
        apply congrArg (maximalIdeal R).toCotangent
        apply Subtype.ext
        change k • x - algebraMap K R (f (k • x)) =
          algebraMap K R k * (x - algebraMap K R (f x))
        rw [Algebra.smul_def, map_mul, hf, map_mul, mul_sub] }
  have hδ (x y : R) : δ (x*y) = f x • δ y + f y • δ x := by
    change (maximalIdeal R).toCotangent (d (x*y)) =
      f x • (maximalIdeal R).toCotangent (d y) + f y • (maximalIdeal R).toCotangent (d x)
    rw [← IsScalarTower.algebraMap_smul R (f x), ← IsScalarTower.algebraMap_smul R (f y),
      ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
    change x*y - algebraMap K R (f (x*y)) -
      (algebraMap K R (f x) * (y - algebraMap K R (f y)) +
       algebraMap K R (f y) * (x - algebraMap K R (f x))) ∈ maximalIdeal R ^ 2
    rw [map_mul, map_mul, pow_two]
    convert Ideal.mul_mem_mul (d x).property (d y).property using 1
    dsimp [d]
    ring
  have hsur : Function.Surjective δ := by
    intro z
    obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective z
    refine ⟨x, congrArg (maximalIdeal R).toCotangent ?_⟩
    apply Subtype.ext
    change (x : R) - algebraMap K R (f x) = x
    rw [(hm _).mp x.property, map_zero, sub_zero]
  let T : (CotangentSpace R →ₗ[K] K) →ₗ[K] Derivation K R K :=
    { toFun := fun l =>
        { toLinearMap := l.comp δ
          map_one_eq_zero' := by
            have h1 : d 1 = 0 := Subtype.ext (by change 1 - algebraMap K R (f 1) = 0; simp)
            change l ((maximalIdeal R).toCotangent (d 1)) = 0
            rw [h1, map_zero, map_zero]
          leibniz' := by
            intro x y
            change l (δ (x*y)) = x • l (δ y) + y • l (δ x)
            rw [hδ, map_add, map_smul, map_smul, hs, hs]
            rfl }
      map_add' := fun _ _ => by apply Derivation.ext; intro; rfl
      map_smul' := fun _ _ => by apply Derivation.ext; intro; rfl }
  have hi : Function.Injective T := by
    intro l m h
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := hsur z
    exact congrArg (fun D : Derivation K R K => D x) h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one,
    ← Module.finrank_mul_finrank K (ResidueField R), hdim, one_mul] at h
  exact h

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem cotangent_le_lie {K : Type*} [Field K] (A : Over (Spec (.of K)))
    (e : fieldSource K ⟶ A) [LocallyOfFiniteType A.hom] [IsNoetherianRing (Lie.localRing A e)] :
    finrank (ResidueField (Lie.localRing A e)) (CotangentSpace (Lie.localRing A e)) ≤
      finrank K (lieSpace A e) := by
  letI : FiniteDimensional K (Derivation K (Lie.localRing A e) K) := lieSpace_finite A e
  exact cotangent_le_derivations (Lie.augmentation A e) (Lie.augmentation_constants A e)
    (fun _ _ => rfl)

end
end Q484.Local

