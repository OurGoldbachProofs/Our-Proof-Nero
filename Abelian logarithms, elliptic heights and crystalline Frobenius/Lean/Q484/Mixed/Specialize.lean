import Q484.Mixed.ProperLift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K)
  {R S F : Type} [CommRing R] [CommRing S] [Field F]
  [Algebra K R] [Algebra K S] [Algebra K F]

abbrev testGroup (D : Type) [CommRing D] [Algebra K D] :=
  schemePoints A.variety (algebraSpec K D)

def pull (φ : R →ₐ[K] S) : testGroup A R →+ testGroup A S :=
  restrictPoints A.variety (algebraSpecPoint K R S φ)

theorem pull_comp {D : Type} [CommRing D] [Algebra K D]
    (f : R →ₐ[K] S) (g : S →ₐ[K] D) (p : testGroup A R) :
    pull A g (pull A f p) = pull A (g.comp f) p := by
  have e : algebraSpecPoint K S D g ≫ algebraSpecPoint K R S f =
      algebraSpecPoint K R D (g.comp f) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  apply Additive.toMul.injective
  change algebraSpecPoint K S D g ≫ algebraSpecPoint K R S f ≫ p.toMul =
    algebraSpecPoint K R D (g.comp f) ≫ p.toMul
  rw [← Category.assoc, e]

theorem pull_id (p : testGroup A R) : pull A (AlgHom.id K R) p = p := by
  have e : algebraSpecPoint K R R (AlgHom.id K R) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
    simp
  apply Additive.toMul.injective
  change algebraSpecPoint K R R (AlgHom.id K R) ≫ p.toMul = p.toMul
  rw [e, Category.id_comp]

variable [IsDomain R] [ValuationRing R] [Algebra R F] [IsScalarTower K R F]
    [IsFractionRing R F]

/-- A rescaling fixing the closed point cannot translate a section
of a proper group by a nonzero constant on the generic fibre. -/
theorem no_translation (s : R →ₐ[K] R) (d : F →ₐ[K] F) (ev : R →ₐ[K] K)
    (hs : ev.comp s = ev)
    (hd : (IsScalarTower.toAlgHom K R F).comp s =
      d.comp (IsScalarTower.toAlgHom K R F))
    (p : testGroup A F) (b : testGroup A K)
    (move : pull A d p = p + pull A (Algebra.ofId K F) b) :
    b = 0 := by
  let j := IsScalarTower.toAlgHom K R F
  obtain ⟨y, hy, unique⟩ := properLift A R F p.toMul
  let q : testGroup A R := Additive.ofMul y
  have hq : pull A j q = p := congrArg Additive.ofMul hy
  have e : pull A s q = q + pull A (Algebra.ofId K R) b := by
    have h₁ : pull A j (pull A s q) = pull A d p := by
      rw [pull_comp, show j.comp s = d.comp j from hd, ← pull_comp, hq]
    have h₂ : pull A j (q + pull A (Algebra.ofId K R) b) = pull A d p := by
      rw [map_add, hq, pull_comp, move]
      have hj : j.comp (Algebra.ofId K R) = Algebra.ofId K F := by
        ext
      rw [hj]
    obtain ⟨z, _, uz⟩ := properLift A R F (pull A d p).toMul
    apply Additive.toMul.injective
    exact (uz _ (congrArg Additive.toMul h₁)).trans (uz _ (congrArg Additive.toMul h₂)).symm
  have h := congrArg (pull A ev) e
  have hi : ev.comp (Algebra.ofId K R) = AlgHom.id K K := by
    ext
  rw [pull_comp, hs, map_add, pull_comp, hi, pull_id] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

end
end Q484.Mixed
