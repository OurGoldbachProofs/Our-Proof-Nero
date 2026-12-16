import Q484.Geometry.KernelAction

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry
noncomputable section

abbrev kernelTest (K : Type) [Field K] (n : ℕ) :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)))

def kernelVars (K : Type) [Field K] (n : ℕ) : Fin n → Γ((kernelTest K n).left, ⊤) :=
  fun i => (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv (MvPolynomial.X i)

open AlgebraicGeometry.AffineSpace in
theorem exists_kernelTest_map {K : Type} [Field K] {n : ℕ}
    (T : Over (Spec (.of K))) (v : Fin n → Γ(T.left, ⊤)) :
    ∃ g : T ⟶ kernelTest K n, ∀ i, g.left.appTop (kernelVars K n i) = v i := by
  let g := homOfVector T.hom v ≫ (SpecIso (Fin n) (.of K)).hom
  have hg : g ≫ (SpecIso (Fin n) (.of K)).inv = homOfVector T.hom v := by
    simp [g]
  have hw : g ≫ (kernelTest K n).hom = T.hom := by
    change g ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)) = T.hom
    rw [← SpecIso_inv_over (n := Fin n) (.of K), ← Category.assoc, hg, homOfVector_over]
  refine ⟨Over.homMk g hw, fun i => ?_⟩
  change g.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv
    (MvPolynomial.X i)) = v i
  rw [← SpecIso_inv_appTop_coord (.of K) i, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, hg, homOfVector_appTop_coord]

end
end Q484.Geometry

