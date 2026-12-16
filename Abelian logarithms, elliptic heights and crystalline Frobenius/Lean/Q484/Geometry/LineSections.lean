import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry
noncomputable section
universe u
variable (K : Type u) [Field K]

/-- The affine line as a test scheme for natural operations on vector kernels. -/
abbrev lineSource : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))

variable {K}

def linePoint (c : K) : fieldSource K ⟶ lineSource K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) (by
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext k
    exact Polynomial.eval_C)

theorem linePoint_appTop_inv (c : K) (P : Polynomial K) :
    (linePoint c).left.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv P) =
      (Scheme.ΓSpecIso (.of K)).inv (P.eval c) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom c))).symm P

theorem linePoint_appTop_eval (c : K) (P : Polynomial K) :
    (Scheme.ΓSpecIso (.of K)).hom
      ((linePoint c).left.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv P)) =
      P.eval c := by
  rw [linePoint_appTop_inv]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id (P.eval c)

theorem linePoint_appTop_section (c : K) (s : Γ((lineSource K).left, ⊤)) :
    (Scheme.ΓSpecIso (.of K)).hom ((linePoint c).left.appTop s) =
      Polynomial.eval c ((Scheme.ΓSpecIso (.of (Polynomial K))).hom s) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.evalRingHom c))) s

end
end Q484.Geometry
