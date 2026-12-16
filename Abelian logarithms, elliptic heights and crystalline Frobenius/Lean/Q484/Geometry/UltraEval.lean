import Q484.Geometry.UltraValuation

open CategoryTheory AlgebraicGeometry Filter

namespace Q484.Geometry
noncomputable section

variable {I : Type} (u : Ultrafilter I)

def ultraConstant (L : Type) [Field L] : L →+* UltraField u L :=
  (Germ.coeRingHom (u : Filter I)).comp (Pi.constRingHom I L)

theorem ultraConstant_apply (L : Type) [Field L] (a : L) :
    ultraConstant u L a = (↑(fun _ : I => a) : UltraField u L) := rfl

theorem ultraConstant_bounded (L : Type) [NontriviallyNormedField L] :
    (boundedRing u L).subtype.comp (constantHom u L) = ultraConstant u L :=
  RingHom.ext fun _ => rfl

variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    (ev : I → R →ₐ[K] L)

/-- Evaluation in the ultrapower is pointwise evaluation followed by the germ quotient. -/
def ultraEval : R →+* UltraField u L :=
  (Germ.coeRingHom (u : Filter I)).comp
    (RingHom.pi (f := fun _ : I => L) fun i => (ev i).toRingHom)

theorem ultraEval_apply (a : R) :
    ultraEval u ev a = (↑(fun i => ev i a) : UltraField u L) := rfl

theorem ultraEval_commutes (k : K) :
    ultraEval u ev (algebraMap K R k) = ultraConstant u L (algebraMap K L k) := by
  rw [ultraEval_apply, ultraConstant_apply, Germ.coe_eq]
  exact Eventually.of_forall fun i => (ev i).commutes k

theorem ultraEval_spec :
    Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
    Spec.map (CommRingCat.ofHom ((ultraConstant u L).comp (algebraMap K L))) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext k
  exact ultraEval_commutes u ev k

end
end Q484.Geometry
