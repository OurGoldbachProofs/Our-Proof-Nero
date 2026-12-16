import Q484.Geometry.RegularBasis
import Q484.Curve.AmbientLogGerm
import Q484.Curve.AmbientDenseCover

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] [Algebra K L]
    {d : ℕ} {A : AbelianVariety K} {E : VectorExtension A} {C : E.parameters (Fin d)}

theorem AmbientLogGerm.unique (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (good : E.goodParameters C)
    (dense : DenseRange (restrictPoints E.total (fieldPointArrow K L)))
    {H G : E.ambientPoints L →+ (Fin d → L)}
    (hf : AmbientLogGerm E C H) (hg : AmbientLogGerm E C G) : H = G := by
  obtain ⟨a,u,_,ha,haa,hda,_,hu,hu0,ha',_,hf'⟩ := hf
  obtain ⟨b,v,_,hb,hbb,hdb,_,hv,hv0,hb',_,hg'⟩ := hg
  have he := ambient_inverse_unique p good ha hb haa hbb hda hdb hu hv hu0 hv0 ha' hb'
  have eq : ∀ᶠ x in 𝓝 0, H x = G x := by
    filter_upwards [hf',hg',he] with x hx hy hz
    exact hx.trans (hz.trans hy.symm)
  obtain ⟨U,ho,hu⟩ := E.regular_open_subgroup_basis p L C good {x | H x = G x} eq
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n,hn,hx⟩ := ambient_dense_cover E p dense U ho x
  have e : H (n • x) = G (n • x) := hu hx
  rw [map_nsmul,map_nsmul] at e
  have h : (n : L) • (H x - G x) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,smul_sub,e,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne'))

end Q484.Curve

