import Q473Plus.PlaneIsogeny
import Q473Plus.Elliptic.GeometricSimple
import Q473Plus.Exact.RealizationScalar

namespace Q473Plus.Elliptic
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem integer_action (A : AbelianVariety K) (z : ℤ) (x : A.Points) :
    (z : ↥(geometricEndRing A)).val x = z • x := by
  have he : (z : ↥(geometricEndRing A)) = z • (1 : ↥(geometricEndRing A)) := by
    rw [zsmul_eq_mul,mul_one]
  rw [he]
  rfl

theorem scalar_divisor (analytic : GeometricUniformisation) (B : AbelianVariety K)
    (hd : 0 < B.dim) (p : ℕ) (hp : 0 < p) (z : ℤ)
    (kill : ∀ x : B.Points, p • x = 0 → z • x = 0) : (p : ℤ) ∣ z := by
  obtain ⟨i,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 B
  let E := B.divisionEquiv i e p hp
  let x := E.symm (fun _ => 1)
  have hx : z • x = 0 := Subtype.ext (kill x.val x.property)
  have hy := congrArg E hx
  rw [map_zsmul,map_zero] at hy
  have h : E x = fun _ => 1 := E.apply_symm_apply _
  rw [h] at hy
  have hz := congrFun hy (⟨0,by omega⟩ : Fin (2 * B.dim))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp
  change z • (1 : ZMod p) = 0 at hz
  rwa [zsmul_eq_mul,mul_one] at hz

theorem quotient_integer_ends (analytic : GeometricUniformisation)
    {A B : AbelianVariety K} (hd : 0 < B.dim)
    (f : GroundMap A B) (u : GroundMap B A) (p : ℕ) (hp : 0 < p)
    (sur : Function.Surjective f.pts) (fu : ∀ y, f.pts (u.pts y) = p • y)
    (ends : ∀ r : ↥(geometricEndRing A), ∃ z : ℤ, r = z) :
    ∀ r : ↥(geometricEndRing B), ∃ z : ℤ, r = z := by
  intro r
  obtain ⟨z,hz⟩ := ends (f.corner u r)
  have eq (y : B.Points) : p • r.val y = z • y := by
    obtain ⟨x,rfl⟩ := sur y
    rw [← fu,← GroundMap.corner_apply,hz,integer_action,map_zsmul]
  obtain ⟨k,hk⟩ := scalar_divisor analytic B hd p hp z (fun y hy => by
    rw [← eq,← map_nsmul,hy,map_zero])
  obtain ⟨i,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 B
  refine ⟨k,Subtype.ext (AddMonoidHom.ext fun y => ?_)⟩
  obtain ⟨x,hx⟩ := B.divisible_of_uniformisation i e p hp y
  change p • x = y at hx
  refine Eq.trans ?_ (integer_action B k y).symm
  change r.val y = k • y
  rw [← hx,map_nsmul,eq,hk,mul_comm,mul_smul]
  simp

end Q473Plus.Elliptic
