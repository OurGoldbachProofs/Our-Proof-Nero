import Q484.JointCrystal.CurveBoxGermLocalCompare
import Q484.JointCrystal.CurveBoxGermSchemeIso
namespace Q484.JointCrystal.CurveBoxShort
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem germUniversalLocal [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    {A : AbelianVariety K} (E F : VectorExtension A) (de : E.degree = 1) (df : F.degree = 1)
    (ue : E.universal) (uf : F.universal)
    (eA : A.points ≃+ W.Point) (c : F.points → K) :
    let π := eA.toAddMonoidHom.comp (E.project (fieldSource K))
    let ρ := eA.toAddMonoidHom.comp (F.project (fieldSource K))
    let inclK := curveBoxGermKernel F df
    (∀ x t, ρ x ≠ 0 → c (x+inclK t) = c x+t) →
    (∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
      affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
      c (x+y) = c x+c y-curveBoxSlope W (ρ x) (ρ y)) →
    ∃ (f : E.total ≅ F.total) (j : E.points ≃+ F.points) (s : K),
      IsMonHom f.hom ∧ IsMonHom f.inv ∧ f.hom ≫ F.projection = E.projection ∧
      (∀ x, (j x).toMul = x.toMul ≫ f.hom) ∧ (∀ x, ρ (j x) = π x) ∧ s ≠ 0 ∧
      (∀ t, j (curveBoxGermKernel E de t) = inclK (s*t)) ∧
      let κ := curveBoxGermScaleKernel (curveBoxGermKernel E de) s
      ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ l : L →+ E.points, (∀ z : L, π (l z) = d.germPoint z.val.1) ∧
      (∀ z : L, z.val.1 = 0 → l z = κ z.val.2) ∧
      (∀ z : L, π (l z) ≠ 0 →
        c (j (l z)) = z.val.2 - hValue (derivative (X*B)) z.val.1 / hValue (X*B) z.val.1) ∧
      ∀ z : L, Geometry.ParameterLimit (K := K) p (curveBoxGermParams π κ (c ∘ j))
        (l z) (z.val.1,z.val.2+a*z.val.1) := by
  intro π ρ inclK vertical law
  obtain ⟨f,j,s,hf,hg,pf,ej,ep,hs,scale,ek,_,trans⟩ :=
    curveBoxGermSchemeIso E F de df ue uf eA c
  obtain ⟨G,inst,_,_,_,e,_,_,_,_,L,hL,l,base,zero,read,lim⟩ :=
    D.germLocalCompare p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃ hb hdb hc hσ hR F df eA c vertical law
  let u := j.symm.toAddMonoidHom.comp (e.toAddMonoidHom.comp l)
  have ju (z : L) : j (u z) = e (l z) := j.apply_symm_apply _
  refine ⟨f,j,s,hf,hg,pf,ej,ep,hs,scale,L,hL,u,?_,?_,?_,?_⟩
  · intro z
    rw [← ep,ju,base]
  · intro z hz
    apply j.injective
    rw [ju,zero z hz,ek]
  · intro z hz
    rw [ju]
    apply read
    rwa [← ju,ep]
  · intro z
    apply (trans p (u z) _).mp
    rw [ju]
    exact lim z

end Q484.JointCrystal.CurveBoxShort
