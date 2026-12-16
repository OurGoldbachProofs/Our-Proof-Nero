import Q484.Projection.VeroneseChart
import Q484.Projection.VeroneseForms
import Q484.Projection.Divisor

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.Veronese
open Q484.Projection.ProjectiveChart
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι F : Type} [Field F]

theorem basicOpen_forms_diag (p : MvPolynomial ι F) (d : ℕ) (i : ι) :
    Proj.basicOpen (grading ι F) (forms p d (diag i)) = U F i := by
  rw [forms_diag]
  exact Proj.basicOpen_pow (grading ι F) (X i) (d + 1) (Nat.succ_pos d)

theorem pull_homogeneous_open {T : Scheme.{0}} (u : T ⟶ space ι F) (i : ι)
    (hi : u ⁻¹ᵁ U F i = ⊤) (g : MvPolynomial ι F) {d : ℕ} (hg : g.IsHomogeneous d) :
    u ⁻¹ᵁ Proj.basicOpen (grading ι F) g =
      T.basicOpen (pull u i hi (chartEquiv F i (specialize F i g))) := by
  change _ = T.basicOpen (u.appLE (U F i) ⊤ (by rw [hi])
    (chartEquiv F i (specialize F i g)))
  rw [Scheme.basicOpen_appLE, top_inf_eq, ← basicOpen_specialize F i g hg, Proj.basicOpen_mul]
  change _ = (u ⁻¹ᵁ U F i) ⊓ (u ⁻¹ᵁ Proj.basicOpen (grading ι F) g)
  rw [hi, top_inf_eq]

theorem pull_forms (p : MvPolynomial ι F) (d : ℕ) (hp : p.IsHomogeneous (d+1))
    (i : ι) (k : Coord ι) :
    (fromChart F i (diag i) (chartMap p d i)) ⁻¹ᵁ U F k =
      (U F i).ι ⁻¹ᵁ Proj.basicOpen (grading ι F) (forms p d k) := by
  let t := 𝟙 (U F i).toScheme
  have h := pull_fromChart F i (diag i) (chartMap p d i) t (specialize F (diag i) (X k))
  have e : (t ≫ fromChart F i (diag i) (chartMap p d i)) ⁻¹ᵁ U F k =
      (t ≫ (U F i).ι) ⁻¹ᵁ Proj.basicOpen (grading ι F) (forms p d k) := by
    rw [pull_homogeneous_open _ (diag i) (fromChart_preimage F i (diag i)
      (chartMap p d i) t) (X k) (isHomogeneous_X F k),
      pull_homogeneous_open _ i (incl_preimage F i t) _ (forms_homogeneous p d hp k),
      h, chartMap_specialize_X]
  simpa only [t, Category.id_comp] using e

end Q484.Projection.Veronese

