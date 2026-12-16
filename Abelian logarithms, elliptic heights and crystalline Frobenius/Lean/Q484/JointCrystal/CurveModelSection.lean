import Q484.Geometry.Galois
import Q484.Geometry.UltraSpecialization
import Q484.Height.MarkedRepresentation

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {B : Over (Spec (.of F))} [GrpObj B]

def curveModelSection (U : B.left.Opens) (s : Γ(B.left, U))
    (x : schemePoints B (Over.mk (fieldSpecMap F K))) : K :=
  if h : x.toMul.left (⊥ : PrimeSpectrum K) ∈ U then sectionValue U s x.toMul.left h else 0

theorem curveModelSection_act (U : B.left.Opens) (s : Γ(B.left, U))
    (g : K ≃ₐ[F] K) (x : schemePoints B (Over.mk (fieldSpecMap F K))) :
    g (curveModelSection U s x) = curveModelSection U s (g • x) := by
  have eq : (g • x).toMul.left (⊥ : PrimeSpectrum K) = x.toMul.left (⊥ : PrimeSpectrum K) :=
    congrArg (fun p : PrimeSpectrum K => x.toMul.left p)
      (Subsingleton.elim ((Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)) (⊥ : PrimeSpectrum K))
        (⊥ : PrimeSpectrum K))
  unfold curveModelSection
  by_cases hx : x.toMul.left (⊥ : PrimeSpectrum K) ∈ U
  · have hy : (g • x).toMul.left (⊥ : PrimeSpectrum K) ∈ U := eq.symm ▸ hx
    rw [dite_eq_left hx, dite_eq_left hy]
    exact (sectionValue_comp_spec_map g.toRingEquiv.toRingHom x.toMul.left U s (by
      intro p _
      change x.toMul.left p ∈ U
      rw [show p = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
      exact hx) hy).symm
  · have hy : (g • x).toMul.left (⊥ : PrimeSpectrum K) ∉ U := by rw [eq]; exact hx
    rw [dite_eq_right hx, dite_eq_right hy, map_zero]

variable {Y G : Type} [AddCommGroup Y] [Group G] [DistribMulAction G Y]
  (N : ℕ) [NeZero N] (P : Y)

def curveModelMarked : MarkedDivision N P → Y :=
  Quotient.lift (fun a : DivisionRep N P => a.2.val - (a.1 / (N : ℤ)) • P) (by
    rintro a b ⟨t,ht,hy⟩
    change a.2.val - (a.1 / (N : ℤ)) • P = b.2.val - (b.1 / (N : ℤ)) • P
    rw [hy,ht,Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne N), add_smul]
    abel)

theorem curveModelMarked_act (fixed : ∀ g : G, g • P = P) (g : G) (x : MarkedDivision N P) :
    g • curveModelMarked N P x = curveModelMarked N P (markedTranslate N P fixed g x) := by
  refine Quotient.inductionOn x ?_
  intro a
  change g • (a.2.val - (a.1 / (N : ℤ)) • P) = g • a.2.val - (a.1 / (N : ℤ)) • P
  rw [smul_sub, smul_comm g (a.1 / (N : ℤ)), fixed]

end
end Q484.JointCrystal
