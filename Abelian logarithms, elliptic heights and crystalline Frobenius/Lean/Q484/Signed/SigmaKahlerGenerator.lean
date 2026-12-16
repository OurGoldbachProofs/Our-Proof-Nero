import Q484.Signed.SigmaKahlerCoordinates
import Q484.Signed.SigmaLaurentDerivation

namespace Q484.Signed
open KaehlerDifferential

variable {K U : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [Field U] [Algebra K U]

private theorem sigma_differential_detect {L : Type*} [Field L] [Algebra K L]
    (F : U →ₐ[K] L) (d : L → L) (hd : ∀ z, D K L z = 0 → d z = 0)
    (x : U) (hx : D K U x = 0) : d (F x) = 0 := by
  letI := F.toAlgebra
  letI : IsScalarTower K U L := IsScalarTower.of_algebraMap_eq fun a => (F.commutes a).symm
  apply hd
  exact (KaehlerDifferential.map_D K K U L x).symm.trans (by rw [hx,map_zero])

private theorem sigma_differential_kills {L M : Type*} [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] (d : Derivation K L M)
    (ht : ∀ (a : K) (b : L) (c : M), (algebraMap K L a * b) • c = a • (b • c))
    (z : L) (hz : D K L z = 0) : d z = 0 := by
  letI : IsScalarTower K L M := ⟨fun a b c => by rw [Algebra.smul_def a b]; exact ht a b c⟩
  rw [← d.liftKaehlerDifferential_comp_D z,hz,map_zero]

theorem sigma_kahler_generator (E : WeierstrassCurve K) (F : U →ₐ[K] LaurentSeries K)
    (x y : U) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (ox : (F x).order = -2) (oy : (F y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤) :
    ∃ δ : Derivation K U U, (∀ a : U, D K U a = δ a • sigmaInvariantForm K x y) ∧
      δ x = 2*y ∧ δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄ := by
  have hn : D K U x ≠ 0 := by
    intro h
    have hd : sigmaLaurentD K (F x) = 0 := by
      refine sigma_differential_detect F (sigmaLaurentD K) ?_ x h
      intro z hz

      refine sigma_differential_kills (sigmaLaurentD K) ?_ z hz
      intro a b c
      change (algebraMap K (LaurentSeries K) a * b) * c = a • (b*c)
      rw [mul_assoc]
      ext i
      rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]
      rfl
    have he := sigmaLaurentD_coeff (F x) (F x).order
    rw [hd,HahnSeries.coeff_zero] at he
    have hne : ((F x).order : K) ≠ 0 := by rw [ox]; norm_num
    have hf := HahnSeries.coeff_order_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hne)
    rw [hf,HahnSeries.order_zero] at ox
    omega
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one U hn
  let δ := ((2*y) • φ).compDer (D K U)
  have dx : δ x = 2*y := by
    change (2*y) • φ (D K U x) = 2*y
    rw [hφ,smul_eq_mul,mul_one]
  exact ⟨δ,sigma_kahler_of_dx E F x y δ h1 h3 oy src gen dx⟩

end Q484.Signed



