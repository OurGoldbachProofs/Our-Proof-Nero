import Q484.Projection.ShiftCertificate
import Q484.Local.OtherEvaluation
import Q484.Local.OtherPolynomial
import Q484.Local.OtherQuotient

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open NumberField Module Finset
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {I T K : Type} [Field K] [NumberField K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)

theorem otherShiftCost (cert : ShiftCertificate (A := A) e i j k l) (H₀ : ℝ) (hH : 0 ≤ H₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (t : T → A.pointsOver F)
      (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
      (Pi.lift (fun r => (t r).toMul)).left (⊥ : PrimeSpectrum F) ∉
        closure (Set.range (incidenceMap T j).left) →
      let z := fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2
      jointEnvelope (K := F) (fun q => ∃ r, z r = q) H₀ →
      ∃ height : FinitePlace F → ℝ, (∀ v, 0 ≤ height v) ∧
        (∀ q : Finset (FinitePlace F), (∑ v ∈ q, height v / finrank ℚ F) ≤ G) ∧
        ∀ (v : FinitePlace F) (x : A.pointsOver F)
          (hy : ∀ r, (t r + x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k r)),
          let y := fun p : T × I => pivotRatios e (k p.1) (t p.1 + x) (hy p.1) p.2
          (∀ p, v (y p) ≤ 1) →
          ∃ coeff : T → F, (1 : F) = ∑ r, coeff r * y (r,i) ∧
            ∀ r, v (coeff r) ≤ Real.exp (height v) := by
  obtain ⟨m,H,a,hcert⟩ := cert
  obtain ⟨C,hC,hpoly⟩ := otherPolynomials H
  obtain ⟨B,hB,hev⟩ := otherEvaluation (fun s : Fin m × T => a s.1 s.2)
  refine ⟨B * (1+H₀) + C * (1+H₀),by positivity,?_⟩
  intro F _ _ _ t ht avoid z hz
  obtain ⟨b,hb,hidentity⟩ := hcert F t ht avoid
  obtain ⟨f,arch,hf,ha,hfin,_,hcost⟩ :=
    otherInverse (hpoly F z H₀ hH hz) (show ∃ w, aeval z (H w) = aeval z (H b) from ⟨b,rfl⟩) hb
  obtain ⟨u,hu,hbudget,hval⟩ := hev F z H₀ hH hz
  refine ⟨fun v => u v + f v,fun v => add_nonneg (hu v) (hf v),?_,?_⟩
  · intro q
    simp only [add_div, sum_add_distrib]
    have hpos : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * arch v :=
      sum_nonneg fun v _ => mul_nonneg (by positivity) (ha v)
    exact add_le_add (hbudget q) ((le_add_of_nonneg_right hpos).trans (hcost q))
  intro v x hy y hunit
  refine ⟨fun r => aeval (Sum.elim y z) (a b r) * (aeval z (H b))⁻¹,?_,?_⟩
  · have hid : aeval z (H b) = ∑ r, aeval (Sum.elim y z) (a b r) * y (r,i) :=
      hidentity x hy
    calc
      (1 : F) = (∑ r, aeval (Sum.elim y z) (a b r) * y (r,i)) * (aeval z (H b))⁻¹ := by
        rw [← hid,mul_inv_cancel₀ hb]
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun r _ => mul_right_comm _ _ _
  intro r
  rw [map_mul,Real.exp_add]
  exact mul_le_mul (hval v y hunit (b,r)) (hfin v _ rfl) (NonnegHomClass.apply_nonneg v _)
    (Real.exp_pos _).le

end Q484.Local



