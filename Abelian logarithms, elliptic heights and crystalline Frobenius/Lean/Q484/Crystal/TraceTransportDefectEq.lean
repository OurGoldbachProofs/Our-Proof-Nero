import Mathlib

namespace Q484.Crystal
variable {K A n : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype n]

theorem trace_transport_deriv_mul (δ : Derivation K A A) (P Q : Matrix n n A) :
    (P * Q).map δ = P.map δ * Q + P * Q.map δ := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (Q k j),add_comm]

theorem trace_transport_deriv_constant (δ : Derivation K A A) (U : Matrix n n K) :
    (U.map (algebraMap K A)).map δ = 0 := by
  apply Matrix.ext
  intro i j
  exact δ.map_algebraMap (U i j)

theorem trace_transport_defect_eq (δ : Derivation K A A) (φ : A →+* A) (s : A)
    (U R M F : Matrix n n A) (hU : U.map δ = 0)
    (hR : R = U * R.map φ * F)
    (hF : F.map δ = (s • M.map φ) * F - F * M)
    (chain : (R.map φ).map δ = s • (R.map δ).map φ) :
    R.map δ + R * M = s • (U * (R.map δ + R * M).map φ * F) := by
  have hm : (R.map δ + R * M).map φ = (R.map δ).map φ + R.map φ * M.map φ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,map_add,map_sum,map_mul]
  calc
    _ = (U * R.map φ * F).map δ + U * R.map φ * F * M :=
      congrArg (fun P : Matrix n n A => P.map δ + P * M) hR
    _ = _ := by
      rw [trace_transport_deriv_mul,trace_transport_deriv_mul,hU,zero_mul,zero_add,
        chain,hF,mul_sub,← mul_assoc (U * R.map φ) F M,add_assoc,sub_add_cancel,hm]
      simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,smul_add,mul_assoc]

theorem trace_transport_defect_of_chain (δ : Derivation K A A) (φ : A →+* A) (s : A)
    (U R M F : Matrix n n A) (hU : U.map δ = 0)
    (hR : R = U * R.map φ * F)
    (hF : F.map δ = (s • M.map φ) * F - F * M)
    (chain : ∀ f, δ (φ f) = s * φ (δ f)) :
    R.map δ + R * M = s • (U * (R.map δ + R * M).map φ * F) := by
  apply trace_transport_defect_eq δ φ s U R M F hU hR hF
  apply Matrix.ext
  intro i j
  exact chain (R i j)

end Q484.Crystal
