import Q484.Curve.LogAlgebraicSpan

import Q484.Curve.SubgroupTangent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]

set_option maxHeartbeats 1700000 in
theorem subgroup_cover_of_span (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (H J S : AbelianVariety K) (u : H.variety ⟶ S.variety) (v : J.variety ⟶ S.variety)
    [IsMonHom u] [IsMonHom v]
    (fullLog : ∀ {d : ℕ} (C : S.parameters (Fin d)) (_ : S.goodParameters C)
      (log : S.points →+ (Fin d → L)), S.normalizedLog p C log → Submodule.span L (Set.range log) = ⊤)
    (cover : ∀ x : S.points, ∃ y z, mapPoints H S u y + mapPoints J S v z = x) :
    LinearMap.range (factorDifferential S H u) ⊔ LinearMap.range (factorDifferential S J v) = ⊤ := by
  obtain ⟨d,C,hC⟩ := S.exists_goodParameters
  obtain ⟨log,hn,_⟩ := S.exists_unique_normalizedLog (L := L) p C hC
  let U := subgroupLie H S u C ⊔ subgroupLie J S v C
  let W := Submodule.span L ((fun w : Fin d → K => algebraMap K L ∘ w) '' (U : Set (Fin d → K)))
  have hw : ⊤ ≤ W := by
    rw [← fullLog C hC log hn]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,z,rfl⟩ := cover x
    rw [map_add]
    apply W.add_mem
    · exact Submodule.span_mono (Set.image_mono (show (subgroupLie H S u C : Set (Fin d → K)) ⊆
        (U : Set (Fin d → K)) from (show subgroupLie H S u C ≤ U from le_sup_left))) (subgroup_tangent H S u C hC p log hn _ ⟨y,rfl⟩)
    · exact Submodule.span_mono (Set.image_mono (show (subgroupLie J S v C : Set (Fin d → K)) ⊆
        (U : Set (Fin d → K)) from (show subgroupLie J S v C ≤ U from le_sup_right))) (subgroup_tangent J S v C hC p log hn _ ⟨z,rfl⟩)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have descend (w : Fin d → L) (hw' : w ∈ W) : ∀ c : L, (fun j => φ (c * w j)) ∈ U := by
    unfold W at hw'
    induction hw' using Submodule.span_induction with
    | mem w hw' =>
      obtain ⟨a,ha,rfl⟩ := hw'
      intro c
      have e : (fun j => φ (c * (algebraMap K L ∘ a) j)) = φ c • a := by
        funext j
        rw [Function.comp_apply,mul_comm,← Algebra.smul_def,map_smul,Pi.smul_apply,
          smul_eq_mul,smul_eq_mul,mul_comm]
      rw [e]
      exact U.smul_mem _ ha
    | zero => intro c; simp only [Pi.zero_apply,mul_zero,map_zero]; exact U.zero_mem
    | add x y _ _ hx hy =>
      intro c
      simpa only [Pi.add_apply,mul_add,map_add,Pi.add_def] using U.add_mem (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using hx (c*a)
  have full (a : Fin d → K) : a ∈ U := by
    have ha := descend (algebraMap K L ∘ a) (hw trivial) 1
    have eq : (fun j => φ (1 * (algebraMap K L ∘ a) j)) = a := by
      funext j
      rw [Function.comp_apply,one_mul,← mul_one (algebraMap K L (a j)),← Algebra.smul_def,
        map_smul,hφ,smul_eq_mul,mul_one]
    rwa [eq] at ha
  apply top_unique
  intro z _
  have hz := full (chartDerivative C z)
  unfold U at hz
  rw [subgroupLie_eq,subgroupLie_eq,LinearMap.range_comp,LinearMap.range_comp,
    ← Submodule.map_sup] at hz
  obtain ⟨y,hy,he⟩ := hz
  exact hC.2.1 he ▸ hy

end Q484.Curve


