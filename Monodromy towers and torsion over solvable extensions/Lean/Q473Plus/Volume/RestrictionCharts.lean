import Q473Plus.Volume.RatioForms
open Module
namespace Q473Plus.Volume
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
inductive RestrictionCharts (k K : Type) [Field k] [Field K] [Algebra k K] {P H : Type} [AddCommGroup P] [Module k P] [AddCommGroup H] [Module k H]
    (res : P →ₗ[k] H) : Prop where
  | charts {n m r s : ℕ} (x : Fin r → K) (o : Fin r) (idx : Fin n → Fin r)
    (hx : x o ≠ 0) (hz : IsTranscendenceBasis k (fun l => x (idx l) / x o))
    (hm : 0 < m) (g : P →ₗ[k] K) (hg : Function.Injective g) (u v : Fin r → Fin s → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i))
    (form : ∀ b : Basis (Fin n) K (KaehlerDifferential k K),
      (∀ i, KaehlerDifferential.D k K (x (idx i) / x o) = b i) →
      ∀ i j, x i ≠ 0 → v i j ≠ 0 →
      ∃ (t : Fin n → K)
        (a : P → Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)))
        (h : Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))),
        (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        h.val = x o / x i ∧
        (∀ z, g z = (a z).val *
          (Matrix.of fun l q => b.repr (KaehlerDifferential.D k K (t q)) l).det ^ m) ∧
        (∀ z, res z = 0 → Ideal.Quotient.mk (Ideal.span {h}) (a z) = 0)) :
    RestrictionCharts k K res

theorem RestrictionCharts.vanish {P H : Type} [AddCommGroup P] [Module k P]
    [AddCommGroup H] [Module k H] {res : P →ₗ[k] H}
    (charts : RestrictionCharts k K res) (z : P) (nz : z ≠ 0) (hz : res z = 0) :
    VanishingForm k K := by
  cases charts with
  | charts x o idx hx tr hm g inj u v cover reg form =>
    refine VanishingForm.charts x o idx hx tr hm (g z) ((map_ne_zero_iff g inj).mpr nz)
      u v cover reg ?_
    intro b hb i j hi hj
    obtain ⟨t,a,h,ht,eq,coef,restrict⟩ := form b hb i j hi hj
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (restrict z hz))
    refine ⟨t,c.val,ht,c.property,?_⟩
    rw [coef,hc,Subalgebra.coe_mul,eq,mul_comm (x o / x i)]
end Q473Plus.Volume
