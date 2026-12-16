import Mathlib

namespace Q484.Signed

/-- Trace down the generating orbit. The trace of the orbit point and
the order of the tame group use the same action. -/
theorem sprung_trace_generator {R V W Δ : Type*} [CommRing R]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W] [Group Δ] [Fintype Δ]
    (act : Δ →* (V ≃ₗ[R] V)) (res : W →ₗ[R] V) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : W, act g (res x) = res x)
    (c : V) (gen : W) (a : R)
    (orbit : Submodule.span R (Set.range (fun g => act g c)) = ⊤)
    (trace_c : ∑ g : Δ, act g c = (a - 2) • res gen)
    (unit : IsUnit (Fintype.card Δ : R)) :
    ∀ x : W, x ∈ Submodule.span R {gen} := by
  classical
  let tr : V →ₗ[R] V := ∑ g : Δ, (act g).toLinearMap
  have he (v : V) : tr v = ∑ g : Δ, act g v := by simp [tr,LinearMap.sum_apply]
  have hc (g : Δ) : tr (act g c) = (a - 2) • res gen := by
    rw [he,← trace_c]
    have perm : (∑ h : Δ, act (h * g) c) = ∑ h : Δ, act h c :=
      Equiv.sum_comp (Equiv.mulRight g) (fun h => act h c)
    simpa only [map_mul,mul_apply_eq_comp] using perm
  have hs : ⊤ ≤ (Submodule.span R {res gen}).comap tr := by
    rw [← orbit]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨a-2,(hc g).symm⟩
  intro x
  have hm : tr (res x) ∈ Submodule.span R {res gen} := hs Submodule.mem_top
  rw [he] at hm
  simp only [fixed,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R] at hm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨u,hu⟩ := unit
  refine Submodule.mem_span_singleton.mpr ⟨(↑u⁻¹ : R) * r,hinj ?_⟩
  rw [map_smul,mul_smul,hr,← hu,← mul_smul,Units.inv_mul,one_smul]

end Q484.Signed

