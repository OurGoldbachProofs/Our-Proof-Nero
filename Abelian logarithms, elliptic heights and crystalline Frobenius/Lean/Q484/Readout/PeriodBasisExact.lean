import Q484.Readout.PeriodBasis

namespace Q484.Readout

/-- The integral period basis supplies the coordinates used by grid_choices. -/
theorem period_basis_exact {Idx V C : Type*} [Fintype Idx] [DecidableEq Idx]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]
    (exp : V →+ C) (b : Module.Basis Idx ℤ exp.ker)
    (hi : LinearIndependent ℂ (fun i => (b i : V)))
    (hs : Submodule.span ℂ (Set.range fun i => (b i : V)) = ⊤) :
    ∃ e : (Idx → ℂ) ≃ₗ[ℂ] V, (∀ i, e (Pi.single i 1) = (b i : V)) ∧ ∀ z : Idx → ℂ,
      exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a := by
  classical
  let B := Module.Basis.mk hi hs.ge
  let e := B.equivFun.symm
  have hB (i : Idx) : B i = (b i : V) := by simp [B]
  have he (a : Idx → ℤ) :
      e (fun i => (a i : ℂ)) = (b.equivFun.symm a : V) := by
    unfold e
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
    change _ = exp.ker.subtype (∑ i, a i • b i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, Int.cast_smul_eq_zsmul, map_zsmul]
    rfl
  have hsingle (i : Idx) : e (Pi.single i 1) = (b i : V) := by
    unfold e
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
    · simp [hB]
    · intro j _ hji
      simp [Pi.single_apply, hji]
    · simp
  refine ⟨e, hsingle, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · let x : exp.ker := ⟨e z, hz⟩
    have h : z = fun i => (b.equivFun x i : ℂ) := by
      apply e.injective
      rw [he, LinearEquiv.symm_apply_apply]
    exact fun i => ⟨_, congrFun h i⟩
  · choose a ha using hz
    rw [show z = fun i => (a i : ℂ) from funext ha, he]
    exact (b.equivFun.symm a).property

end Q484.Readout

