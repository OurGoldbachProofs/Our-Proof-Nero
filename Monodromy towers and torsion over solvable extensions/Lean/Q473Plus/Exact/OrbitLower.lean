import Q473Plus.Exact.OrbitIdeal
import Q473Plus.Exact.OrbitSelection

namespace Q473Plus.Exact
open NormedSpace Module Topology

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {W : Type*} [LieRing W] [LieAlgebra ℚ_[p] W] [LieAlgebra.IsSemisimple ℚ_[p] W]
    {G : Type*} [Group G] {I K R : Type*} [Finite I] [Finite K] [Fintype R] [DecidableEq R]

theorem orbitLower (ι : V →ₗ[ℚ_[p]] A) (inj : Function.Injective ι)
    (E : W ≃ₗ[ℚ_[p]] V)
    (br : ∀ x y, ι (E ⁅x,y⁆) = ι (E x) * ι (E y) - ι (E y) * ι (E x))
    (ρ : G →* Aˣ) (X : G → V)
    (small : ∀ g, ι (X g) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g, exp (ι (X g)) = (ρ g).val)
    (sp : Submodule.span ℚ_[p] (Set.range X) = ⊤)
    (act : G → V → V)
    (ad : ∀ g x, ι (act g x) = (ρ g).val * ι x * (ρ g⁻¹).val)
    (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (e : (R → ℤ_[p]) ≃L[ℤ_[p]] P) (dim : finrank ℚ_[p] V = Fintype.card R)
    (C : Set V) (hc : IsCompact C) (coord : I → K → V → ℚ_[p])
    (cont : ∀ i j, Continuous (coord i j))
    (detect : ∀ J : LieIdeal ℚ_[p] W, IsAtom J → ∃ i, ∀ x ∈ Jᶜ, ∀ j, coord i j (E x) = 0)
    (integral : ∀ g x, x ∈ C → act g x ∈ P)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (equiv : ∀ g a x, act g (D a x) = D a (act g x))
    (L : ℕ → Submodule ℤ_[p] V) (stable : ∀ g n x, x ∈ L n → act g x ∈ L n) :
    ∃ U : Submodule ℤ_[p] V, (U : Set V) ∈ 𝓝 (0 : V) ∧
      ∀ M : Submodule ℤ_[p] V, (∃ n a, M = (L n).map (D a)) →
      (M : Set V) ⊆ C → (∀ i, ∃ x ∈ M, ∃ j, ‖coord i j x‖ = 1) → U ≤ M := by
  have ca (g : G) : Continuous (act g) := by
    obtain ⟨f,hf⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    have eq : act g = fun x => f ((ρ g).val * ι x * (ρ g⁻¹).val) := by
      funext x
      rw [← ad]
      exact (LinearMap.congr_fun hf _).symm
    rw [eq]
    exact f.continuous_of_finiteDimensional.comp
      ((continuous_const.mul ι.continuous_of_finiteDimensional).mul continuous_const)
  let w (t : G × I) (y : primitiveTuples C coord) : P :=
    ⟨act t.1 (y.val t.2),integral _ _ (y.property t.2).1⟩
  have cw (t : G × I) : Continuous (w t) :=
    ((ca t.1).comp ((continuous_apply t.2).comp continuous_subtype_val)).subtype_mk _
  have full (y : primitiveTuples C coord) :
      Submodule.span ℚ_[p] (Set.range fun t : G × I => act t.1 (y.val t.2)) = ⊤ := by
    have spW : Submodule.span ℚ_[p] (Set.range (E.symm ∘ X)) = ⊤ := by
      change Submodule.span ℚ_[p] (Set.range (E.symm.toLinearMap ∘ X)) = ⊤
      rw [Set.range_comp,← Submodule.map_span,sp,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr E.symm.surjective
    have hit : ∀ J : LieIdeal ℚ_[p] W, IsAtom J → ∃ i, E.symm (y.val i) ∉ Jᶜ := by
      intro J hJ
      obtain ⟨i,hi⟩ := detect J hJ
      obtain ⟨j,hj⟩ := (y.property i).2
      refine ⟨i,fun hy => ?_⟩
      have h := hi _ hy j
      rw [E.apply_symm_apply] at h
      rw [h,norm_zero] at hj
      exact zero_ne_one hj
    have h := conjugate_orbit_full (ι.comp E.toLinearMap) (inj.comp E.injective) br ρ
      (E.symm ∘ X) (by simpa using small) (by simpa using lift) spW
      (fun g x => E.symm (act g (E x))) (by simpa using fun g x => ad g (E x))
      (fun i => E.symm (y.val i)) hit
    have m := congrArg (Submodule.map E.toLinearMap) h
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,
      LinearMap.range_eq_top.mpr E.surjective] at m
    simpa [Function.comp_def] using m
  obtain ⟨U,hu,lower⟩ := orbitSelection P op e.toLinearEquiv dim C hc coord cont act
    (fun t y => e.symm (w t y)) (fun t => e.symm.continuous.comp (cw t))
    (fun t y => congrArg Subtype.val (e.apply_symm_apply (w t y))) full
  refine ⟨U,hu,?_⟩
  rintro M ⟨n,a,rfl⟩ sub primitive
  apply lower _ sub primitive
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨act g x,stable g n x hx,(equiv g a x).symm⟩

end Q473Plus.Exact
