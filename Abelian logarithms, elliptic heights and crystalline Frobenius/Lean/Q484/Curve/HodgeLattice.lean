import Q484.Curve.HodgeBlocks
import Q484.Curve.Saturation

namespace Q484.Curve
open Module
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 800000

variable {M T : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup T] [Module ℂ T]

theorem hodge_rational_period_injective (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (fiber : ∀ x y, period x = period y ↔ H x = H y)
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x)) :
    Function.Injective fun x : M => period ((1 : ℂ) ⊗ₜ[ℚ] x) := by
  intro x y h
  have h₁ := (fiber ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] y)).mp h
  have h₂ := congrArg (hodgeConjugation M) h₁
  rw [swap, swap, hodgeConjugation_tmul, hodgeConjugation_tmul, map_one,
    LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
    h₁] at h₂
  have he := sub_left_inj.mp h₂
  have hk : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective
  obtain ⟨l,hl⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective hk
  have hl₁ : l 1 = 1 := by
    have e := LinearMap.congr_fun hl (1 : ℚ)
    simpa using e
  have e := congrArg (TensorProduct.map l (LinearMap.id : M →ₗ[ℚ] M)) he
  simpa [hl₁] using congrArg (TensorProduct.lid ℚ M) e

theorem hodge_clear_lattice {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (span : Submodule.span ℚ (Λ : Set M) = ⊤) (P : Module.End ℚ M) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Λ, n • P x ∈ Λ := by
  classical
  have clear (j : J) : ∃ n : ℕ, 0 < n ∧ n • P (b j) ∈ Λ := by
    have h : P (b j) ∈ Submodule.span ℚ ((AddMonoidHom.id M) '' (Λ : Set M)) := by
      change P (b j) ∈ Submodule.span ℚ (id '' (Λ : Set M))
      rw [Set.image_id, span]
      exact Submodule.mem_top
    obtain ⟨n,hn,y,hy,he⟩ := clear_point_span Λ (AddMonoidHom.id M) h
    exact ⟨n,hn,by rw [he]; exact hy⟩
  choose d hd hmem using clear
  let N := ∏ j, d j
  let W : AddSubgroup M := Λ.comap (N • P.toAddMonoidHom)
  have le : Λ ≤ W := by
    rw [← gen, AddSubgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    change N • P (b j) ∈ Λ
    obtain ⟨k,hk⟩ : d j ∣ N := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    rw [hk, Nat.mul_comm, mul_smul]
    exact Λ.nsmul_mem (hmem j) k
  exact ⟨N,Finset.prod_pos (fun j _ => hd j),fun _ hx => le hx⟩

/-- The remaining comparison input is Chow algebraicity and rigidity
for holomorphic torus endomorphisms preserving integral periods
(paper, proof of Corollary saturation, CM Proposition 7.9). -/
theorem hodge_lattice_realize {D : Type*} [Ring D] [Algebra ℚ D]
    [Module D M] [IsScalarTower ℚ D M]
    {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (span : Submodule.span ℚ (Λ : Set M) = ⊤)
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T) (onto : Function.Surjective period)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (fiber : ∀ x y, period x = period y ↔ H x = H y)
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (chow : ∀ f : Module.End ℂ T,
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period ((1 : ℂ) ⊗ₜ[ℚ] x)) = period ((1 : ℂ) ⊗ₜ[ℚ] y)) →
      ∃ u : D, ∀ x : M, f (period ((1 : ℂ) ⊗ₜ[ℚ] x)) = period ((1 : ℂ) ⊗ₜ[ℚ] (u • x)))
    (P : Module.End ℚ M) (hP : Commute (P.baseChange ℂ) H) :
    ∃ u : D, ∀ x : M, P x = u • x := by
  obtain ⟨f,hf⟩ := hodge_period_descent period onto H fiber P hP
  have inj := hodge_rational_period_injective period H fiber swap
  obtain ⟨n,hn,hN⟩ := hodge_clear_lattice b Λ gen span P
  have he (x : M) : (n • f) (period ((1 : ℂ) ⊗ₜ[ℚ] x)) =
      period ((1 : ℂ) ⊗ₜ[ℚ] (n • P x)) := by
    have hm : (1 : ℂ) ⊗ₜ[ℚ] (n • P x) = n • ((1 : ℂ) ⊗ₜ[ℚ] (P x)) :=
      map_nsmul (TensorProduct.mk ℚ ℂ M 1) n (P x)
    rw [LinearMap.smul_apply, hf, hm, map_nsmul]
  obtain ⟨u,hu⟩ := chow (n • f) (fun x hx => ⟨n • P x,hN x hx,he x⟩)
  refine ⟨(n : ℚ)⁻¹ • u,fun x => ?_⟩
  have eq : n • P x = u • x := inj ((he x).symm.trans (hu x))
  rw [smul_assoc, ← eq, ← Nat.cast_smul_eq_nsmul ℚ n, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

end
end Q484.Curve

