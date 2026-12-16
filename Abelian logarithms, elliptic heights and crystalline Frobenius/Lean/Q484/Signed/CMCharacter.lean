import Q484.Signed.Characters

namespace Q484.Signed

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]

/-- Lines 3830–3832. Divide the difference of a relation and its
conjugate by any nonzero coefficient of that difference. Every
resulting coefficient lies in the fixed field. -/
theorem cm_fixed_independent {β : Type*} [Fintype β]
    (σ : K ≃ₐ[F] K) (hinv : Function.Involutive σ)
    (hfix : ∀ a : K, σ a = a → ∃ b : F, algebraMap F K b = a)
    (τ : V →+ V) (hτ : ∀ (a : K) (x : V), τ (a • x) = σ a • τ x)
    (v : β → V) (hv : ∀ j, τ (v j) = v j) (hlin : LinearIndependent F v) :
    LinearIndependent K v := by
  classical
  have descend (d : β → K) (hd : ∀ j, σ (d j) = d j)
      (hz : ∑ j, d j • v j = 0) : ∀ j, d j = 0 := by
    choose b hb using fun j => hfix (d j) (hd j)
    have he : ∑ j, b j • v j = 0 := by
      refine Eq.trans ?_ hz
      apply Finset.sum_congr rfl
      intro j _
      rw [← hb j, algebraMap_smul]
    intro j
    rw [← hb j, Fintype.linearIndependent_iff.mp hlin b he j, map_zero]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply descend c _ hc
  intro i
  by_contra h
  have hn := sub_ne_zero.mpr h
  have conjRel : ∑ j, σ (c j) • v j = 0 := by
    simpa only [map_sum, hτ, hv, map_zero] using congrArg τ hc
  have fixed (j : β) : σ ((σ (c j) - c j) / (σ (c i) - c i)) =
      (σ (c j) - c j) / (σ (c i) - c i) := by
    rw [map_div₀, map_sub, map_sub, hinv, hinv, ← neg_sub (σ (c j)) (c j),
      ← neg_sub (σ (c i)) (c i), neg_div_neg_eq]
  have zero : ∑ j, ((σ (c j) - c j) / (σ (c i) - c i)) • v j = 0 := by
    simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, sub_smul,
      Finset.sum_sub_distrib, conjRel, hc, sub_self, smul_zero]
  exact (div_ne_zero hn hn) (descend _ fixed zero i)

/-- Lines 3830–3835. The rational points are fixed before transport.
Each quasi-isogeny induces an injective linear map on the rationalized
point space. Its image has the specified Galois character. -/
theorem cm_character_union {ι G W : Type*} [Fintype ι] [Group G]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
    [∀ i, Module K (U i)] [∀ i, IsScalarTower F K (U i)]
    [AddCommGroup W] [Module K W] {β : ι → Type*} [∀ i, Fintype (β i)]
    (σ : K ≃ₐ[F] K) (hinv : Function.Involutive σ)
    (hfix : ∀ a : K, σ a = a → ∃ b : F, algebraMap F K b = a)
    (τ : ∀ i, U i →+ U i) (hτ : ∀ i (a : K) (x : U i), τ i (a • x) = σ a • τ i x)
    (v : ∀ i, β i → U i) (hv : ∀ i j, τ i (v i j) = v i j)
    (hlin : ∀ i, LinearIndependent F (v i))
    (f : ∀ i, U i →ₗ[K] W) (hf : ∀ i, Function.Injective (f i))
    (χ : ι → G →* K) (hd : Function.Injective χ) (ρ : G → Module.End K W)
    (he : ∀ g i b, ρ g (f i (v i b)) = χ i g • f i (v i b)) :
    LinearIndependent K (fun p : Sigma β => f p.1 (v p.1 p.2)) := by
  refine character_union_independent χ hd ρ (fun i b => f i (v i b)) he ?_
  intro i
  have hi := cm_fixed_independent σ hinv hfix (τ i) (hτ i) (v i) (hv i) (hlin i)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  apply hf i
  rw [map_sum, map_zero]
  simpa only [map_smul] using hc

end Q484.Signed
