import Q473Plus.Lie.Extension

namespace Q473Plus.Lie.Grid
noncomputable section

def integralScalars (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by change ‖(0 : K)‖ ≤ 1; simp
  one_mem' := by change ‖(1 : K)‖ ≤ 1; simp
  neg_mem' := by
    intro x hx
    change ‖-x‖ ≤ 1
    rw [norm_neg]
    exact hx
  add_mem' := by
    intro x y hx hy
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy

variable {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℕ}

def integralBracket (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K)) :
    (Fin r → K) →ₗ[integralScalars K] (Fin r → K) →ₗ[integralScalars K] (Fin r → K) where
  toFun x := (B x).restrictScalars (integralScalars K)
  map_add' := by intro x y; ext z i; simp
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change B ((c : K) • x) y = (c : K) • B x y
    rw [map_smul, LinearMap.smul_apply]

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem ball_mem_extension (ι : M → Fin r → K) (L : Submodule R M)
    (basis : ∀ i : Fin r, ∃ x ∈ L, ι x = Pi.single i 1) :
    ∀ z : Fin r → K, ‖z‖ ≤ 1 → z ∈ Submodule.span (integralScalars K) (ι '' (L : Set M)) := by
  intro z hz
  let c : Fin r → integralScalars K :=
    fun i => ⟨z i, (pi_norm_le_iff_of_nonneg zero_le_one).mp hz i⟩
  have eq : z = ∑ i, c i • (Pi.single i 1 : Fin r → K) := by
    funext j
    rw [Finset.sum_apply]
    change z j = ∑ i, z i * ((Pi.single i 1 : Fin r → K) j)
    simp [Pi.single_apply]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨x,hx,he⟩ := basis i
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,hx,he⟩)

theorem extendedLayer_bound (b : M →ₗ[R] M →ₗ[R] M)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (ι : M → Fin r → K) (hb : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (L : Submodule R M) (φ : (Fin r → K) →ₗ[K] K) (m : ℕ)
    {C : ℝ} (hc : 0 ≤ C) (deep : ∀ x ∈ layer b L m, ‖φ (ι x)‖ ≤ C) :
    ∀ z ∈ layer (integralBracket B) (Submodule.span (integralScalars K) (ι '' (L : Set M))) m,
      ‖φ z‖ ≤ C := by
  intro z hz
  have h := layer_extension b (integralBracket B) ι hb L m hz
  clear hz
  induction h using Submodule.span_induction with
  | mem z he =>
    obtain ⟨x,hx,rfl⟩ := he
    exact deep x hx
  | zero => simpa using hc
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    change ‖φ ((c : K) • x)‖ ≤ C
    rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖(c : K)‖ ≤ 1 from c.2)).trans hx

end
end Q473Plus.Lie.Grid
