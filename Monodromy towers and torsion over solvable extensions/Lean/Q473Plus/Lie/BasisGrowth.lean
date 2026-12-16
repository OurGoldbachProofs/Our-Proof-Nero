import Q473Plus.Lie.UniversalGrowth
namespace Q473Plus.Lie.Grid.Model
variable {r : ℕ} {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem maps_layer (A : M →ₗ[R] M →ₗ[R] M) (B : N →ₗ[R] N →ₗ[R] N)
    (e : M →ₗ[R] N) (h : ∀ u v, e (A u v) = B (e u) (e v)) (n : ℕ)
    {x : M} (hx : x ∈ layer A ⊤ n) : e x ∈ layer B ⊤ n := by
  induction n generalizing x with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer] at hx ⊢
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu
    | mem x hx =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hx
      rw [h]
      exact Submodule.subset_span ⟨_,ih hu,_,ih hv,rfl⟩

theorem basis_growth {p : ℕ} [Fact p.Prime] [Module ℤ_[p] M]
    (theory : Decomposition r) (e : M ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t m k : ℕ)
    (det : ∃ y ∈ layer A ⊤ r, ¬ (p : ℤ_[p])^(t+1) ∣ φ y)
    (deep : ∀ y ∈ layer A ⊤ m, (p : ℤ_[p])^k ∣ φ y) :
    k ≤ universalBound r theory * 2^m * (t+1) := by
  let u (i : Fin r) := e.symm (Pi.single i 1)
  let c (a i j : Fin r) := e (A (u i) (u j)) a
  let g (i : Fin r) := φ (u i)
  have hb (x y : Fin r → ℤ_[p]) : e (A (e.symm x) (e.symm y)) = bracket c x y := by
    induction x using coordinates with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | smul a b hb => simp [hb]
    | base i =>
      induction y using coordinates with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | smul a b hb => simp [hb]
      | base j =>
        funext l
        change c l i j = ∑ s, ∑ t, c l s t * (Pi.single i 1 : Fin r → ℤ_[p]) s *
          (Pi.single j 1 : Fin r → ℤ_[p]) t
        simp [Pi.single_apply]
  have hf (x : Fin r → ℤ_[p]) : φ (e.symm x) = functional g x := by
    induction x using coordinates with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | smul a b hb => simp [hb]
    | base i =>
      change g i = ∑ j, g j * (Pi.single i 1 : Fin r → ℤ_[p]) j
      simp [Pi.single_apply]
  refine universal_growth theory c g ?_ ?_ t m k ?_ ?_
  · intro x y
    rw [← hb,← hb,sk,map_neg]
  · intro x y z
    unfold Jac
    simp only [← hb,LinearEquiv.symm_apply_apply]
    rw [jac,map_add]
  · obtain ⟨y,hy,hn⟩ := det
    refine ⟨e y,maps_layer A (bracket c) e.toLinearMap ?_ r hy,?_⟩
    · intro x z
      simpa using hb (e x) (e z)
    · simpa only [← hf,LinearEquiv.symm_apply_apply] using hn
  · intro y hy
    rw [← hf]
    apply deep
    refine maps_layer (bracket c) A e.symm.toLinearMap ?_ m hy
    intro x z
    change e.symm (bracket c x z) = _
    rw [← hb,LinearEquiv.symm_apply_apply]
    all_goals rfl
end Q473Plus.Lie.Grid.Model
