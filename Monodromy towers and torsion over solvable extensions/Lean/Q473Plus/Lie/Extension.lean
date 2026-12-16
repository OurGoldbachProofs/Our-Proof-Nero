import Q473Plus.Lie.Growth

namespace Q473Plus.Lie

variable {R S M V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V]

omit [Algebra R S] in
theorem layer_extension (b : M →ₗ[R] M →ₗ[R] M) (B : V →ₗ[S] V →ₗ[S] V)
    (ι : M → V) (hb : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (L : Submodule R M) (h : ℕ) :
    layer B (Submodule.span S (ι '' (L : Set M))) h ≤
      Submodule.span S (ι '' (layer b L h : Set M)) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := ih hx
    have hy' := ih hy
    let W := Submodule.span S (ι '' (layer b L (h+1) : Set M))
    change B x y ∈ W
    suffices H : Submodule.span S (ι '' (layer b L h : Set M)) ≤
        W.comap (B.flip y) from H hx'
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    suffices H : Submodule.span S (ι '' (layer b L h : Set M)) ≤
        W.comap (B (ι u)) from H hy'
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change B (ι u) (ι v) ∈ W
    rw [hb]
    apply Submodule.subset_span
    refine ⟨b u v, ?_, rfl⟩
    rw [layer]
    exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem deep_extension (b : M →ₗ[R] M →ₗ[R] M) (B : V →ₗ[S] V →ₗ[S] V)
    (ι : M → V) (hb : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (φ : M →ₗ[R] R) (ψ : V →ₗ[S] S) (hc : ∀ x, ψ (ι x) = algebraMap R S (φ x))
    (L : Submodule R M) (h k : ℕ) (p : R)
    (deep : ∀ x ∈ layer b L h, p^k ∣ φ x) :
    ∀ x ∈ layer B (Submodule.span S (ι '' (L : Set M))) h, (algebraMap R S p)^k ∣ ψ x := by
  intro x hx
  have hi := layer_extension b B ι hb L h hx
  have H : Submodule.span S (ι '' (layer b L h : Set M)) ≤
      Submodule.comap ψ (Ideal.span {(algebraMap R S p)^k}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    change ψ (ι y) ∈ Ideal.span {(algebraMap R S p)^k}
    rw [Ideal.mem_span_singleton, hc, ← map_pow]
    exact map_dvd _ (deep y hy)
  exact Ideal.mem_span_singleton.mp (H hi)

theorem growth_after_extension [IsDomain S]
    (b : M →ₗ[R] M →ₗ[R] M) (B : V →ₗ[S] V →ₗ[S] V)
    (ι : M → V) (hb : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (φ : M →ₗ[R] R) (ψ : V →ₗ[S] S) (hc : ∀ x, ψ (ι x) = algebraMap R S (φ x))
    (L : Submodule R M) (h k : ℕ) (p : R)
    (deep : ∀ x ∈ layer b L h, p^k ∣ φ x)
    (π : S) (hπ : algebraMap R S p = π) (hp : π ≠ 0) {d : S} (hd : d * 2 = π)
    {e f H : V} {s c t : ℕ}
    (he : e ∈ Submodule.span S (ι '' (L : Set M)))
    (hf : f ∈ Submodule.span S (ι '' (L : Set M)))
    (hH : H ∈ Submodule.span S (ι '' (L : Set M)))
    (ef : B e f = π ^ s • H) (He : B H e = (2 * π ^ s) • e)
    (fH : B f H = (2 * π ^ s) • f)
    (detect : (¬ π ^ (2*s+1) ∣ ψ e) ∨ (¬ π ^ (2*s+1) ∣ ψ f) ∨
      (¬ π ^ (2*s+1) ∣ ψ H))
    (hs : s ≤ c * (t+1)) :
    k ≤ (2*c+1) * 2^h * (t+1) := by
  have hx := deep_extension b B ι hb φ ψ hc L h k p deep
  rw [hπ] at hx
  exact growth_bound hp hd he hf hH ef He fH ψ detect hs hx

end Q473Plus.Lie
