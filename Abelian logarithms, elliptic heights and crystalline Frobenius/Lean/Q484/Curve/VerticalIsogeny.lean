import Q484.Curve.VerticalZeros

namespace Q484.Curve
open Module MvPolynomial

/-- The tangent kernel of the projected image is the image of the
vertical kernel under the quotient differential. -/
theorem projected_kernel_zero {k E F H : Type*} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    (T : Submodule k (E × F)) (q : F →ₗ[k] H)
    (kernel : Submodule k H)
    (lift : ∀ u ∈ kernel, ∃ w, ((0 : E), w) ∈ T ∧ q w = u)
    (kill : ∀ w, ((0 : E), w) ∈ T → q w = 0) :
    finrank k kernel = 0 := by
  have e : kernel = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro u hu
    obtain ⟨w, hw, rfl⟩ := lift u hu
    rw [kill w hw]
    exact Submodule.zero_mem _
  rw [e]
  simp

/-- A graph projecting bijectively onto the first factor defines a linear
map even for infinite-dimensional rationalized point spaces. -/
theorem rational_graph {B W : Type*} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W]
    (G : Submodule ℚ (B × W))
    (onto : ∀ b : B, ∃ w, (b,w) ∈ G)
    (ker : ∀ w : W, ((0 : B),w) ∈ G → w = 0) :
    ∃ f : B →ₗ[ℚ] W, ∀ b w, (b,w) ∈ G ↔ f b = w := by
  choose f hf using onto
  have unique : ∀ b w, (b,w) ∈ G → f b = w := by
    intro b w hw
    have h := G.sub_mem (hf b) hw
    change (b - b, f b - w) ∈ G at h
    rw [sub_self] at h
    exact sub_eq_zero.mp (ker _ h)
  let F : B →ₗ[ℚ] W :=
    { toFun := f
      map_add' := fun b c => unique _ _ (G.add_mem (hf b) (hf c))
      map_smul' := fun a b => unique _ _ (G.smul_mem a (hf b)) }
  refine ⟨F, fun b w => ⟨unique b w, ?_⟩⟩
  rintro rfl
  exact hf b

/-- Supplies the isogeny argument of commonZeros_vertical_bound.
Geometric inputs are the differential of the quotient, tangent lifting,
finite kernel torsion in dimension zero and recognition of algebraic graphs.
No finite-rank hypothesis is made on the ambient point spaces. -/
theorem vertical_isogeny {k K σ ρ ι H B W : Type*}
    [Field k] [Field K] [Algebra k K] [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W]
    (M : Matrix ρ ι (MvPolynomial σ k)) (x : σ → K)
    (D : Submodule ℚ (B →ₗ[ℚ] W))
    (T : Submodule k ((σ → k) × (ρ → k))) (U : Submodule k (ρ → k))
    (q : (ρ → k) →ₗ[k] H) (kernel : Submodule k H)
    (G : Submodule ℚ (B × W))
    (vertical : ∀ w, ((0 : σ → k), w) ∈ T → w ∈ U)
    (lift : ∀ u ∈ kernel, ∃ w, ((0 : σ → k), w) ∈ T ∧ q w = u)
    (maximal : (∀ w ∈ U, (fun i => algebraMap k K (w i)) ∈ columnsAt M x) →
      U ≤ LinearMap.ker q)
    (torsion : finrank k kernel = 0 → ∀ w : W, ((0 : B),w) ∈ G →
      ∃ n : ℕ, 0 < n ∧ n • w = 0)
    (onto : ∀ b : B, ∃ w, (b,w) ∈ G)
    (recognize : ∀ f : B →ₗ[ℚ] W, (∀ b w, (b,w) ∈ G ↔ f b = w) → f ∈ D) :
    (∀ w ∈ U, (fun i => algebraMap k K (w i)) ∈ columnsAt M x) →
      (∀ u : W, ((0 : B), u) ∈ G → u = 0) ∧
      ∃ d : D, ∀ b : B, (b, d.val b) ∈ G := by
  intro alg
  have zero := projected_kernel_zero T q kernel lift
    (fun w hw => LinearMap.mem_ker.mp (maximal alg (vertical w hw)))
  have ker : ∀ w : W, ((0 : B),w) ∈ G → w = 0 := by
    intro w hw
    obtain ⟨n, hn, he⟩ := torsion zero w hw
    rw [← Nat.cast_smul_eq_nsmul ℚ] at he
    exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨f, hf⟩ := rational_graph G onto ker
  exact ⟨ker, ⟨f, recognize f hf⟩, fun b => (hf b _).mpr rfl⟩

end Q484.Curve
