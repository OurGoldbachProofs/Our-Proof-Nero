import Q473Plus.Lie.Perfect
namespace Q473Plus.Lie

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : V →ₗ[K] V →ₗ[K] V)

theorem preserve_triples (u : V →ₗ[K] V)
    (hu : ∀ x y, b (u x) (u y) = u (b x y)) :
    Submodule.span K (triples b) ≤ (Submodule.span K (triples b)).comap u := by
  apply Submodule.span_le.mpr
  rintro z ⟨e,f,H,hef,he,hf,hz⟩
  change u z ∈ Submodule.span K (triples b)
  apply Submodule.subset_span
  refine ⟨u e,u f,u H, by rw [hu,hef], by rw [hu,he,map_smul], by rw [hu,hf,map_smul], ?_⟩
  rcases hz with rfl | rfl | rfl <;> simp

theorem triples_ideal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (B : E →ₗ[ℂ] E →ₗ[ℂ] E)
    (expAd : E → ℂ → E →ₗ[ℂ] E)
    (preserve : ∀ x t u v, B (expAd x t u) (expAd x t v) = expAd x t (B u v))
    (tangent : ∀ x y, HasDerivAt (fun t => expAd x t y) (B x y) 0)
    (x y : E) (hy : y ∈ Submodule.span ℂ (triples B)) :
    B x y ∈ Submodule.span ℂ (triples B) := by
  let W := Submodule.span ℂ (triples B)
  have mem (t : ℂ) : expAd x t y ∈ W := preserve_triples B _ (preserve x t) hy
  apply W.isClosed_of_finiteDimensional.mem_of_tendsto (tangent x y).tendsto_slope
  apply Filter.Eventually.of_forall
  intro t
  rw [slope_def_module]
  exact W.smul_mem _ (W.sub_mem (mem t) (mem 0))

theorem levi_layers (S R : Submodule K V)
    (levi : S ⊔ R = ⊤)
    (left : ∀ x y, y ∈ S → b x y ∈ S)
    (right : ∀ x y, x ∈ S → b x y ∈ S)
    (n : ℕ) : layer b ⊤ n ≤ S ⊔ layer b R n := by
  induction n with
  | zero => rw [layer, layer, levi]
  | succ n ih =>
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp (ih hx)
    obtain ⟨c,hc,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih hy)
    rw [map_add b a u, LinearMap.add_apply, map_add (b u)]
    apply Submodule.mem_sup.mpr
    refine ⟨b a (c+v) + b u c, S.add_mem (right _ _ ha) (left _ _ hc), b u v, ?_, add_assoc _ _ _⟩
    rw [layer]
    exact Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

theorem triples_span [CharZero K] [FiniteDimensional K V]
    (R : Submodule K V) (levi : Submodule.span K (triples b) ⊔ R = ⊤)
    (left : ∀ x y, y ∈ Submodule.span K (triples b) → b x y ∈ Submodule.span K (triples b))
    (skew : ∀ x y, b x y = -b y x)
    {n N : ℕ} (solv : layer b R n = ⊥) (dim : Module.finrank K V ≤ N) :
    layer b ⊤ N = Submodule.span K (triples b) := by
  apply le_antisymm _ (triples_perfect b N)
  have h := levi_layers b _ R levi left (fun x y hx => by
    rw [skew]; exact Submodule.neg_mem _ (left _ _ hx)) n
  rw [solv, sup_bot_eq] at h
  exact (layer_eventually b dim n).trans h

theorem detect_triple (φ : V →ₗ[K] K) {N : ℕ}
    (span : layer b ⊤ N = Submodule.span K (triples b))
    {v : V} (hv : v ∈ layer b ⊤ N) (hne : φ v ≠ 0) :
    ∃ e f H, b e f = H ∧ b H e = (2 : K) • e ∧ b f H = (2 : K) • f ∧
      (φ e ≠ 0 ∨ φ f ≠ 0 ∨ φ H ≠ 0) := by
  by_contra! h
  have hker : layer b ⊤ N ≤ LinearMap.ker φ := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro z ⟨e,f,H,ef,he,hf,hz⟩
    obtain ⟨h₁,h₂,h₃⟩ := h e f H ef he hf
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hz with rfl | rfl | rfl <;> assumption
  exact hne (LinearMap.mem_ker.mp (hker hv))

end Q473Plus.Lie
