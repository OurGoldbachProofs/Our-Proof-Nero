import Q484.Rank.TensorLog
import Q484.Curve.Integration

namespace Q484.Curve
open Module Q484.Rank

variable {A V K : Type*} [AddCommGroup A] [Field K] [AddCommGroup V] [Module K V]

/-- The rational subspace and its imaginary translate have zero
intersection. It suffices to know the conjugation identities on the
generators of the rational subspace. -/
theorem cm_rank_double {W : Type*} [AddCommGroup W] [Module ℚ W]
    (S : Set W) (I c : W →ₗ[ℚ] W)
    (fixed : ∀ x ∈ S, c x = x) (rev : ∀ x ∈ S, c (I x) = -I x)
    (sq : ∀ x ∈ S, I (I x) = -x)
    (r : ℕ) (hr : finrank ℚ (Submodule.span ℚ S) = r) (pos : 0 < r) :
    finrank ℚ (Submodule.span ℚ S ⊔ (Submodule.span ℚ S).map I : Submodule ℚ W) = 2*r := by
  let U := Submodule.span ℚ S
  haveI : FiniteDimensional ℚ U := by
    by_contra h
    have zero := Module.finrank_of_not_finite h
    change finrank ℚ U = r at hr
    omega
  have ext (f g : W →ₗ[ℚ] W) (h : ∀ x ∈ S, f x = g x) (x : W) (hx : x ∈ U) :
      f x = g x := by
    have inc : U ≤ LinearMap.ker (f-g) := Submodule.span_le.mpr fun y hy =>
      LinearMap.mem_ker.mpr (by simp [h y hy])
    exact sub_eq_zero.mp (show f x - g x = 0 from inc hx)
  have hf (x) (hx : x ∈ U) : c x = x := ext c LinearMap.id fixed x hx
  have hv (x) (hx : x ∈ U) : c (I x) = -I x := ext (c.comp I) (-I) rev x hx
  have hs (x) (hx : x ∈ U) : I (I x) = -x :=
    ext (I.comp I) (-LinearMap.id) sq x hx
  have inj : Function.Injective (I.comp U.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change I x.val = 0 at hx
    have h := hs _ x.property
    rw [hx,map_zero,zero_eq_neg] at h
    exact Subtype.ext (by simpa using h)
  have eq : finrank ℚ (U.map I) = r := by
    have he : LinearMap.range (I.comp U.subtype) = U.map I := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
    rw [← he, LinearMap.finrank_range_of_inj inj]
    exact hr
  have dis : U ⊓ U.map I = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨y,hy,e⟩ := hx.2
    have h := hv y hy
    rw [e,hf x hx.1] at h
    have z : (2 : ℚ) • x = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
    exact (smul_eq_zero.mp z).resolve_left (by norm_num)
  have bound := Submodule.finrank_sup_add_finrank_inf_eq U (U.map I)
  rw [dis, finrank_bot, add_zero, eq] at bound
  change finrank ℚ U = r at hr
  rw [hr, ← two_mul] at bound
  exact bound



/-- In the trace-kernel example the real and imaginary images already
supply four independent directions. The upper inclusion comes from
the geometric coefficient computation in the block theorem. -/
theorem trace_sigma_rank (Γ : AddSubgroup A) (I c : A →+ A)
    (fixed : ∀ x ∈ Γ, c x = x) (rev : ∀ x ∈ Γ, c (I x) = -I x)
    (sq : ∀ x ∈ Γ, I (I x) = -x)
    (L : A →+ V) (i : K) (scalar : ∀ x ∈ Γ, L (I x) = i • L x)
    (hr : finrank ℚ (Submodule.span ℚ (rationalTensor A '' (Γ : Set A))) = 2)
    (cover : ∀ x ∈ logPreimage Γ L K,
      ∃ n : ℕ, 0 < n ∧ ∃ a ∈ Γ, ∃ b ∈ Γ, n • x = a + I b) :
    finrank ℚ (Submodule.span ℚ (rationalTensor A '' logPreimage Γ L K)) = 4 := by
  let U := Submodule.span ℚ (rationalTensor A '' (Γ : Set A))
  let J := rationalLift ((rationalTensor A).comp I)
  let C := rationalLift ((rationalTensor A).comp c)
  have eq : Submodule.span ℚ (rationalTensor A '' logPreimage Γ L K) = U ⊔ U.map J := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨n,hn,a,ha,b,hb,e⟩ := cover x hx
      have mem : rationalTensor A (n • x) ∈ (U ⊔ U.map J : Submodule ℚ _) := by
        rw [e,map_add]
        apply Submodule.add_mem
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a,ha,rfl⟩)
        exact Submodule.mem_sup_right ⟨_,Submodule.subset_span ⟨b,hb,rfl⟩,by simp [J]⟩
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at mem
      have h := (U ⊔ U.map J).smul_mem (n : ℚ)⁻¹ mem
      rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at h
    · apply sup_le
      · apply Submodule.span_mono
        apply Set.image_mono
        intro x hx
        exact Submodule.subset_span ⟨x,hx,rfl⟩
      unfold U
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨I x,?_,by simp [J]⟩
      change L (I x) ∈ Submodule.span K (L '' (Γ : Set A))
      rw [scalar x hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,hx,rfl⟩)
  rw [eq]
  refine cm_rank_double _ J C ?_ ?_ ?_ 2 hr (by decide)
  · rintro _ ⟨x,hx,rfl⟩
    simp [C,fixed x hx]
  · rintro _ ⟨x,hx,rfl⟩
    simp [C,J,rev x hx]
  · rintro _ ⟨x,hx,rfl⟩
    simp [J,sq x hx]

end Q484.Curve
