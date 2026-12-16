import Q484.Curve.VerticalZeros

namespace Q484.Curve
open Module MvPolynomial

/- §12.2, lines 4293–4296. We use the Zariski topology on geometric points.
The two dimension facts used here are the cofinite topology on the source
curve and the existence of an infinite proper closed set in the quotient.
No continuity of addition for the product topology is needed. -/
theorem stoll_coset_trivial {A X Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (f : X → A) (q : A →+ Y) (hf : Continuous f) (hq : Continuous q)
    (surj : Function.Surjective q)
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (z : Y) (H : AddSubgroup Y) (closed : IsClosed (H : Set Y))
    (conn : IsConnected (H : Set Y))
    (translate : Continuous (fun y : Y => y - z))
    (contained : ∀ y : Y, y - z ∈ H → y ∈ Set.range (q ∘ f)) :
    H = ⊥ := by
  classical
  have proper : H ≠ ⊤ := by
    intro ht
    have onto : Function.Surjective (q ∘ f) := fun y => contained y (by rw [ht]; trivial)
    obtain ⟨S,hS,hs,hi⟩ := dim
    have hne : (q ∘ f) ⁻¹' S ≠ Set.univ := by
      intro hu
      apply hs
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨x,rfl⟩ := onto y
      exact (show x ∈ (q ∘ f) ⁻¹' S by rw [hu]; trivial)
    apply hi
    apply ((curve _ (hS.preimage (hq.comp hf)) hne).image (q ∘ f)).subset
    intro y hy
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,hy,rfl⟩
  let S := {x : X | q (f x) - z ∈ H}
  have hS : IsClosed S := closed.preimage (translate.comp (hq.comp hf))
  have hne : S ≠ Set.univ := by
    intro hu
    have allmem (x : X) : q (f x) - z ∈ H := by change x ∈ S; rw [hu]; trivial
    have ht : H.comap q = ⊤ := by
      apply generate _ (closed.preimage hq)
      intro x y
      change q (f x - f y) ∈ H
      rw [map_sub]
      simpa only [sub_sub_sub_cancel_right] using H.sub_mem (allmem x) (allmem y)
    apply proper
    apply top_unique
    intro y _
    obtain ⟨a,rfl⟩ := surj y
    change a ∈ H.comap q
    rw [ht]
    trivial
  have fin : (H : Set Y).Finite := by
    apply ((curve S hS hne).image (fun x => q (f x) - z)).subset
    intro y hy
    obtain ⟨x,hx⟩ := contained (y + z) (by simpa using hy)
    change q (f x) = y + z at hx
    have he : q (f x) - z = y := by rw [hx,add_sub_cancel_right]
    exact ⟨x,show q (f x) - z ∈ H by rw [he]; exact hy,he⟩
  apply eq_bot_iff.mpr
  intro y hy
  rw [AddSubgroup.mem_bot]
  by_contra hn
  have cover : (H : Set Y) ⊆ {0} ∪ ((H : Set Y) \ {0}) := by
    intro x hx
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  obtain ⟨w,_,hw,hw'⟩ := isPreconnected_closed_iff.mp conn.isPreconnected
    {0} ((H : Set Y) \ {0}) isClosed_singleton (fin.diff.isClosed) cover
    ⟨0,H.zero_mem,rfl⟩ ⟨y,hy,hy,hn⟩
  exact hw'.2 hw

theorem commonZeros_geometry_bound {A X Y k K F ρ : Type*}
    [AddCommGroup A] [AddCommGroup Y] [Field k] [Infinite k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Fintype ρ]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ Y)
    (L : A →+ (ρ → K)) (N : A →+ (ρ → F))
    (params : ∀ S : Set A, S.Finite →
      ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
        (x : Fin n → K) (y : Fin n → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i))
    {B W σ ι : Type*} [Fintype ι] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W] (rat : Y →+ W)
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (D : Submodule ℚ (B →ₗ[ℚ] W)) [FiniteDimensional ℚ D]
    (P : B) (U : W → Submodule k (ρ → k))
    (G : W → Submodule ℚ (B × W))
    (T : W → Submodule k ((σ → k) × (ρ → k)))
    (onto : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ y, ∃ z, (y, z) ∈ T v)
    (vertical : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ w ∈ U v, ((0 : σ → k), w) ∈ T v)
    (bound : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ y z, (y, z) ∈ T v →
      finrank k (columnsAt M y ⊔ Submodule.span k {z} : Submodule k (ρ → k)) ≤
        finrank K (columnsAt M x))
    (multiple : ∀ v ∈ rat '' (q '' logPreimage Γ L K),
      ∃ a : ℚ, a ≠ 0 ∧ (a • P, a • v) ∈ G v)
    (isogeny : ∀ v ∈ rat '' (q '' logPreimage Γ L K),
      (∀ w ∈ U v, (fun i => algebraMap k K (w i)) ∈ columnsAt M x) →
      (∀ u : W, ((0 : B), u) ∈ G v → u = 0) ∧
      ∃ d : D, ∀ b : B, (b, d.val b) ∈ G v)
    (points : Finset Y) (group : Y → AddSubgroup Y)
    (degree : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (ggk : FiniteDimensional ℚ (Submodule.span ℚ (rat '' (q '' logPreimage Γ L K))) →
      (points.card : ℝ) ≤ c ^ (1 + finrank ℚ (Submodule.span ℚ (rat '' (q '' logPreimage Γ L K)))))
    (cover : ∀ y ∈ Set.range (q ∘ f) ∩ (q '' logPreimage Γ L K),
      ∃ z ∈ points, y - z ∈ group z)
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (hf : Continuous f) (hq : Continuous q) (surj : Function.Surjective q)
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (translate : ∀ z, Continuous (fun y : Y => y - z))
    (cosets : ∀ z ∈ points, IsClosed (group z : Set Y) ∧ IsConnected (group z : Set Y) ∧
      ∀ y : Y, y - z ∈ group z → y ∈ Set.range (q ∘ f))
    (support : Y → Finset X) (order : Y → X → ℕ)
    (pullback : ∀ y ∈ points, ∀ x, q (f x) = y → x ∈ support y)
    (positive : ∀ y ∈ points, ∀ x ∈ support y, 1 ≤ order y x)
    (total : ∀ y ∈ points, ∑ x ∈ support y, order y x = degree) :
    commonZeros Γ f L K = commonZeros Γ f N F ∧
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + finrank ℚ D) := by
  have trivialCoset (z) (hz : z ∈ points) : group z = ⊥ :=
    stoll_coset_trivial f q hf hq surj curve dim generate z (group z)
      (cosets z hz).1 (cosets z hz).2.1 (translate z) (cosets z hz).2.2
  have hr := vertical_evaluation_bound M hx D P (rat '' (q '' logPreimage Γ L K)) U G
    (fun v hv => projection_fibre_bound M x (T v) (U v) (onto v hv) (vertical v hv)
      (bound v hv)) multiple isogeny
  have centres : ∀ x ∈ f ⁻¹' logPreimage Γ L K, (q ∘ f) x ∈ points := by
    intro x hx
    obtain ⟨z,hz,h⟩ := cover (q (f x)) ⟨⟨x,rfl⟩,⟨f x,hx,rfl⟩⟩
    rw [trivialCoset z hz,AddSubgroup.mem_bot,sub_eq_zero] at h
    change q (f x) ∈ points
    rw [h]
    exact hz
  rw [commonZeros_eq,commonZeros_eq]
  refine ⟨congrArg (fun s : Set A => f ⁻¹' s) (common_generic_span Γ L N params), ?_⟩
  exact stollBound (q ∘ f) _ points support order degree _ _ c hc hr.2 (ggk hr.1)
    centres (fun x hx => pullback _ (centres x hx) x rfl) positive total

theorem commonZeros_zero_quotient {A X Y V K : Type*} [AddCommGroup A] [AddCommGroup Y]
    [Subsingleton Y] [AddCommGroup V] [Field K] [Module K V]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ Y) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K) :
    commonZeros Γ f L K = Set.univ := by
  rw [commonZeros_eq]
  exact Set.eq_univ_of_forall fun x => kernel (f x) (Subsingleton.elim _ _)


/-- §12.2, lines 4307–4310. Galois stability of the finite image follows
by comparing the logarithm with the logarithm at the conjugate embedding. -/
theorem stoll_image_stable {A X V K : Type*} [AddCommGroup A]
    [AddCommGroup V] [Field K] [Module K V] [FiniteDimensional K V]
    (Γ : AddSubgroup A) (f : X → A) (L : A →+ V)
    (σ : A →+ A)
    (preserves : ∀ x, σ (f x) ∈ Set.range f)
    (aug : ∀ a, finrank K (Submodule.span K (insert (L a) (L '' (Γ : Set A)))) =
      finrank K (Submodule.span K (insert (L (σ a)) (L '' (Γ : Set A))))) :
    σ '' (f '' commonZeros Γ f L K) ⊆ f '' commonZeros Γ f L K := by
  rw [commonZeros_eq]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := preserves x
  refine ⟨y,?_,hy⟩
  change f y ∈ logPreimage Γ L K
  change f x ∈ logPreimage Γ L K at hx
  rw [hy,in_logPreimage_iff_rank,← aug]
  exact (in_logPreimage_iff_rank Γ L (f x)).mp hx

/-- The logarithm on the local group may be evaluated on the closure,
while the algebraic points are transported through a separate embedding. -/
theorem stoll_image_closure {A X G V K : Type*} [AddCommGroup A]
    [AddCommGroup G] [TopologicalSpace G] [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (Γ : AddSubgroup A) (f : X → A) (ι : A →+ G) (L : G →+ V)
    (continuous : Continuous L) :
    Set.range f ∩ ι ⁻¹' closure (ι '' (Γ : Set A)) ⊆
      f '' commonZeros Γ f (L.comp ι) K := by
  rw [commonZeros_eq]
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  refine ⟨x,?_,rfl⟩
  let S := Submodule.span K ((L.comp ι) '' (Γ : Set A))
  have h : closure (ι '' (Γ : Set A)) ⊆ L ⁻¹' (S : Set V) := by
    apply closure_minimal _ (S.closed_of_finiteDimensional.preimage continuous)
    rintro _ ⟨a,ha,rfl⟩
    exact Submodule.subset_span ⟨a,ha,rfl⟩
  exact h hx

end Q484.Curve
