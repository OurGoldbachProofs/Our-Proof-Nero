import Q484.Curve.AugmentedTangent
import Q484.Rank.TensorLog

namespace Q484.Curve
open Module MvPolynomial Q484.Rank
noncomputable section

variable {k K σ ρ ι : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem polynomial_column_test (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x) (v : ρ → MvPolynomial σ k) :
    (fun i => aeval x (v i)) ∈ columnsAt M x ↔
    ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
      (fun i => aeval y (v i)) ∈ columnsAt M y := by
  let N : Matrix ρ (Option ι) (MvPolynomial σ k) :=
    Matrix.of fun i j => Option.elim j (v i) (M i)
  constructor
  · intro h y hy
    apply (augmented_le_iff _ _).mp
    rw [hy]
    exact augmented_tangent_rank M x N x hx (fun _ _ => rfl) h y _ y
      (fun _ _ => rfl) (fun _ => rfl)
  intro h
  have bound : (N.map (aeval x)).rank ≤ finrank K (columnsAt M x) := by
    apply (generic_rank_test N hx _).mpr
    intro y
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank k (columnsAt N y) ≤ _
    have le : columnsAt N y ≤ columnsAt M y ⊔
        Submodule.span k {fun i => aeval y (v i)} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j with
      | none => exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      | some j => exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,rfl⟩)
    have hb := (generic_rank_test M hx _).mp le_rfl y
    rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at hb
    change finrank k (columnsAt M y) ≤ finrank K (columnsAt M x) at hb
    refine (Submodule.finrank_mono le).trans ?_
    rcases hb.eq_or_lt with he | hl
    · exact ((augmented_le_iff _ _).mpr (h y he)).trans he.le
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (columnsAt M y)
      (Submodule.span k {fun i => aeval y (v i)})
    have hv : finrank k (Submodule.span k {fun i => aeval y (v i)}) ≤ 1 := by
      let w : Submodule.span k {fun i => aeval y (v i)} :=
        ⟨_, Submodule.subset_span (Set.mem_singleton _)⟩
      let f := LinearMap.toSpanSingleton k _ w
      have hf : Function.Surjective f := by
        intro z
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp z.property
        exact ⟨a, Subtype.ext ha⟩
      simpa using LinearMap.finrank_le_finrank_of_surjective hf
    omega
  rw [Matrix.rank_eq_finrank_span_cols] at bound
  change finrank K (columnsAt N x) ≤ finrank K (columnsAt M x) at bound
  have le : columnsAt M x ≤ columnsAt N x := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  rw [Submodule.eq_of_le_of_finrank_le le bound]
  exact Submodule.subset_span ⟨none,rfl⟩

variable {A Y V : Type*} [AddCommGroup A] [AddCommGroup Y] [AddCommGroup V]
  [CharZero K] [Module K V]

theorem quotient_log_span (Γ : AddSubgroup A) (L : A →+ V)
    (q : A →+ Y) (onto : Function.Surjective q) (logY : Y →+ (ρ → K))
    (dq : V →ₗ[K] (ρ → K)) (natural : ∀ a, logY (q a) = dq (L a))
    (ker : LinearMap.ker dq ≤ Submodule.span K (L '' (Γ : Set A)))
    (w : TensorProduct ℤ ℚ Y) :
    w ∈ Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K)) ↔
      rationalLift logY w ∈ (Submodule.span K (L '' (Γ : Set A))).map dq := by
  let S := Submodule.span K (L '' (Γ : Set A))
  constructor
  · have le : Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K)) ≤
        ((S.map dq).restrictScalars ℚ).comap (rationalLift logY) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      change rationalLift logY (rationalTensor Y (q a)) ∈ S.map dq
      rw [rationalLift_apply, natural]
      exact ⟨L a,ha,rfl⟩
    exact fun hw => le hw
  intro hw
  obtain ⟨n,hn,y,hy⟩ := rationalTensor_denominator w
  obtain ⟨a,rfl⟩ := onto y
  have hm : n • rationalLift logY w ∈ S.map dq := by
    rw [← Int.cast_smul_eq_zsmul K]
    exact (S.map dq).smul_mem _ hw
  rw [← map_zsmul, hy, rationalLift_apply, natural] at hm
  obtain ⟨b,hb,he⟩ := hm
  have ha : L a ∈ S := by
    have ht : L a - b ∈ LinearMap.ker dq := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    simpa using S.add_mem (ker ht) hb
  have hm' : n • w ∈ Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K)) := by
    rw [hy]
    exact Submodule.subset_span ⟨_,⟨a,ha,rfl⟩,rfl⟩
  rw [← Int.cast_smul_eq_zsmul ℚ] at hm'
  have hs := (Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K))).smul_mem
    (n : ℚ)⁻¹ hm'
  rwa [inv_smul_smul₀ (by exact_mod_cast hn : (n : ℚ) ≠ 0)] at hs

theorem exact_evaluation_test {D : Type*} (Γ : AddSubgroup A) (L : A →+ V)
    (q : A →+ Y) (onto : Function.Surjective q) (logY : Y →+ (ρ → K))
    (dq : V →ₗ[K] (ρ → K)) (natural : ∀ a, logY (q a) = dq (L a))
    (ker : LinearMap.ker dq ≤ Submodule.span K (L '' (Γ : Set A)))
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (base : (Submodule.span K (L '' (Γ : Set A))).map dq = columnsAt M x)
    (ev : D → TensorProduct ℤ ℚ Y) (df : D → ρ → MvPolynomial σ k)
    (functorial : ∀ f, rationalLift logY (ev f) = fun i => aeval x (df f i))
    (f : D) :
    ev f ∈ Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K)) ↔
      ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
        (fun i => aeval y (df f i)) ∈ columnsAt M y := by
  rw [quotient_log_span Γ L q onto logY dq natural ker, base, functorial]
  exact polynomial_column_test M hx (df f)

end
theorem evaluation_graph_bijOn {B W : Type*} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W] (D : Submodule ℚ (B →ₗ[ℚ] W))
    (P : B) (S : Set W) (G : W → Submodule ℚ (B × W))
    (multiple : ∀ y ∈ S, ∃ a : ℚ, a ≠ 0 ∧ (a • P,a • y) ∈ G y)
    (graph : ∀ y ∈ S, (∀ w, ((0 : B),w) ∈ G y → w = 0) ∧
      ∃ f : D, ∀ b, (b,f.val b) ∈ G y)
    (dense : ∀ f : D, f.val P = 0 → f = 0)
    (test : Set D) (criterion : ∀ f : D, f.val P ∈ Submodule.span ℚ S ↔ f ∈ test) :
    Set.BijOn (fun f : D => f.val P) test (Submodule.span ℚ S : Set W) := by
  let ev : D →ₗ[ℚ] W :=
    { toFun := fun f => f.val P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have image : Submodule.span ℚ S ≤ LinearMap.range ev := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨ker,f,hf⟩ := graph y hy
    obtain ⟨a,ha,hm⟩ := multiple y hy
    have h := (G y).sub_mem (hf (a • P)) hm
    change (a • P - a • P, f.val (a • P) - a • y) ∈ G y at h
    rw [sub_self, map_smul, ← smul_sub] at h
    exact ⟨f,sub_eq_zero.mp ((smul_eq_zero.mp (ker _ h)).resolve_left ha)⟩
  have hi : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr dense
  refine ⟨fun f hf => (criterion f).mpr hf, hi.injOn, ?_⟩
  intro y hy
  obtain ⟨f,hf⟩ := image hy
  exact ⟨f,(criterion f).mp (show ev f ∈ Submodule.span ℚ S from hf.symm ▸ hy),hf⟩

/-- An integral multiple of the inverse isogeny gives a section in the
rational Hom space. Its image in the graph and uniqueness recover the
recognition step for the linearized graph. -/
theorem recognize_from_isogeny_inverse {B W C : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup C] [Module ℚ C]
    (D : Submodule ℚ (B →ₗ[ℚ] W)) (G : Submodule ℚ (B × W))
    (π : C →ₗ[ℚ] B) (r : C →ₗ[ℚ] W) (inv : B →ₗ[ℚ] C)
    (image : ∀ c, (π c, r c) ∈ G)
    (n : ℤ) (hn : n ≠ 0) (right : ∀ b, π (inv b) = n • b)
    (algebraic : r.comp inv ∈ D)
    (f : B →ₗ[ℚ] W) (graph : ∀ b w, (b,w) ∈ G ↔ f b = w) : f ∈ D := by
  have eq : (n : ℚ) • f = r.comp inv := by
    ext b
    have he := (graph _ _).mp (image (inv b))
    rw [right, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at he
    exact he
  rw [← eq] at algebraic
  have h := D.smul_mem (n : ℚ)⁻¹ algebraic
  rwa [inv_smul_smul₀ (by exact_mod_cast hn : (n : ℚ) ≠ 0)] at h

end Q484.Curve



