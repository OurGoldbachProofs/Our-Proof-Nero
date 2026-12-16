import Q484.Curve.BlockConclusion
import Q484.Rank.Tensor

namespace Q484.Curve
open Module

theorem tensor_torsion {A : Type*} [AddCommGroup A] (x : A)
    (h : Rank.rationalTensor A x = 0) : ∃ t : ℕ, 0 < t ∧ t • x = 0 := by
  obtain ⟨z,hz,he⟩ := (Rank.rationalTensor_eq_zero_iff x).mp h
  cases z with
  | ofNat t =>
    refine ⟨t, Nat.pos_of_ne_zero ?_, by simpa using he⟩
    rintro rfl
    exact hz rfl
  | negSucc t =>
    change (-(↑(t+1 : ℕ) : ℤ)) • x = 0 at he
    rw [neg_smul, neg_eq_zero] at he
    refine ⟨t+1, Nat.succ_pos _, ?_⟩
    generalize t + 1 = b at he ⊢
    simpa using he

/-- A homology basis projected to a tangent block gives n rows per vector.
All first rows lie in their span by equivariance, hence their complex span
has dimension at most n times the homology rank. -/
theorem projected_row_bound {R M : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] {n a r : ℕ} (B : Basis (Fin r) R M)
    (p : M →+ (Fin n → Fin a → ℂ)) (j : Fin n)
    (act : ∀ (u : R) (x : M), ∃ c : Fin n → ℂ, p (u • x) j = ∑ k, c k • p x k)
    (full : Submodule.span ℂ (Set.range fun x => p x j) = ⊤) :
    a ≤ n*r := by
  let rows : Fin n × Fin r → Fin a → ℂ := fun s => p (B s.2) s.1
  let T := Submodule.span ℂ (Set.range rows)
  have ht : Submodule.span ℂ (Set.range fun x => p x j) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change p x j ∈ T
    rw [← B.sum_repr x, map_sum, Finset.sum_apply]
    apply T.sum_mem
    intro i _
    obtain ⟨c,hc⟩ := act (B.repr x i) (B i)
    rw [hc]
    apply T.sum_mem
    intro k _
    exact T.smul_mem _ (Submodule.subset_span ⟨(k,i),rfl⟩)
  have he : T = ⊤ := top_unique (full ▸ ht)
  have h : finrank ℂ T ≤ n*r := by
    unfold T
    rw [← Fintype.range_linearCombination ℂ rows]
    simpa using LinearMap.finrank_range_le (Fintype.linearCombination ℂ rows)
  rw [he] at h
  simpa using h

theorem saturation_by_homology
    {A K V : Type*} [AddCommGroup A] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (Γ : AddSubgroup A) (L : A →+ V)
    {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [Algebra ℚ R] [FiniteDimensional ℚ R]
    [AddCommGroup M] [Module R M] [Module D M] [FiniteDimensional R M]
    [Module ℚ M] [IsScalarTower ℚ R M] [FiniteDimensional ℚ M]
    {m d g n : ℕ}
    (hr : finrank ℚ (Submodule.span ℚ (Rank.rationalTensor A '' (Γ : Set A))) = m*d)
    (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (hrep : ∀ x ∈ logPreimage Γ L K, ∃ b : ℕ, 0 < b ∧
      ∃ u : Fin m → R, ∑ i, f i (u i) = Rank.rationalTensor A (b • x))
    (hd : 0 < d) (hm : d ∣ finrank ℚ R)
    (hsmall : m*d < g) (hsize : finrank ℚ M = 2*g)
    {I : Type*} [Nonempty I] (a : I → ℕ) (c : I → I)
    (hn : 0 < n) (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    (p : ∀ i, M →+ (Fin n → Fin (a i) → ℂ))
    (act : ∀ i (u : R) (x : M) (j : Fin n), ∃ w : Fin n → ℂ,
      p i (u • x) j = ∑ k, w k • p i x k)
    (full : ∀ i (j : Fin n), Submodule.span ℂ (Set.range fun x => p i x j) = ⊤)
    (hgeom : (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  let ev : (Fin m → R) →ₗ[ℚ] TensorProduct ℤ ℚ A :=
    { toFun := fun x => ∑ i, f i (x i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have cover : ∀ x ∈ logPreimage Γ L K, ∃ u, ev u = Rank.rationalTensor A x := by
    intro x hx
    obtain ⟨b,hb,u,hu⟩ := hrep x hx
    change ev u = _ at hu
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hu
    exact ⟨(b : ℚ)⁻¹ • u, by rw [map_smul, hu, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hb.ne')]⟩
  have bound (i : I) : a i ≤ n * finrank R M :=
    projected_row_bound (Module.finBasis R M) (p i) ⟨0,hn⟩
      (fun u x => act i u x _) (full i _)
  let col (i : I) : (Fin (a i) → ℂ) →ₗ[ℂ] (Fin (n * finrank R M) → ℂ) :=
    { toFun := fun x j => if h : j.val < a i then x ⟨j.val,h⟩ else 0
      map_add' := by intros; funext j; simp only [Pi.add_apply]; split <;> simp
      map_smul' := by intros; funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  have hinj (i : I) : Function.Injective (col i) := by
    intro x y h
    funext j
    have hh := congrFun h (Fin.castLE (bound i) j)
    simpa [col,j.isLt] using hh
  exact saturation_from_columns Γ L _ tensor_torsion hr ev cover hd hm hsmall hsize
    a c hn hp col hinj hgeom

end Q484.Curve
