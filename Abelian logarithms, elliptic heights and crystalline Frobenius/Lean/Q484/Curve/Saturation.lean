import Q484.Curve.Blocks
import Q484.Curve.Integration

namespace Q484.Curve

variable {A W : Type*} [AddCommGroup A] [AddCommGroup W] [Module ℚ W]

/-- Clearing denominators in the rational span before passing through
the torsion kernel of rationalization. -/
theorem clear_point_span (Γ : AddSubgroup A) (ι : A →+ W) {v : W}
    (hv : v ∈ Submodule.span ℚ (ι '' (Γ : Set A))) :
    ∃ b : ℕ, 0 < b ∧ ∃ y ∈ Γ, b • v = ι y := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨1, by decide, y, hy, one_smul _ _⟩
  | zero => exact ⟨1, by decide, 0, Γ.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb,u,hu,he⟩ := hx
    obtain ⟨c,hc,w,hw,hf⟩ := hy
    refine ⟨b*c, Nat.mul_pos hb hc, c • u + b • w,
      Γ.add_mem (Γ.nsmul_mem hu c) (Γ.nsmul_mem hw b), ?_⟩
    rw [smul_add, map_add, map_nsmul, map_nsmul, ← he, ← hf,
      ← mul_smul, ← mul_smul, Nat.mul_comm c b]
  | smul q x _ hx =>
    obtain ⟨b,hb,u,hu,he⟩ := hx
    refine ⟨b*q.den, Nat.mul_pos hb q.den_pos, q.num • u, Γ.zsmul_mem hu _, ?_⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm, ← eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)]
      exact (Rat.num_div_den q).symm
    rw [map_zsmul, ← he, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q.den,
      ← mul_smul, hq, Int.cast_smul_eq_zsmul, smul_comm]

theorem rational_span_division (Γ : AddSubgroup A) (ι : A →+ W)
    (hker : ∀ x, ι x = 0 → ∃ t : ℕ, 0 < t ∧ t • x = 0) {x : A}
    (hx : ι x ∈ Submodule.span ℚ (ι '' (Γ : Set A))) : x ∈ divisionSet Γ := by
  obtain ⟨b,hb,y,hy,he⟩ := clear_point_span Γ ι hx
  obtain ⟨t,ht,htor⟩ := hker (b • x - y) (by rw [map_sub, map_nsmul, he, sub_self])
  rw [smul_sub, sub_eq_zero] at htor
  refine ⟨t*b, Nat.mul_pos ht hb, ?_⟩
  rw [mul_smul, htor]
  exact Γ.nsmul_mem hy t

/-- For a geometrically simple variety the coefficient algebra is a
division ring. Its action on any nonzero preserved quotient is faithful.
The strict column estimate therefore bounds the whole algebra. -/
theorem simple_blocks_bound {d e g n : ℕ} (hd : 0 < d) (hle : d ≤ e)
    (hm : d ∣ e) (hfaith : e ≤ d + d)
    {ι : Type*} (a : ι → ℕ) (c : ι → ι)
    (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    (hcol : ∀ i, a i * e ≤ 2*g*n)
    (hproj : (∀ i, a i * d = g*n) → e = 2*d → False) : e = d := by
  rcases blocks_equal_case hd hle hm hfaith with he | he
  · exact he
  have hu (i : ι) : a i * d ≤ g*n := by
    have h := hcol i
    rw [he, mul_left_comm, mul_assoc 2 g n] at h
    omega
  exfalso
  apply hproj _ he
  intro i
  have h := hp i
  rw [add_mul, mul_assoc] at h
  have := hu i
  have := hu (c i)
  omega

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The two rank inputs come from Mordell--Weil and the coefficient
description in Theorem blocks. The upper bound suffices. -/
theorem saturation_of_block_ranks (Γ : AddSubgroup A) (L : A →+ V) (ι : A →+ W)
    (hker : ∀ x, ι x = 0 → ∃ t : ℕ, 0 < t ∧ t • x = 0)
    [FiniteDimensional ℚ (Submodule.span ℚ (ι '' logPreimage Γ L K))]
    {m d e : ℕ} (he : e = d)
    (hr : Module.finrank ℚ (Submodule.span ℚ (ι '' (Γ : Set A))) = m*d)
    (hu : Module.finrank ℚ (Submodule.span ℚ (ι '' logPreimage Γ L K)) ≤ m*e) :
    logPreimage Γ L K = divisionSet Γ := by
  have hi : Submodule.span ℚ (ι '' (Γ : Set A)) ≤
      Submodule.span ℚ (ι '' logPreimage Γ L K) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro x hx
    exact division_le_log Γ L (K := K) (show x ∈ divisionSet Γ from
      ⟨1, by decide, by simpa using hx⟩)
  have := FiniteDimensional.of_injective _ (Submodule.inclusion_injective hi)
  rw [he, ← hr] at hu
  have heq := Submodule.eq_of_le_of_finrank_eq hi
    (le_antisymm (Submodule.finrank_mono hi) hu)
  refine Set.Subset.antisymm ?_ (division_le_log Γ L)
  intro x hx
  apply rational_span_division Γ ι hker
  rw [heq]
  exact Submodule.subset_span ⟨x,hx,rfl⟩

/-- When the doubled image contains the Hodge projector, every
coefficient-linear map acts by a geometric quasi-endomorphism.
In geometric simplicity the latter form a division ring. -/
theorem no_double_basis {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [AddCommGroup M] [Module R M] [Module D M]
    {J : Type*} (B : Module.Basis J R M) {i j : J} (hij : i ≠ j)
    (hgeom : ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) : False := by
  classical
  let P : M →ₗ[R] M :=
    { toFun := fun x => B.repr x i • B i
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
  apply blocks_no_projection P (B.ne_zero i) (B.ne_zero j) _ _ (hgeom P)
  · change B.repr (B i) i • B i = B i
    simp
  · change B.repr (B j) i • B i = 0
    simp [hij]

theorem saturation_simple_blocks (Γ : AddSubgroup A) (L : A →+ V) (ι : A →+ W)
    (hker : ∀ x, ι x = 0 → ∃ t : ℕ, 0 < t ∧ t • x = 0)
    [FiniteDimensional ℚ (Submodule.span ℚ (ι '' logPreimage Γ L K))]
    {m d e g n : ℕ}
    (hr : Module.finrank ℚ (Submodule.span ℚ (ι '' (Γ : Set A))) = m*d)
    (hu : Module.finrank ℚ (Submodule.span ℚ (ι '' logPreimage Γ L K)) ≤ m*e)
    (hd : 0 < d) (hle : d ≤ e) (hm : d ∣ e) (hfaith : e ≤ d + d)
    {I : Type*} (a : I → ℕ) (c : I → I)
    (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    (hcol : ∀ i, a i * e ≤ 2*g*n)
    {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [AddCommGroup M] [Module R M] [Module D M]
    [FiniteDimensional R M]
    (hsmall : m*d < g) (hsize : e * Module.finrank R M = 2*g)
    (hgeom : (∀ i, a i * d = g*n) → e = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  by_cases hzero : m = 0
  · subst m
    apply saturation_of_block_ranks Γ L ι hker (rfl : d = d) hr
    simpa using hu
  have he : e = d := by
    apply simple_blocks_bound hd hle hm hfaith a c hp hcol
    intro hbal hdouble
    rw [hdouble, mul_assoc] at hsize
    have hs : m < Module.finrank R M := by
      by_contra! h
      have hle' := Nat.mul_le_mul_left d h
      rw [Nat.mul_comm d m] at hle'
      omega
    have htwo : 1 < Module.finrank R M := by omega
    exact no_double_basis (Module.finBasis R M)
      (i := ⟨0, by omega⟩) (j := ⟨1, htwo⟩)
      (by simp) (hgeom hbal hdouble)
  exact saturation_of_block_ranks Γ L ι hker he hr hu

end Q484.Curve
