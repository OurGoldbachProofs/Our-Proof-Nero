import Mathlib

namespace Q484.Curve

/-- The homology multiplicity estimate at an index above the mean.
The quotient algebra has dimension d * t. -/
theorem blocks_large_quotient {g n d a b t : ℕ}
    (ht : 0 < t) (hmax : g * n < a * d)
    (hcol : a * (d * t) ≤ b * n) (hb : b ≤ 2 * g) :
    t = 1 ∧ g < b := by
  rw [← mul_assoc] at hcol
  have h := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hmax ht) hcol
  rw [mul_right_comm g n t] at h
  have hgt : g * t < b := lt_of_mul_lt_mul_right h (Nat.zero_le n)
  have h₁ := Nat.mul_le_mul_left g ht
  have h₂ : t < 2 := by
    by_contra! htwo
    have := Nat.mul_le_mul_left g htwo
    omega
  constructor <;> omega

theorem blocks_equal_case {d e : ℕ} (hd : 0 < d) (hle : d ≤ e)
    (hm : d ∣ e) (hfaith : e ≤ d + d) : e = d ∨ e = 2 * d := by
  obtain ⟨t, rfl⟩ := hm
  have ht : t < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  interval_cases t <;> simp_all
  omega

theorem blocks_proper {ι : Type*} [Fintype ι] (a : ι → ℕ) (m n : ℕ)
    (h : (∑ i, n * min (a i) (m*n)) < ∑ i, n * a i) :
    ∃ i, m*n < a i := by
  by_contra! hall
  have he : ∀ i, min (a i) (m*n) = a i := fun i => min_eq_left (hall i)
  simp_rw [he] at h
  exact lt_irrefl _ h

theorem blocks_above_mean {ι : Type*} (a : ι → ℕ) (c : ι → ι)
    {d g n : ℕ} (hd : 0 < d) (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    {i j : ι} (hij : a i < a j) (hmax : ∀ k, a k ≤ a j) :
    g*n < a j*d := by
  have h := hp i
  rw [add_mul, mul_assoc] at h
  have := Nat.mul_lt_mul_of_pos_right hij hd
  have := Nat.mul_le_mul_right d (hmax (c i))
  omega

/-- An element of one kernel acting as identity modulo the other
gives a simultaneous lift. Distinct maximal ideals supply this separator. -/
theorem blocks_no_separator {M U V : Type*}
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (p : M →ₗ[ℚ] U) (q : M →ₗ[ℚ] V)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    {g : ℕ} (hm : Module.finrank ℚ M = 2*g)
    (hu : g < Module.finrank ℚ U) (hv : g < Module.finrank ℚ V)
    (s : M → M) (hs : ∀ x, p (s x) = 0) (ht : ∀ x, q (s x) = q x) :
    False := by
  have onto : Function.Surjective (p.prod q) := by
    rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := hp u
    obtain ⟨y,hy⟩ := hq v
    refine ⟨x + s (y - x), Prod.ext ?_ ?_⟩
    · change p (x + s (y - x)) = u
      rw [map_add, hs, add_zero, hx]
    · change q (x + s (y - x)) = v
      rw [map_add, ht, map_sub, hy, add_comm, sub_add_cancel]
  have h := LinearMap.finrank_le_finrank_of_surjective onto
  rw [Module.finrank_prod] at h
  omega

/-- Geometric simplicity rules out a rational Hodge projector arising
from a decomposition into two nonzero summands. -/
theorem blocks_no_projection {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [AddCommGroup M] [Module R M] [Module D M] (P : M →ₗ[R] M)
    {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (hp : P x = x) (hq : P y = 0)
    (hgeom : ∃ r : D, ∀ z, P z = r • z) : False := by
  obtain ⟨r,hr⟩ := hgeom
  rw [hr] at hq
  have hz := (smul_eq_zero.mp hq).resolve_right hy
  rw [hr, hz, zero_smul] at hp
  exact hx hp.symm

/-- Clearing torsion in a rational point representation. -/
theorem blocks_saturation {A : Type*} [AddCommGroup A] (G S : AddSubgroup A)
    (hin : G ≤ S) (hdiv : ∀ (b : ℕ) (x : A), 0 < b → b • x ∈ S → x ∈ S)
    (hrep : ∀ x ∈ S, ∃ (b : ℕ) (y : A), 0 < b ∧ y ∈ G ∧
      ∃ t : ℕ, 0 < t ∧ t • (b • x - y) = 0) (x : A) :
    x ∈ S ↔ ∃ b : ℕ, 0 < b ∧ b • x ∈ G := by
  constructor
  · intro hx
    obtain ⟨b,y,hb,hy,t,ht,he⟩ := hrep x hx
    rw [smul_sub, sub_eq_zero] at he
    refine ⟨t*b, Nat.mul_pos ht hb, ?_⟩
    rw [mul_smul, he]
    exact G.nsmul_mem hy t
  · rintro ⟨b,hb,hx⟩
    exact hdiv b x hb (hin hx)

end Q484.Curve

