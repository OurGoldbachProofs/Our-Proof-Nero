import Mathlib

namespace Q473Plus.Lie

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def layer (b : M →ₗ[R] M →ₗ[R] M) (L : Submodule R M) : ℕ → Submodule R M
  | 0 => L
  | n + 1 => Submodule.span R {z | ∃ x ∈ layer b L n, ∃ y ∈ layer b L n, b x y = z}

def loss (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loss s n + loss s n + s + 1

theorem loss_exact (s h : ℕ) : loss s h + (s + 1) = 2 ^ h * (s + 1) := by
  induction h with
  | zero => simp [loss]
  | succ h ih =>
    rw [loss, pow_succ, mul_right_comm (2 ^ h) 2, ← ih]
    omega

variable {b : M →ₗ[R] M →ₗ[R] M} {L : Submodule R M} {p : R} {s h : ℕ}

private theorem next_mem {x y z : M} {a : R}
    (hx : p ^ loss s h • x ∈ layer b L h)
    (hy : p ^ loss s h • y ∈ layer b L h)
    (hz : a • b x y = p ^ (s + 1) • z) :
    p ^ loss s (h + 1) • z ∈ layer b L (h + 1) := by
  have hb : b (p ^ loss s h • x) (p ^ loss s h • y) ∈ layer b L (h + 1) := by
    rw [layer]
    exact Submodule.subset_span ⟨_, hx, _, hy, rfl⟩
  rw [map_smul, map_smul, LinearMap.smul_apply] at hb
  have ha := (layer b L (h + 1)).smul_mem a hb
  rw [smul_comm a, smul_comm a, hz] at ha
  rw [loss, Nat.add_assoc (loss s h + loss s h) s 1, pow_add, pow_add,
    mul_smul, mul_smul]
  exact ha

/-- The triple is already multiplied by p^s. The coefficient d with 2d=p
works also at residue characteristic two when p is the rational prime. -/
theorem triple_mem {e f H : M} {d : R} (hd : d * 2 = p)
    (he : e ∈ L) (hf : f ∈ L) (hH : H ∈ L)
    (ef : b e f = p ^ s • H) (He : b H e = (2 * p ^ s) • e)
    (fH : b f H = (2 * p ^ s) • f) (h : ℕ) :
    p ^ loss s h • e ∈ layer b L h ∧ p ^ loss s h • f ∈ layer b L h ∧
    p ^ loss s h • H ∈ layer b L h := by
  induction h with
  | zero => simpa [loss, layer] using And.intro he (And.intro hf hH)
  | succ h ih =>
    refine ⟨next_mem (a := d) ih.2.2 ih.1 ?_, next_mem (a := d) ih.2.1 ih.2.2 ?_,
      next_mem (a := p) ih.1 ih.2.1 ?_⟩
    · rw [He, ← mul_smul, ← mul_assoc, hd, pow_succ']
    · rw [fH, ← mul_smul, ← mul_assoc, hd, pow_succ']
    · rw [ef, ← mul_smul, pow_succ']

theorem growth_bound [IsDomain R] (hp : p ≠ 0) {e f H : M} {d : R} (hd : d * 2 = p)
    (he : e ∈ L) (hf : f ∈ L) (hH : H ∈ L)
    (ef : b e f = p ^ s • H) (He : b H e = (2 * p ^ s) • e)
    (fH : b f H = (2 * p ^ s) • f) (φ : M →ₗ[R] R)
    (detect : (¬ p ^ (2*s+1) ∣ φ e) ∨ (¬ p ^ (2*s+1) ∣ φ f) ∨
      (¬ p ^ (2*s+1) ∣ φ H))
    {k c t : ℕ} (hs : s ≤ c * (t+1))
    (deep : ∀ x ∈ layer b L h, p ^ k ∣ φ x) :
    k ≤ (2*c+1) * 2^h * (t+1) := by
  have hm := triple_mem hd he hf hH ef He fH h
  have aux : k ≤ loss s h + 2*s := by
    by_contra! hk
    have all : ∀ x : M, p ^ loss s h • x ∈ layer b L h → p ^ (2*s+1) ∣ φ x := by
      intro x hx
      have hw := deep _ hx
      rw [map_smul, smul_eq_mul] at hw
      have hw' := dvd_trans (pow_dvd_pow p (show loss s h + (2*s+1) ≤ k by omega)) hw
      rw [pow_add] at hw'
      obtain ⟨y, hy⟩ := hw'
      rw [mul_assoc] at hy
      exact ⟨y, mul_left_cancel₀ (pow_ne_zero _ hp) hy⟩
    rcases detect with a | a | a
    · exact a (all _ hm.1)
    · exact a (all _ hm.2.1)
    · exact a (all _ hm.2.2)
  have ht := Nat.mul_le_mul_left (2^h) hs
  have hpos : 1 ≤ 2^h := Nat.one_le_pow h 2 (by decide)
  have hs' := Nat.mul_le_mul_right s hpos
  have ht' := Nat.zero_le (2^h * t)
  have eq := loss_exact s h
  nlinarith only [aux, ht, hs', ht', eq]

end Q473Plus.Lie
