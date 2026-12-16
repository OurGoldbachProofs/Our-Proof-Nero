import Mathlib

namespace Q484.Spectral

open Finset

variable {K V J : Type*} [CommRing K]

/-- Scalar multiple of a local lattice, viewed inside the ambient ring. -/
def localMultiple (m : K) (L : Set K) (x : K) : Prop :=
  ∃ r ∈ L, x = m * r

variable {R : Subring K} {m x y : K}

private theorem localMultiple_sub (hx : localMultiple m (R : Set K) x)
    (hy : localMultiple m (R : Set K) y) : localMultiple m (R : Set K) (x - y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a - b, R.sub_mem ha hb, (mul_sub m a b).symm⟩

private theorem localMultiple_add (hx : localMultiple m (R : Set K) x)
    (hy : localMultiple m (R : Set K) y) : localMultiple m (R : Set K) (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, R.add_mem ha hb, (mul_add m a b).symm⟩

private theorem localMultiple_sum {s : Finset J} {f : J → K}
    (h : ∀ j ∈ s, localMultiple m (R : Set K) (f j)) :
    localMultiple m (R : Set K) (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, R.zero_mem, by simp⟩
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact localMultiple_add (h j (mem_insert_self _ _))
      (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem localMultiple_clear {D : Submodule R K}
    (hx : localMultiple m (D : Set K) x) (hy : ∀ d ∈ D, d * y ∈ R) :
    localMultiple m (R : Set K) (x * y) := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨d * y, hy d hd, mul_assoc _ _ _⟩

/-- Lines 4759–4770, entrywise at a place outside the selected set.
Take m = 2^q and D u j the t-th power of the local denominator ideal. -/
theorem unselected_trace_mem (s : Finset V) (samples : V → Finset J)
    (D : V → J → Submodule R K) (lift T : V → J → K)
    (hmain : localMultiple m (R : Set K) x)
    (hzero : ∀ u ∈ s, ∀ j ∈ samples u, localMultiple m (D u j : Set K) (lift u j))
    (hden : ∀ u ∈ s, ∀ j ∈ samples u, ∀ d ∈ D u j, d * T u j ∈ R) :
    localMultiple m (R : Set K) (x - ∑ u ∈ s, ∑ j ∈ samples u, lift u j * T u j) := by
  apply localMultiple_sub hmain
  exact localMultiple_sum fun u hu => localMultiple_sum fun j hj =>
    localMultiple_clear (hzero u hu j hj) (hden u hu j hj)

/-- Lines 4759–4770, entrywise at a selected place. The residual membership
is supplied by the local norm estimate, including the dyadic case. -/
theorem selected_trace_mem [DecidableEq V] (s : Finset V) (v : V) (hv : v ∈ s)
    (samples : V → Finset J) (D : V → J → Submodule R K)
    (lift T : V → J → K) (ξ A : K) (c : J → K)
    (hres : localMultiple m (R : Set K) (ξ * (A - ∑ j ∈ samples v, c j * T v j)))
    (hcong : ∀ j ∈ samples v, localMultiple m (D v j : Set K) (ξ * c j - lift v j))
    (hzero : ∀ u ∈ s, u ≠ v → ∀ j ∈ samples u, localMultiple m (D u j : Set K) (lift u j))
    (hden : ∀ u ∈ s, ∀ j ∈ samples u, ∀ d ∈ D u j, d * T u j ∈ R) :
    localMultiple m (R : Set K) (ξ * A - ∑ u ∈ s, ∑ j ∈ samples u, lift u j * T u j) := by
  have hcorr : localMultiple m (R : Set K)
      (∑ j ∈ samples v, (ξ * c j - lift v j) * T v j) :=
    localMultiple_sum fun j hj => localMultiple_clear (hcong j hj) (hden v hv j hj)
  have hlocal := localMultiple_add hres hcorr
  simp only [mul_sub, Finset.mul_sum, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    sub_add_sub_cancel] at hlocal
  rw [← Finset.add_sum_erase s (fun u => ∑ j ∈ samples u, lift u j * T u j) hv,
    ← sub_sub]
  exact unselected_trace_mem (s.erase v) samples D lift T hlocal
    (fun u hu => hzero u (mem_erase.mp hu).2 (mem_erase.mp hu).1)
    (fun u hu => hden u (mem_erase.mp hu).2)

end Q484.Spectral
