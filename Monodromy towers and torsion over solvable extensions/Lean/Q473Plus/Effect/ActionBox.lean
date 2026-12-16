import Mathlib

namespace Q473Plus.Effect.ActionBox

/-- Numerators for all basis operators in a successive-minima frame. -/
def entries (r M a : ℕ) : Finset ℤ :=
  let B : ℤ := ↑(a * (r ^ r * M ^ r))
  Finset.Icc (-B) B

def box (k r M a : ℕ) : Finset (Fin k × Fin r × Fin r → ℤ) :=
  Fintype.piFinset fun _ => entries r M a

def tables (k r M : ℕ) : Finset (ℕ × (Fin k × Fin r × Fin r → ℤ)) :=
  (Finset.Icc 1 (r ^ r)).biUnion fun a => (box k r M a).image (fun T => (a, T))

theorem complete {k r M a : ℕ} (ha : 0 < a) (ha' : a ≤ r ^ r)
    (T : Fin k × Fin r × Fin r → ℤ)
    (h : ∀ i, |(T i : ℝ) / a| ≤ (r : ℝ) ^ r * (M : ℝ) ^ r) :
    (a, T) ∈ tables k r M := by
  refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha, ha'⟩,
    Finset.mem_image.mpr ⟨T, ?_, rfl⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := h i
  rw [abs_div, abs_of_pos (by positivity : 0 < (a : ℝ)),
    div_le_iff₀ (by positivity : 0 < (a : ℝ)), mul_comm _ (a : ℝ)] at hi
  have hz : |T i| ≤ (↑(a * (r ^ r * M ^ r)) : ℤ) := by exact_mod_cast hi
  exact Finset.mem_Icc.mpr (abs_le.mp hz)

/-- The short vectors span a stable space at a gap. -/
theorem stable_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : AddSubgroup V) (v : Set V) (A : V →ₗ[ℝ] V)
    (M x y : ℝ) (hM : 0 ≤ M) (gap : M * x < y)
    (short : ∀ u ∈ v, u ∈ L ∧ ‖u‖ ≤ x)
    (next : ∀ u ∈ L, ‖u‖ < y → u ∈ Submodule.span ℝ v)
    (preserves : ∀ u ∈ L, A u ∈ L) (op : ∀ u, ‖A u‖ ≤ M * ‖u‖) :
    Submodule.span ℝ v ≤ (Submodule.span ℝ v).comap A := by
  apply Submodule.span_le.mpr
  intro u hu
  exact next _ (preserves _ (short u hu).1)
    ((op u).trans_lt ((mul_le_mul_of_nonneg_left (short u hu).2 hM).trans_lt gap))

end Q473Plus.Effect.ActionBox
