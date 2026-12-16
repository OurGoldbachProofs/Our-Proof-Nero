import Q473Plus.Effect.ActionBox
import Q473Plus.Effect.FiniteReduction
import Q473Plus.Effect.MinimaBox

namespace Q473Plus.Effect.SmallGap

open Overlattices FiniteReduction

/-- In a successive-minima basis the matrices can be rational. Enumerate
all intermediate lattices before testing the action on the lifted lattice. -/
def trivial (a r : ℕ) : Empty → (Fin r → ZMod a) → (Fin r → ZMod a) :=
  fun i => nomatch i

def models (k r M : ℕ) : Finset
    (Σ b : ℕ, (Fin k × Fin r × Fin r → ℤ) × Finset (Fin r → ZMod (b + 1))) :=
  (Finset.range (r ^ r)).sigma fun b =>
    (ActionBox.box k r M (b + 1)) ×ˢ (candidates (trivial (b + 1) r))

theorem complete {k r M b : ℕ} (ha : b + 1 ≤ r ^ r)
    (T : Fin k × Fin r × Fin r → ℤ)
    (h : ∀ i, |(T i : ℝ) / (↑(b + 1 : ℕ) : ℝ)| ≤ (r : ℝ) ^ r * (M : ℝ) ^ r)
    (L : AddSubgroup (Fin r → ℤ)) (contains : ∀ z, (b + 1) • z ∈ L) :
    ∃ t, ∃ ht : t ∈ candidates (trivial (b + 1) r),
      (⟨b, T, t⟩ ∈ models k r M) ∧
      (subgroup _ t ht).comap (reduce (b + 1) (AddEquiv.refl _)) = L := by
  have hbox : T ∈ ActionBox.box k r M (b + 1) := by
    obtain ⟨a, _, hmem⟩ := Finset.mem_biUnion.mp (ActionBox.complete (Nat.succ_pos b) ha T h)
    obtain ⟨U, hU, he⟩ := Finset.mem_image.mp hmem
    cases he
    exact hU
  obtain ⟨t, ht, hL⟩ := Overlattices.complete
    (reduce (b + 1) (AddEquiv.refl (Fin r → ℤ)))
    (fun _ : Empty => id) (trivial (b + 1) r) (by intro i; cases i) L
    (by
      intro z hz
      obtain ⟨w, rfl⟩ := kernel (b + 1) (AddEquiv.refl _) z hz
      exact contains w)
    (by intro i; cases i)
  exact ⟨t, ht, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ha,
    Finset.mem_product.mpr ⟨hbox, ht⟩⟩, hL⟩

theorem from_minima {k r M b : ℕ} (μ : ℕ → ℝ) (hM : 1 ≤ M)
    (positive : ∀ i < r, 0 < μ i) (mono : Monotone μ)
    (small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i)
    (T : Fin k × Fin r × Fin r → ℤ)
    (volume product : ℝ) (hv : 0 < volume)
    (minkowski : product ≤ (r : ℝ) ^ r * volume)
    (index : (↑(b + 1 : ℕ) : ℝ) * volume ≤ product)
    (cramer : ∀ i, |(T i : ℝ) / (↑(b + 1 : ℕ) : ℝ)| * (volume * μ i.2.1.val) ≤
      (M : ℝ) * μ i.2.2.val * product)
    (L : AddSubgroup (Fin r → ℤ)) (contains : ∀ z, (b + 1) • z ∈ L) :
    ∃ t, ∃ ht : t ∈ candidates (trivial (b + 1) r),
      (⟨b, T, t⟩ ∈ models k r M) ∧
      (subgroup _ t ht).comap (reduce (b + 1) (AddEquiv.refl _)) = L := by
  have ha : b + 1 ≤ r ^ r := by
    exact_mod_cast le_of_mul_le_mul_right (index.trans minkowski) hv
  exact complete ha T (fun i => MinimaBox.coefficient μ hM positive mono small
    i.2.1.isLt i.2.2.isLt volume product _ hv minkowski (cramer i)) L contains

end Q473Plus.Effect.SmallGap
