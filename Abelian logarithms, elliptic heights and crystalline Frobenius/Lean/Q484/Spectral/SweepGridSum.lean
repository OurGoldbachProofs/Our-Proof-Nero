import Q484.Spectral.SweepGrid
import Q484.Spectral.SweepUniformSum

namespace Q484.Spectral
open Real Filter Topology Finset
open scoped Classical
noncomputable section

theorem gridAllowanceOfCells {r R : ℕ} {M A L l u C δ : ℝ}
    {S : Type} [Fintype S] (p : GridProfile r R l u)
    (P : (Fin r → Fin R) → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)]
    (V : (Fin r → Fin R) → Fin (R^3) → Fin 3 → (∀ i, D i) → ℂ)
    (a : (Fin r → Fin R) → ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (scale : ∀ c, a c ∈ Set.Icc (0:ℝ) L)
    (single : ∀ c i j, V c i j ≠ 0 →
      a c * (log ((P c).value D (V c i j)) / log 2) ≤ if j = 0 then M else A)
    (y : ℝ) (transport : y ≤ (∑ c, sweepCellValue p P D V a c / R) +
      (R : ℝ)^(r+2) * (C*δ)) :
    y ≤ gridAllowance r R M A L l u C δ p := by
  letI : NeZero R := ⟨hR.ne'⟩
  have h := sweepCells p P D V a R r M A L (by simp) (by simp) hR hM ha hL scale single
  unfold gridAllowance
  rw [mul_add]
  exact transport.trans (add_le_add h.2.2 le_rfl)

/-- The mesh sites and their alphabets may depend on the grid size. -/
structure GridTensorSum (r R : ℕ) (M A L l u C δ T cost : ℝ) where
  S : Type
  [sites : Fintype S]
  P : OrdinarySystem S
  D : S → Type
  [alphabet : ∀ s, Fintype (D s)]
  V : GridProfile r R l u → (∀ s, D s) → ℂ
  a : ℝ
  scale : a ∈ Set.Icc (0:ℝ) T
  nonzero : ∑ p, V p ≠ 0
  bound : ∀ p, V p ≠ 0 →
    a * (log (P.value D (V p)) / log 2) ≤ gridAllowance r R M A L l u C δ p
  totalCost : cost = a * (log (P.value D (∑ p, V p)) / log 2)

theorem GridTensorSum.total {r R : ℕ} {M A L l u C δ T cost : ℝ}
    (G : GridTensorSum r R M A L l u C δ T cost)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (x : ℝ)
    (hx : ∀ p, gridAllowance r R M A L l u C δ p ≤ x) :
    cost ≤ x + T * (log (Fintype.card (GridProfile r R l u)) / log 2) := by
  let : Nonempty (GridProfile r R l u) := by
    obtain ⟨p,hp⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
    exact ⟨⟨p,hp⟩⟩
  letI := G.sites
  letI := G.alphabet
  rw [G.totalCost]
  exact sweepUniformSum G.P G.D G.V G.a T x G.scale.1 G.scale.2 G.nonzero
    (fun p hp => (G.bound p hp).trans (hx p))

def sweepOfGridSum (r : ℕ) (w M A L l u C δ T : ℝ) (ht : 0 ≤ T)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (flux cost loss : ℕ → ℝ)
    (small : Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0))
    (mesh : ∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * w ≤ flux R + (R : ℝ)^(r+2) * (C*δ))
    (boundary : ∀ᶠ (R : ℕ) in atTop, flux R ≤ cost R + loss R)
    (sums : ∀ᶠ (R : ℕ) in atTop, Nonempty (GridTensorSum r R M A L l u C δ T (cost R))) :
    SweepEstimates w M A L l u C δ := by
  refine sweepOfGrid r w M A L l u C δ T ht hl hu flux cost loss small mesh boundary ?_
  filter_upwards [sums] with R h
  obtain ⟨G⟩ := h
  exact G.total hl hu

end
end Q484.Spectral
