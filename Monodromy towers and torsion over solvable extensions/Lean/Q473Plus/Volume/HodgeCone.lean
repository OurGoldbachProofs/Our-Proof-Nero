import Q473Plus.Volume.LogCoordinates
import Q473Plus.Volume.FixedCone

namespace Q473Plus.Volume
open scoped Classical

variable {ι G S : Type} [Fintype ι] [DecidableEq ι] [Group G] [CommRing S]

noncomputable def matrixEntry (p : ι × ι) : Matrix ι ι ℚ →ₗ[ℚ] ℚ where
  toFun A := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixEntry_separates (A : Matrix ι ι ℚ)
    (h : ∀ p, matrixEntry p A = 0) : A = 0 := by
  ext i j
  exact h (i, j)

/-- Construct the finite-center test from quasi-unipotent matrices.
The truncation includes all nonzero terms of the logarithm. -/
noncomputable def FixedCone.ofMatrices {r d m : ℕ} {residual : S}
    (w : Fin r → Fin d → ℕ) (a : Fin d) (nw : ∃ i, 0 < w i a)
    (ρ : G →* Matrix ι ι ℚ) (faithful : Function.Injective ρ)
    (T : Fin r → G) (b N : Fin r → ℕ) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, (ρ (T i ^ b i) - 1) ^ (N i + 2) = 0)
    (sign : ∀ p : ι × ι,
      (∀ i, 0 ≤ rayLog ρ (T i) (b i) (N i) p.1 p.2) ∨
      (∀ i, rayLog ρ (T i) (b i) (N i) p.1 p.2 ≤ 0))
    (zero : (∑ i, (w i a : ℚ) • rayLog ρ (T i) (b i) (N i)) = 0)
    (z : Fin d → S) (u : Fin r → S) (coefficient : S)
    (frame : residual =
      (∏ i ∈ Finset.univ.filter (fun i => IsOfFinOrder (T i)),
        Cartier.toricCoordinates w z u i ^ m) * coefficient) :
    FixedCone S (z a) m residual := by
  have power := uniform_ray_log_zero ρ faithful T b N hb
    (fun i => ⟨N i + 2, hu i⟩) matrixEntry matrixEntry_separates
  exact {
    r := r
    d := d
    w := w
    a := a
    nonzero := nw
    V := Matrix ι ι ℚ
    κ := ι × ι
    v := fun i => rayLog ρ (T i) (b i) (N i)
    forms := matrixEntry
    sign := sign
    zero := fun p => by rw [zero, map_zero]
    G := G
    T := T
    b := power.choose
    hb := power.choose_spec.1
    log_zero := power.choose_spec.2
    z := z
    parameter := rfl
    u := u
    coefficient := coefficient
    local_frame := frame }

end Q473Plus.Volume
