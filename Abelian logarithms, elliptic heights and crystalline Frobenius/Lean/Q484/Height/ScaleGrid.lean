import Q484.Height.CoordinateGrid
import Q484.Main.Near
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial
noncomputable section

variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- From a finite system of small residuals to a marked grid. -/
theorem grid_at_scale
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ)
    (ha : m none = fun i => (a i : ℂ)) (d : Option (Fin N) → ℂ)
    (W : Submodule ℂ (MarkPower I J r))
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W)
    {B : Type} [Fintype B] [DecidableEq B]
    (T : MarkPower I J r →ₗ[ℂ] (B → ℂ)) (E : (B → ℂ) →ₗ[ℂ] MarkPower I J r)
    (A : Matrix B B ℂ) (R ε : ℝ) (l k b : ℕ) (hl : 32 ≤ l) (hlk : l ≤ k) (hk : k ≤ 2*l) (hb : b ≤ l)
    (hW : ∀ x, T x = 0 → x ∈ W) (hTE : ∀ y, T (E y) = A.mulVec y)
    (hE : ∀ y, ‖E y‖ ≤ ‖y‖) (hA : 1 ≤ ‖A.det‖) (hR : 0 ≤ R)
    (hadj : ∀ i j, ‖A.adjugate i j‖ ≤ R)
    (hh : ‖T (pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0))‖ ≤ ε)
    (herr : Fintype.card B * (R * ε) ≤ ((2:ℝ)^(l^5))⁻¹)
    (hφ : ‖Φ‖ ≤ (k:ℝ)^b) (hz : ‖markedSample r U (m none)‖ ≤ (k:ℝ)^b)
    (hmain : 1 ≤ ‖Φ (markedSample r U (m none))‖ / 2 * (k:ℝ)^b)
    (hd : ∀ i, ‖d i‖ ≤ (k:ℝ)^b)
    (hr : ∀ i, ‖aeval (m i) p / aeval (m none) p‖ ≤ (k:ℝ)^b)
    (A₀ V Z L C : ℝ) (hA₀ : 0 ≤ A₀) (hu : ∀ a b, ‖U a b‖ ≤ A₀)
    (hm : ∀ i t, ‖m i t‖ ≤ L) (hv : ∀ i, ‖v i‖ ≤ V) (hZ : ∀ j, ‖z j‖ ≤ Z)
    (hC : 1 ≤ C) (he : ‖e‖ ≤ C) (hin : ‖1/n‖ ≤ C)
    (cu : (‖n‖*(2*A₀*L) + V)/(‖n‖*‖U.det‖) ≤ C)
    (cc : (‖n‖*L + Z + ‖e‖*(2*V*((‖n‖*(2*A₀*L) + V)/(‖n‖*‖U.det‖))))/‖U.det‖ ≤ C)
    (scale : (Fintype.card (Col I J) : ℝ)^(2*r) * (5*C^2)^(2*r) ≤ (k:ℝ)^b)
    (D : TraceData fp W Φ d (fun i => aeval (m i) p)
      (fun i => markedSample r U (m i)) none (((2:ℝ)^(k^4))⁻¹)) :
    Nonempty (MarkedGrid U p fp a r Φ) := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2 := one_le_pow₀ hk1 (n := b)
  have hε := (norm_nonneg _).trans hh
  obtain ⟨hs,hp⟩ := level_accuracy hl hlk hk hb hk2 le_rfl (by positivity) herr
  exact grid_from_coordinate_bounds r fst snd e n U v z hn hU p fp a Φ N m ha d W stable
    T E A R ε ((k:ℝ)^b) _ hW hTE hE hA hR hadj hh hk2 hs hp hφ hz hmain hd hr
    A₀ V Z L C hA₀ hu hm hv hZ hC he hin cu cc scale D

end
end Q484.Height
