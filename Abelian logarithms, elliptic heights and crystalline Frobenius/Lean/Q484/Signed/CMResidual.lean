import Q484.Signed.CMSigmaImages
import Q484.Height.ResidualGrid

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Readout Q484.Criterion Q484.Main MvPolynomial

def CMResiduals {I J K : Type} [Field K] [CharZero K]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (x : MarkIndex I J → K) : Prop :=
  ∀ p : MvPolynomial (MarkIndex I J) ℚ, p ≠ 0 → aeval x p = 0 →
      ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) p ≠ 0 →
      ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
        (∀ y, continuousRationalFunctional ℂ c (markedSample r U y) =
          U.det ^ r * aeval y p) →
        ∃ b : ℕ, ∀ L : ℕ, ∃ l ≥ L,
          Nonempty (MarkedResidual fst snd e n U v z p (aeval x p) a r
            (continuousRationalFunctional ℂ c) b l)

theorem cm_grids_of_residuals {I J K : Type} [Field K] [CharZero K]
    [Finite I] [Finite J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (x : MarkIndex I J → K)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (available : CMResiduals fst snd e n U v z x) : HasMarkedGrids U x := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun i : Fin 2 × Fin 2 => ‖U i.1 i.2‖)).bddAbove
  obtain ⟨V,hV⟩ := (Set.finite_range (fun i => ‖v i‖)).bddAbove
  obtain ⟨Z,hZ⟩ := (Set.finite_range (fun j => ‖z j‖)).bddAbove
  exact grids_of_residuals fst snd e n U v z x hn hU (max 0 A) V Z (le_max_left _ _)
    (fun a b => le_trans (hA ⟨(a,b),rfl⟩) (le_max_right _ _))
    (fun i => hV ⟨i,rfl⟩) (fun j => hZ ⟨j,rfl⟩) available

theorem cm_sigma_residuals {I F L : Type} {ι G : I → Type}
    [∀ i, AddCommGroup (G i)] [Field F] [Field L] [Algebra F L]
    [CharZero F] [CharZero L] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F L]
    [Fintype (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    (log : L → L) (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    (D S R d s e q : ∀ i, G i → L) (l μ : I → F) (n : I → ℕ)
    (v : ∀ i, ι i → G i) (H : ∀ i, Sym2 (ι i) → L)
    (J : Sym2 (Σ i, ι i) → L)
    (hH : ∀ i j k, H i s(j,k) =
      heightPolar (fun w => 2 * log (d i w / s i w)) (v i j) (v i k))
    (hJ : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) =
      heightPolar (fun w => 2 * log (D i w / S i w)) (v i j) (v i k))
    (hq : ∀ i j k, q i (v i j + v i k) = q i (v i j) + q i (v i k))
    (data : ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      D i w ≠ 0 ∧ S i w ≠ 0 ∧ R i w ≠ 0 ∧ d i w ≠ 0 ∧ s i w ≠ 0 ∧ e i w ≠ 0 ∧
      D i w ^ 2 = R i w * d i w ^ (2 * n i) ∧
      S i w ^ 2 = R i w * s i w ^ (2 * n i) * e i w ∧
      log (e i w) = -algebraMap F L (l i) * algebraMap F L (μ i) * q i w ^ 2)
    (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (Q t : (Σ i, ι i) → L) (g : Sym2 (Σ i, ι i) → L)
    (hQ : ∀ i j, Q ⟨i,j⟩ = algebraMap F L (l i) * q i (v i j))
    (a b : Sym2 (Σ i, ι i) → (Σ i, ι i)) (c : F)
    (formula : ∀ z, J z = g z - t (a z) * Q (b z) -
      algebraMap F L c * Q (a z) * Q (b z))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    [Finite (Σ i, ι i)] [Finite (Sym2 (Σ i, ι i))]
    (E m : ℂ) (complexLog : (Σ i, ι i) → ℂ × ℂ) (central : Sym2 (Σ i, ι i) → ℂ)
    (hm₀ : m ≠ 0) (hU : U.det ≠ 0)
    (available : CMResiduals a b E m U complexLog central (packMarks Q t g)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1 ∘ v z.1) (H z.1) z.2) := by
  have hh := cm_sigma_grid_entries log hm D S R d s e q l μ n v H J hH hJ hq data
  exact cm_images_of_grids l (fun i => (n i : F)) μ hl
    (fun i => Nat.cast_ne_zero.mpr (hn i)) (fun i => q i ∘ v i) H Q t g J hQ hh
    a b c formula U (cm_grids_of_residuals a b E m U complexLog central _ hm₀ hU available)

end Q484.Signed

