import Q484.Local.WeightedLetterIdentity
import Q484.Readout.GridInterface

namespace Q484.Signed
open Q484.Local Q484.Readout Q484.Arch MvPolynomial
open scoped Classical

variable {F K V I Y : Type} [Field F] [Field K] {d : ℕ}

theorem mark_inflateJet_map {n : ℕ} (σ : F →+* K) (e : Fin n ↪ Fin d)
    (a : (Fin n → ℕ) → F) (k : Fin d → ℕ) :
    σ (inflateJet e a k) = inflateJet e (fun j => σ (a j)) k := by
  by_cases hk : k ∈ Set.range (inflateIndex e)
  · obtain ⟨j, rfl⟩ := hk
    simp only [inflateJet, (inflateIndex_injective e).extend_apply]
  · simp only [inflateJet, Function.extend_apply' _ _ _ hk, Pi.zero_apply, map_zero]

theorem mark_affineJet_map (σ : F →+* K) (x : F) (i : Fin d) (k : Fin d → ℕ) :
    σ (affineJet x i k) = affineJet (σ x) i k := by
  simp only [affineJet, apply_ite σ, map_zero, map_one]

private theorem mark_power_map (σ : F →+* K) (a : (Fin d → ℕ) → F) (n : ℕ)
    (k : Fin d → ℕ) :
    σ (letterPower a n k) = letterPower (fun j => σ (a j)) n k := by
  induction n generalizing k with
  | zero => simp [letterPower, apply_ite σ]
  | succ n ih => simp only [letterPower, jetConvolution, map_sum, map_mul, ih]

private theorem mark_product_map (σ : F →+* K) (a : V → (Fin d → ℕ) → F) (m : V →₀ ℕ)
    (l : List V) (k : Fin d → ℕ) :
    σ (letterProduct a m l k) = letterProduct (fun i j => σ (a i j)) m l k := by
  induction l generalizing k with
  | nil => simp [letterProduct, apply_ite σ]
  | cons i l ih => simp only [letterProduct, jetConvolution, map_sum, map_mul, mark_power_map, ih]

theorem mark_letterCoeff_map (σ : F →+* K) (q : MvPolynomial V F)
    (a : V → (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    σ (letterCoeff q a k) = letterCoeff (MvPolynomial.map σ q) (fun i j => σ (a i j)) k := by
  simp only [letterCoeff, support_map_of_injective q σ.injective, map_sum, map_mul,
    MvPolynomial.coeff_map, mark_product_map]

variable [DecidableEq I]

theorem mark_letterJet_map (σ : F →+* K) (S : Finset (Fin d → ℕ)) (idx : Y ≃ I × ↥S)
    (p : Equiv.Perm I) (q : MvPolynomial V F) (a : I → V → (Fin d → ℕ) → F)
    (U : Matrix Y Y F) (hu : U = shiftedJet S idx p (fun i => letterCoeff q (a i))) :
    U.map σ = shiftedJet S idx p
      (fun i => letterCoeff (MvPolynomial.map σ q) (fun j k => σ (a i j k))) := by
  rw [hu]
  ext y x
  simp only [shiftedJet, Matrix.map_apply, Matrix.of_apply, apply_ite σ, map_zero,
    mark_letterCoeff_map]

theorem mark_letterJet_reindex (σ : F →+* K) (S : Finset (Fin d → ℕ)) (idx : Y ≃ I × ↥S)
    (π : Equiv.Perm Y) (τ : Equiv.Perm I)
    (hπ : ∀ y, idx (π y) = (τ (idx y).1, (idx y).2))
    (q : MvPolynomial V F) (a : I → V → (Fin d → ℕ) → F)
    (b : I → V → (Fin d → ℕ) → K) (hb : ∀ i j k, σ (a i j k) = b (τ i) j k)
    (U : Matrix Y Y F) (hu : U = shiftedJet S idx 1 (fun i => letterCoeff q (a i))) :
    U.map σ = shiftedJet S (π.trans idx) 1 (fun i => letterCoeff (MvPolynomial.map σ q) (b i)) := by
  rw [mark_letterJet_map σ S idx 1 q a U hu]
  ext y x
  simp [shiftedJet, hπ, hb]

end Q484.Signed
