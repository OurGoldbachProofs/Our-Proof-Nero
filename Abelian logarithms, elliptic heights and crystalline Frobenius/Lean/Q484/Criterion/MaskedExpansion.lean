import Q484.Criterion.PathFactors
import Q484.Criterion.MaskBlocks

namespace Q484.Criterion
open Q484.Spectral MvPolynomial
noncomputable section

variable {T J I H E σ : Type} [Fintype I] [DecidableEq I] [Fintype H]
    (D : T → J → ℕ → Matrix I I σ) (P : T → J → ℕ → Matrix I H σ)
    (Q : T → J → ℕ → Matrix H I σ)
    (R : T → Matrix I E σ) (L : T → Matrix E I σ)
    (x y : J → E) (k : T) (j : J) (s : ℕ)
    (mask : σ → Option Bool) (i₀ i₁ : σ)
    (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)

include h₀ h₁ in
theorem maskedPathSum (z : σ → ℂ) (hz : ∀ i b, mask i = some b → z i = if b then 1 else 0) :
    (∑ p : StationPath s I (I ⊕ H), z (L k (y j) (p.1 0)) * z (R k (p.1 (Fin.last s)) (x j)) *
      ∏ i : Fin s, z (maskLeft (D k j i.rev.val) (P k j i.rev.val) (p.1 i.castSucc) (p.2 i)) *
        z (maskRight (Q k j i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ))) =
    ((L k).map z * gaugeProduct (fun i => (D k j i).map z + (P k j i).map z * (Q k j i).map z)
      s * (R k).map z) (y j) (x j) := by
  have eq : (fun i => (maskLeft (D k j i) (P k j i)).map z *
      (maskRight (Q k j i) i₀ i₁).map z) =
      (fun i => (D k j i).map z + (P k j i).map z * (Q k j i).map z) :=
    funext fun i => maskBlocks _ _ _ mask i₀ i₁ h₀ h₁ z hz
  rw [← eq]
  exact station_path_sum (fun a b i => maskLeft (D a b i) (P a b i))
    (fun a b i => maskRight (Q a b i) i₀ i₁) R L x y k j s z

include h₀ h₁ in
theorem maskedPathMap (f : MvPolynomial (T ⊕ σ) ℤ →+* ℂ)
    (hf : ∀ i b, mask i = some b → f (X (.inr i)) = if b then 1 else 0) :
    f (pathEntry
      (fun k j (p : StationPath s I (I ⊕ H)) => L k (y j) (p.1 0))
      (fun k j p => R k (p.1 (Fin.last s)) (x j))
      (fun k j p (i : Fin s) => maskLeft (D k j i.rev.val) (P k j i.rev.val) (p.1 i.castSucc) (p.2 i))
      (fun k j p i => maskRight (Q k j i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ)) k j) =
    let z : σ → ℂ := fun a => f (X (.inr a))
    ((L k).map z * gaugeProduct (fun i => (D k j i).map z + (P k j i).map z * (Q k j i).map z)
      s * (R k).map z) (y j) (x j) := by
  simp only [pathEntry, map_sum, map_prod, map_mul]
  exact maskedPathSum D P Q R L x y k j s mask i₀ i₁ h₀ h₁ (fun i => f (X (.inr i))) hf

end
end Q484.Criterion
