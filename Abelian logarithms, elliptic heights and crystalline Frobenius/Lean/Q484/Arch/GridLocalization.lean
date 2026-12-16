import Q484.Arch.GridJet
import Q484.Arch.CharacterLocalization

namespace Q484.Arch

open Matrix

noncomputable def swappedGridJet {d N : ℕ} (S : Finset (Fin d → ℕ))
    (a : (Fin d → Fin N) → (Fin d → ℕ) → ℂ) :
    Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ :=
  Matrix.of fun y x => gridJet S a y.swap x.swap

/-- L870–879. Original grid, arbitrary omitted jets, actual Fourier
expansion on the interior and a common character basis. The norm
bounds of the two parts do not use the cutoff L. -/
theorem grid_localization {A : Type*} [CommRing A] [Algebra ℂ A]
    {d N L R m H q J B : ℕ} {K C : ℝ}
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (c : (Fin d → ℤ) → ℂ) (hcoeff : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H)
    (phase : (Fin d → Fin N) → (Fin d → ℤ) → ℂ)
    (hphase : ∀ x u, ‖phase x u‖ = 1)
    (z : (Fin d → ℤ) → Fin d → ℂ) (hz : ∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ))
    (hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (a : (Fin d → Fin N) → (Fin d → ℕ) → ℂ) (bad : Finset (Fin d → Fin N))
    (hbad : bad.card * R ^ 40 ≤ Fintype.card (Fin d → Fin N))
    (hs : ∀ x ∉ bad, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      HasSum (fun u => c u * phase x u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)) (a x k))
    (χ : (Fin d → ℤ) → A) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (coord : A →ₗ[ℂ] ((↥S × (Fin d → Fin N)) → ℂ))
    (U V : Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ)
    (hinv : U * V = 1)
    (hv : ∀ x, (fun y => V y x) = coord (χ (frequency (fun j : ↥S => j.val) x)))
    (hf : ∀ t, swappedGridJet S (gridFourier L (fun x u => c u * phase x u) z) *ᵥ
      coord t = coord ((∑ u ∈ retainedModes d L, c u • χ u) * t)) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S × (Fin d → Fin N))
    let n := Fintype.card (↥S × (Fin d → Fin N))
    let G := swappedGridJet S a
    ∃ E D P : Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ,
      U * (G - E) * V = D + P ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → D x y = 0) ∧
      P.rank * R ^ 40 ≤ (2 * d + 1) * n ∧
      ‖T E‖ ≤ n * (1 / 2 : ℝ) ^ q ∧
      ‖T D‖ ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H ∧
      ‖T P‖ ≤ ‖T U‖ * (‖T G‖ + n * (1 / 2 : ℝ) ^ q) * ‖T V‖ +
        (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  refine character_localization (fun j : ↥S => j.val) Subtype.val_injective
    hl hr hn hm c hcoeff χ hχ coord (swappedGridJet S a) _ U V hinv hv hf
    _ (gridBad_card S bad R hbad) ?_
  intro x hx y
  have hx' : x.2 ∉ bad := fun h => hx (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
  exact gridJet_error hl ha hc cut cost hb hd S hj (fun x u => c u * phase x u)
    z hz (fun x u hu => by simpa [norm_mul, hphase] using hdec u hu)
    a bad hs x.swap hx' y.swap

end Q484.Arch
