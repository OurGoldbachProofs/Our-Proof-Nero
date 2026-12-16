import Q484.FourierCut.Polynomial
import Q484.FourierCut.SiteGeometry
namespace Q484.FourierCut
open Matrix UnitAddTorus Q484.Arch
set_option maxHeartbeats 1300000

theorem site_grid_localization {A : Type*} [CommRing A] [Algebra ℂ A]
    {d N L R m H q J p D W : ℕ} {η δ : ℝ}
    (pole : Fin p → Set (Fin d → ℝ)) (hd : 0 < d) (hN : 0 < N)
    (hδ : 0 < δ) (hwidth : (δ + 3 * η) * N ≤ D)
    (hw : D * W ^ 40 ≤ N) (hscale : (2 * d + p) * R ^ 40 ≤ W ^ 40)
    (ht : ∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N))
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (hl : 0 < L) (hR : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (v : Fin d → Fin d → ℂ) (f : (Fin d → ℂ) → ℂ)
    (hr : retainedJets (siteDomain δ pole) η L H q J v f)
    (a : (Fin d → Fin N) → (Fin d → ℕ) → ℂ)
    (hjet : ∀ x ∉ siteBad N D η pole, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      a x k = holoMultiDeriv v k f (fun j => (gridPoint x j : ℂ)) / ∏ i, ((k i).factorial : ℂ))
    (χ : (Fin d → ℤ) → A) (hχ : ∀ u w, χ (u + w) = χ u * χ w)
    (coord : A →ₗ[ℂ] ((↥S × (Fin d → Fin N)) → ℂ))
    (U V : Matrix (↥S × (Fin d → Fin N)) (↥S × (Fin d → Fin N)) ℂ)
    (hinv : U * V = 1)
    (hv : ∀ x, (fun y => V y x) = coord (χ (frequency (fun j : ↥S => j.val) x)))
    (hf : ∀ (c : (Fin d → ℤ) → ℂ) t, swappedGridJet S
      (gridFourier L (fun x u => c u * realPhase (gridPoint x) u)
        (complexSymbol v axisFrequency)) *ᵥ coord t =
        coord ((∑ u ∈ retainedModes d L, c u • χ u) * t)) :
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

  obtain ⟨hbad, hpoint, _⟩ := site_geometry pole hd hN hδ hwidth hw hscale ht
  obtain ⟨g, hcoeff, hs⟩ := hr
  refine character_localization (fun j : ↥S => j.val) Subtype.val_injective
    hl hR hn hm (mFourierCoeff g) hcoeff χ hχ coord (swappedGridJet S a) _
    U V hinv hv (hf _) _ (gridBad_card S _ R hbad) ?_
  intro x hx y
  have hx' : x.2 ∉ siteBad N D η pole :=
    fun h => hx (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
  by_cases he : y.2 = x.2
  · simp only [swappedGridJet, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap,
      gridJet, he, if_true, jetMulMatrix]
    split
    · have hj' : (∑ i, (y.1.val - x.1.val) i) ≤ J :=
        (Finset.sum_le_sum (fun i _ => Nat.sub_le (y.1.val i) (x.1.val i))).trans
          (hj y.1.val y.1.property)
      rw [hjet x.2 hx' _ hj']
      exact hs (gridPoint x.2) (hpoint x.2 hx') _ hj'
    · simp
  · simp [swappedGridJet, gridJet, he]

end Q484.FourierCut
