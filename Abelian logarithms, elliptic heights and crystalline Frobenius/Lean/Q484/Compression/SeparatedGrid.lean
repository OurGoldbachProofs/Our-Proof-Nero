import Q484.Compression.DistinctTiles
import Q484.Compression.PerturbDirection
import Q484.Compression.BoundedGrid
import Q484.Compression.GridLabels
import Q484.Compression.BoundedRectangle

noncomputable section
namespace Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

def gridFrequencySet (N d : ℕ) (q : ι → ℕ) (a : ι) : Finset (ι → ℤ) :=
  Finset.univ.image (distinctFrequency (r := tileRows d (∏ i, q i)) N q a)

theorem gridFrequencySet_card (N d : ℕ) (q : ι → ℕ) (a : ι) :
    (gridFrequencySet N d q a).card =
      tileRows d (∏ i, q i) * ∏ i, (N * q i) := by
  rw [gridFrequencySet, Finset.card_image_of_injective _
    (distinctFrequency_injective N q a), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  simp [faceBox, Fintype.card_pi]

include hq hsize hm in
set_option maxHeartbeats 1800000 in
theorem separated_grid
    (a : ι) (u : (ι → ℤ) →+ ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (η : ℝ) (hη : 0 < η) :
    let s := gridFrequencySet N d q a
    let err := fun x : ι → ℤ => (s.card : ℝ)^2 * η *
      (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖
    ∃ z : (ι → ℤ) →+ ℂ, (∀ x, ‖z x - u x‖ ≤ err x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → η / 3 ≤ ‖z x - z y‖) ∧
    ∀ R : ℝ, 1 ≤ R → (∀ x ∈ s, ‖u x‖ + err x ≤ R) →
    let Y := Fin (tileRows d (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ
    ∃ i : Matrix Y (H × Fin m) ℂ, ∃ p : Matrix (H × Fin m) Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ Fintype.card (AddChar H ℂ × Fin m) *
        (1 * (((R+1)^(m-1) * ((η / 3)^(m-1))⁻¹) * (m.factorial : ℝ)))) ∧
      (∀ x y, ‖p x y‖ ≤ Fintype.card (AddChar H ℂ × Fin m) * (R ^ m * 1)) ∧
      ∀ (δ : ι → ℤ) (c : ℂ),
      (i * truncatedProductMatrix (m := m)
        (fun t k => c * gridLabel H δ t * z δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun y : Y => c * y.2 (-(signedFaceShift (fun i => N * q i) δ)))).rank ≤
        (paddedExceptions (fun i => N * q i) δ (tileRows d (∏ i, q i))).card := by
  intro s err
  have hs : ∀ x ∈ s, ∀ i, |x i| ≤ (M : ℤ) := by
    intro x hx i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hh := (distinctFrequency_bound N q a j i).le.trans (hw i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  obtain ⟨z, sep, he⟩ := perturb_direction s u M hη hs
  refine ⟨z, he, sep, ?_⟩
  intro R hR hu
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let f := fun y => distinctFrequency N q a (e y).val
  have hf (y) : f y ∈ s := Finset.mem_image.mpr ⟨(e y).val, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective f :=
    (distinctFrequency_injective N q a).comp (Subtype.val_injective.comp e.injective)
  refine bounded_grid H q hq hsize hm (distinctTileBase q a) z R (η / 3) hR
    (by positivity) ?_ ?_
  · intro φ k
    let x := f (φ,k)
    change ‖z x‖ ≤ R
    calc
      ‖z x‖ ≤ ‖u x‖ + ‖z x - u x‖ := by
        simpa only [sub_add_cancel] using
          (norm_add_le (z x - u x) (u x)).trans_eq (add_comm _ _)
      _ ≤ R := (add_le_add (le_refl _) (he x)).trans (hu x (hf _))
  · intro φ i j hij
    exact sep _ (hf (φ,j)) _ (hf (φ,i)) (fun h => hij (congrArg Prod.snd (inj h)).symm)

end Q484.Compression
