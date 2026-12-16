import Q484.Compression.SeparatedGrid

namespace Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

theorem grid_separation (a : ι) (z : (ι → ℤ) →+ ℂ) (ε : ℝ) (hε : 0 < ε)
    (sep : ∀ x ∈ gridFrequencySet N d q a, ∀ y ∈ gridFrequencySet N d q a,
        x ≠ y → ε ≤ ‖z x - z y‖) (φ : AddChar H ℂ) :
    Function.Injective (fun k : Fin m =>
      z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)) := by
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let f := fun y => distinctFrequency N q a (e y).val
  have hf (y) : f y ∈ gridFrequencySet N d q a :=
    Finset.mem_image.mpr ⟨(e y).val, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective f :=
    (distinctFrequency_injective N q a).comp (Subtype.val_injective.comp e.injective)
  intro k l he
  change z (f (φ,k)) = z (f (φ,l)) at he
  by_contra h
  have hx := sep _ (hf (φ,k)) _ (hf (φ,l)) (fun heq => h (congrArg Prod.snd (inj heq)))
  rw [he, sub_self, norm_zero] at hx
  exact (not_lt_of_ge hx) hε

end Q484.Compression
