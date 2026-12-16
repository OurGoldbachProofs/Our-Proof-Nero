import Mathlib

namespace Q484.Height

variable {I A : Type*} {ℓ : ℕ} [Fact ℓ.Prime]

/-- A subgroup of a mod-ℓ Kummer layer whose index is prime to ℓ
contains every translation. No finiteness of the coordinate set is needed. -/
theorem kummer_layer_eq_top (H : AddSubgroup (I → ZMod ℓ × ZMod ℓ))
    (h : ¬ ℓ ∣ H.index) : H = ⊤ := by
  have hn : (H.index : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
  apply top_unique
  intro x _
  have hx := H.nsmul_index_mem ((H.index : ZMod ℓ)⁻¹ • x)
  rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), smul_smul, mul_inv_cancel₀ hn, one_smul] at hx
  exact hx

variable [AddCommGroup A]

/-- Projection of a finite-index adelic Kummer image. The exceptional
primes divide the actual index. -/
theorem kummer_projection_surjective (H : AddSubgroup A)
    (π : A →+ (I → ZMod ℓ × ZMod ℓ)) (hπ : Function.Surjective π)
    (h : ¬ ℓ ∣ H.index) :
    Function.Surjective (fun x : H => π x.val) := by
  have he := kummer_layer_eq_top (H.map π)
    (fun hd => h (dvd_trans hd (H.index_map_dvd hπ)))
  intro x
  have hx : x ∈ H.map π := by rw [he]; trivial
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, rfl⟩

/-- A uniform positive index bound gives surjectivity at every larger prime. -/
theorem kummer_projection_of_bound (H : AddSubgroup A)
    (π : A →+ (I → ZMod ℓ × ZMod ℓ)) (hπ : Function.Surjective π)
    {b : ℕ} (hpos : 0 < H.index) (hbound : H.index ≤ b) (hl : b < ℓ) :
    Function.Surjective (fun x : H => π x.val) :=
  kummer_projection_surjective H π hπ
    (fun hd => (not_le_of_gt (lt_of_le_of_lt hbound hl)) (Nat.le_of_dvd hpos hd))

/-- Direct form for the image of a Kummer homomorphism on the torsion kernel. -/
theorem kummer_range_surjective (f : A →+ (I → ZMod ℓ × ZMod ℓ))
    (h : Nat.Coprime ℓ f.range.index) : Function.Surjective f := by
  have he := kummer_layer_eq_top f.range
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mp h)
  intro x
  change x ∈ f.range
  rw [he]
  trivial

/-- Transfer the bounded index conclusion to a projected division cocycle.
The adelic image can be realized by a subgroup of the acting group. -/
theorem kummer_cocycle_of_bound {Γ : Type*} (H : AddSubgroup A)
    (π : A →+ (I → ZMod ℓ × ZMod ℓ)) (hπ : Function.Surjective π)
    {b : ℕ} (hpos : 0 < H.index) (hbound : H.index ≤ b) (hl : b < ℓ)
    (d : Γ → I → ZMod ℓ × ZMod ℓ)
    (realize : ∀ a : H, ∃ g : Γ, d g = π a.val) :
    Function.Surjective d := by
  intro x
  obtain ⟨a, ha⟩ := kummer_projection_of_bound H π hπ hpos hbound hl x
  obtain ⟨g, hg⟩ := realize a
  exact ⟨g, hg.trans ha⟩

end Q484.Height
