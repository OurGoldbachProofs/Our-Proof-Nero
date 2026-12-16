import Q484.Height.OpenReduction

namespace Q484.Height

noncomputable def glReduction (p : ℕ) [Fact p.Prime] :
    (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  Units.map (PadicInt.toZMod.mapMatrix).toMonoidHom

theorem glReduction_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (glReduction p) := by
  intro A
  let B : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    Matrix.of fun i j => ((A.val i j).val : ℤ_[p])
  have hB : PadicInt.toZMod.mapMatrix B = A.val := by
    ext i j
    change PadicInt.toZMod ((A.val i j).val : ℤ_[p]) = A.val i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, RingHom.map_det, hB]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero
  refine ⟨hu.unit, Units.ext ?_⟩
  exact hB

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem glReduction_open_image {Γ : Type*} [Group Γ]
    (ρ : Γ →* (∀ p : Nat.Primes, (Matrix (Fin 2) (Fin 2) ℤ_[p.val])ˣ))
    (ho : IsOpen (Set.range ρ)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite,
      Function.Surjective (fun γ => glReduction p.val (ρ γ p)) :=
  open_image_reduction ρ ho (fun p => glReduction p.val)
    (fun p => glReduction_surjective p.val)

end Q484.Height

