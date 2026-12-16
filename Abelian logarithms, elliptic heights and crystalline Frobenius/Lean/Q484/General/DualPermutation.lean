import Q484.Compression.CharacterCount
import Mathlib.NumberTheory.NumberField.Basic

namespace Q484.General

variable {G K : Type} [CommGroup G] [Field K]

theorem dual_permutation [Finite G] [NumberField K]
    (χ : G → G →* Kˣ) (hχ : Function.Injective χ) (e : G ≃* G) :
    ∃ d : Equiv.Perm G, ∀ i, χ (d i) = (χ i).comp e.toMonoidHom := by
  classical
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let liftChar := fun c : G →* Kˣ => (Units.map φ.toRingHom.toMonoidHom).comp c
  have hi : Function.Injective liftChar := by
    intro a b hab
    apply MonoidHom.ext
    intro x
    apply Units.ext
    apply φ.injective
    exact congrArg (fun c : G →* ℂˣ => (c x : ℂ)) hab
  have hc := Compression.complexCharacter_card G
  letI : Finite (G →* ℂˣ) := (Nat.card_pos_iff.mp (hc.symm ▸ Nat.card_pos (α := G) :
    0 < Nat.card (G →* ℂˣ))).2
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (G →* ℂˣ)
  have bij : Function.Bijective (liftChar ∘ χ) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi.comp hχ, ?_⟩
    simpa only [Nat.card_eq_fintype_card] using hc.symm
  choose d hd using fun i => bij.2 (liftChar ((χ i).comp e.toMonoidHom))
  have he (i) : χ (d i) = (χ i).comp e.toMonoidHom := hi (hd i)
  have inj : Function.Injective d := by
    intro i j hij
    apply hχ
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    have h := (he i).symm.trans ((congrArg χ hij).trans (he j))
    exact DFunLike.congr_fun h y
  exact ⟨Equiv.ofBijective d (Finite.injective_iff_bijective.mp inj), he⟩

theorem dual_permutation_inverse (χ : G → G →* Kˣ) (hχ : Function.Injective χ)
    (e : G ≃* G) (d π : Equiv.Perm G)
    (hd : ∀ i, χ (d i) = (χ i).comp e.toMonoidHom)
    (hp : ∀ i x, χ (π i) (e x) = χ i x) :
    π = d.symm := by
  apply Equiv.ext
  intro i
  apply d.injective
  rw [d.apply_symm_apply]
  apply hχ
  rw [hd]
  exact MonoidHom.ext (hp i)

end Q484.General
