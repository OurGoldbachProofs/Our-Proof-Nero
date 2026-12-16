import Q484.Signed.KummerDualBase

namespace Q484.Signed

variable {R J S B H : Type*} [CommRing R] [AddCommGroup J] [Module R J]
  [AddCommGroup S] [AddCommGroup B] [AddCommGroup H]
  [Module R (KummerChar B)] [Module R (KummerChar S)]

theorem selmer_local_cyclic (inc : S →+ B) (loc : B →+ H)
    (hi : Function.Injective inc) (hex : Function.Exact inc loc)
    (k : KummerChar B →ₗ[R] KummerChar S)
    (hk : ∀ χ, k χ = kummerPull inc χ)
    (tate : J →+ KummerChar H) (perfect : Function.Surjective tate)
    (col : J →ₗ[R] R) (surj : Function.Surjective col)
    (ann : ∀ j, col j = 0 → ∀ b, tate j (loc b) = 0)
    (lin : ∀ (r : R) (j : J), kummerPull loc (tate (r • j)) = r • kummerPull loc (tate j)) :
    ∃ f : R →ₗ[R] LinearMap.ker k, Function.Surjective f := by
  have ex : Function.Exact inc loc.rangeRestrict := by
    intro b
    rw [← hex b]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  have hsur : Function.Surjective loc.rangeRestrict := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  have dual := (kummerDualExact inc loc.rangeRestrict hi ex hsur).2.1
  obtain ⟨z, hz⟩ := surj 1
  have hmem : kummerPull loc (tate z) ∈ LinearMap.ker k := by
    rw [LinearMap.mem_ker, hk]
    apply AddMonoidHom.ext
    intro x
    change tate z (loc (inc x)) = 0
    rw [(hex _).mpr ⟨x, rfl⟩, map_zero]
  let w : LinearMap.ker k := ⟨_, hmem⟩
  refine ⟨LinearMap.toSpanSingleton R _ w, ?_⟩
  intro χ
  obtain ⟨ψ, hψ⟩ := (dual χ.val).mp (by rw [← hk]; exact χ.property)
  have extSur : Function.Surjective (kummerPull loc.range.subtype) :=
    CharacterModule.dual_surjective_of_injective loc.range.subtype.toIntLinearMap
      (fun _ _ e => Subtype.ext e)
  obtain ⟨η, rfl⟩ := extSur ψ
  obtain ⟨j, rfl⟩ := perfect η
  refine ⟨col j, Subtype.ext ?_⟩
  change col j • kummerPull loc (tate z) = χ.val
  rw [← lin, ← hψ]
  apply AddMonoidHom.ext
  intro b
  change tate (col j • z) (loc b) = tate j (loc b)
  have e := ann (col j • z - j) (by rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]) b
  rwa [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at e

theorem selmer_local_quotient {X : Type*} [AddCommGroup X] [Module R X]
    (h : ∃ f : R →ₗ[R] X, Function.Surjective f) :
    ∃ (I : Ideal R) (inc : X →ₗ[R] (R ⧸ I)), Function.Injective inc := by
  obtain ⟨f, hf⟩ := h
  exact ⟨LinearMap.ker f, (f.quotKerEquivOfSurjective hf).symm.toLinearMap,
    (f.quotKerEquivOfSurjective hf).symm.injective⟩

end Q484.Signed
