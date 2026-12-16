import Q484.Signed.PadicAutomatic

namespace Q484.Signed
open scoped TensorProduct

abbrev KummerChar (A : Type*) [AddCommGroup A] := A →+ AddCircle (1 : ℚ)

variable {C S A : Type*} [AddCommGroup C] [AddCommGroup S] [AddCommGroup A]

def kummerPull (g : S →+ A) : KummerChar A →+ KummerChar S where
  toFun χ := χ.comp g
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Characters killing the kernel descend uniquely through the quotient.
Surjectivity at the right endpoint uses divisibility of the rational circle. -/
theorem kummerDualExact (f : C →+ S) (g : S →+ A)
    (hf : Function.Injective f) (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (kummerPull g) ∧ Function.Exact (kummerPull g) (kummerPull f) ∧
    Function.Surjective (kummerPull f) := by
  refine ⟨?_, ?_, CharacterModule.dual_surjective_of_injective f.toIntLinearMap hf⟩
  · intro χ ψ he
    ext a
    obtain ⟨s, rfl⟩ := hg a
    exact DFunLike.congr_fun he s
  · intro χ
    constructor
    · intro hz
      have same (s t : S) (he : g s = g t) : χ s = χ t := by
        obtain ⟨c, hc⟩ := (hex (s - t)).mp (by rw [map_sub, he, sub_self])
        rw [← sub_eq_zero, ← map_sub, ← hc]
        exact DFunLike.congr_fun hz c
      choose l hl using hg
      let ψ : KummerChar A :=
        { toFun := fun a => χ (l a)
          map_zero' := (same (l 0) 0 (by rw [hl, map_zero])).trans (map_zero χ)
          map_add' := fun a b => (same (l (a + b)) (l a + l b)
            (by rw [hl, map_add, hl, hl])).trans (map_add χ _ _) }
      exact ⟨ψ, AddMonoidHom.ext fun s => same (l (g s)) s (hl _)⟩
    · rintro ⟨ψ, rfl⟩
      ext c
      change ψ (g (f c)) = 0
      rw [(hex _).mpr ⟨c, rfl⟩, map_zero]

theorem kummerDualBase (p : ℕ) [Fact p.Prime]
    [Module ℤ_[p] (KummerChar A)] [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar C)] [Module.Finite ℤ_[p] (KummerChar S)]
    [Module.Finite ℤ_[p] (KummerChar C)]
    (f : C →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g) :
    ∃ (i : (ℚ_[p] ⊗[ℤ_[p]] KummerChar A) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] KummerChar S))
      (j : (ℚ_[p] ⊗[ℤ_[p]] KummerChar S) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C)),
      Function.Injective i ∧ Function.Exact i j ∧ Function.Surjective j := by
  obtain ⟨hi, hij, hj⟩ := kummerDualExact f g hf hex hg
  let i := padicAutomatic p (kummerPull g)
  let j := padicAutomatic p (kummerPull f)
  have h : Function.Exact i j := hij
  refine ⟨i.baseChange ℚ_[p], j.baseChange ℚ_[p], ?_, ?_, ?_⟩
  · exact Module.Flat.lTensor_preserves_injective_linearMap i hi
  · exact Module.Flat.lTensor_exact (M := ℚ_[p]) h
  · exact LinearMap.baseChange_surjective ℚ_[p] (show Function.Surjective j from hj)

end Q484.Signed
