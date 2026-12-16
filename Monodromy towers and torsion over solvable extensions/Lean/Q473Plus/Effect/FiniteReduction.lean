import Q473Plus.Effect.Overlattices

namespace Q473Plus.Effect.FiniteReduction

open Matrix Overlattices

variable {D : Type*} [AddCommGroup D] {r : ℕ} (a : ℕ)
    (coords : D ≃+ (Fin r → ℤ))

def reduce : D →+ (Fin r → ZMod a) where
  toFun z i := (coords z i : ZMod a)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem kernel (z : D) (h : reduce a coords z = 0) : ∃ w : D, a • w = z := by
  have hd (i : Fin r) : (a : ℤ) ∣ coords z i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose w hw using hd
  refine ⟨coords.symm w, ?_⟩
  apply coords.injective
  rw [map_nsmul, coords.apply_symm_apply]
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul, ← hw]

def action (T : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ZMod a) : Fin r → ZMod a :=
  T.map (Int.castRingHom (ZMod a)) *ᵥ v

theorem compatible (A : D → D) (T : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ z, coords (A z) = T *ᵥ coords z) (z : D) :
    reduce a coords (A z) = action a T (reduce a coords z) := by
  ext i
  change (coords (A z) i : ZMod a) = _
  rw [h]
  simp [action, reduce, Matrix.mulVec, dotProduct]

theorem enumerate [NeZero a] {ι : Type*} [Fintype ι]
    (A : ι → D → D) (T : ι → Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i z, coords (A i z) = T i *ᵥ coords z)
    (M : AddSubgroup D) (contains : ∀ z, a • z ∈ M)
    (stable : ∀ i z, z ∈ M → A i z ∈ M) :
    ∃ t, ∃ ht : t ∈ candidates (fun i => action a (T i)),
      (subgroup _ t ht).comap (reduce a coords) = M := by
  apply complete (reduce a coords) A _ (fun i => compatible a coords (A i) (T i) (h i)) M _ stable
  intro z hz
  obtain ⟨w, rfl⟩ := kernel a coords z hz
  exact contains w

end Q473Plus.Effect.FiniteReduction
