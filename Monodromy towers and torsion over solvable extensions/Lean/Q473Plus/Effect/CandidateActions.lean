import Q473Plus.Effect.BasisOutput

namespace Q473Plus.Effect.BasisCertificate

open Matrix FiniteReduction Overlattices

variable {r a k : ℕ} [NeZero a] {ι : Type*} [Fintype ι]
    (act : ι → (Fin r → ZMod a) → (Fin r → ZMod a))

theorem candidate_subgroup (s : ↥(candidates act)) :
    ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s.val ↔ z ∈ H :=
  ⟨subgroup act s.val s.property, fun _ => Iff.rfl⟩

def actions (d : ℕ) (T : Fin k → Matrix (Fin r) (Fin r) ℤ) :
    Finset (Fin k → Matrix (Fin r) (Fin r) ℤ) :=
  (candidates act).attach.image fun s => output s.val (candidate_subgroup act s) d T

theorem actions_cover {L : Type*} [AddCommGroup L]
    {s : Finset (Fin r → ZMod a)} (hs : s ∈ candidates act)
    (j : L →+ (Fin r → ℤ)) (inj : Function.Injective j)
    (im : ∀ v, reduce a (AddEquiv.refl _) v ∈ s ↔ ∃ x, j x = v)
    {d : ℕ} (hd : 0 < d) (T : Fin k → Matrix (Fin r) (Fin r) ℤ)
    (A : Fin k → L → L) (compat : ∀ i x, T i *ᵥ j x = d • j (A i x)) :
    ∃ Y ∈ actions act d T, ∃ E : L ≃+ (Fin r → ℤ),
      ∀ i x, E (A i x) = Y i *ᵥ E x := by
  let t : ↥(candidates act) := ⟨s, hs⟩
  exact ⟨output s (candidate_subgroup act t) d T, Finset.mem_image.mpr
    ⟨t, Finset.mem_attach _ _, rfl⟩, output_spec (candidate_subgroup act t) j inj im hd T A compat⟩

end Q473Plus.Effect.BasisCertificate
