import Q473Plus.Effect.BasisTransfer
import Q473Plus.Effect.BasisSearch
import Q473Plus.Effect.Overlattices

namespace Q473Plus.Effect.BasisCertificate

open Matrix FiniteReduction Overlattices

variable {r a k : ℕ} [NeZero a]
    {L : Type*} [AddCommGroup L]
    {s : Finset (Fin r → ZMod a)} {B C : Matrix (Fin r) (Fin r) ℤ}

theorem new_basis (h : Valid s B C)
    (j : L →+ (Fin r → ℤ)) (inj : Function.Injective j)
    (im : ∀ v, reduce a (AddEquiv.refl _) v ∈ s ↔ ∃ x, j x = v) :
    ∃ E : L ≃+ (Fin r → ℤ), ∀ x, B *ᵥ E x = j x := by
  choose F hF using fun x => (image_iff h _).mp ((im (j x)).mpr ⟨x, rfl⟩)
  have hbij : Function.Bijective F := by
    constructor
    · intro x y he
      apply inj
      rw [← hF x, ← hF y, he]
    · intro z
      obtain ⟨x, hx⟩ := (im _).mp ((image_iff h _).mpr ⟨z, rfl⟩)
      exact ⟨x, basis_inj h ((hF x).trans hx)⟩
  have hadd (x y : L) : F (x + y) = F x + F y := by
    apply basis_inj h
    rw [hF, map_add, mulVec_add, hF, hF]
  exact ⟨{ Equiv.ofBijective F hbij with map_add' := hadd }, hF⟩

def output (s : Finset (Fin r → ZMod a))
    (hs : ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s ↔ z ∈ H)
    (d : ℕ) (T : Fin k → Matrix (Fin r) (Fin r) ℤ) (i : Fin k) :
    Matrix (Fin r) (Fin r) ℤ :=
  conjugate a d (search s hs).1 (search s hs).2 (T i)

theorem output_spec
    (hs : ∃ H : AddSubgroup (Fin r → ZMod a), ∀ z, z ∈ s ↔ z ∈ H)
    (j : L →+ (Fin r → ℤ)) (inj : Function.Injective j)
    (im : ∀ v, reduce a (AddEquiv.refl _) v ∈ s ↔ ∃ x, j x = v)
    {d : ℕ} (hd : 0 < d) (T : Fin k → Matrix (Fin r) (Fin r) ℤ)
    (A : Fin k → L → L) (compat : ∀ i x, T i *ᵥ j x = d • j (A i x)) :
    ∃ E : L ≃+ (Fin r → ℤ), ∀ i x, E (A i x) = output s hs d T i *ᵥ E x := by
  have h := search_valid s hs
  obtain ⟨E, hE⟩ := new_basis h j inj im
  refine ⟨E, fun i x => ?_⟩
  have stable : ∀ v, reduce a (AddEquiv.refl _) v ∈ s →
      ∃ y, reduce a (AddEquiv.refl _) y ∈ s ∧ T i *ᵥ v = d • y := by
    intro v hv
    obtain ⟨w, rfl⟩ := (im v).mp hv
    exact ⟨_, (im _).mpr ⟨A i w, rfl⟩, compat i w⟩
  have he := conjugate_spec h hd (T i) stable
  apply basis_inj h
  letI : NeZero d := ⟨hd.ne'⟩
  apply cancel_scale (a := d)
  unfold output
  rw [hE, ← compat, ← hE x, mulVec_mulVec, he, smul_mulVec, ← mulVec_mulVec]

end Q473Plus.Effect.BasisCertificate
