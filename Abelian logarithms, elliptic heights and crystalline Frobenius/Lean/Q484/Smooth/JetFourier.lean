import Q484.Smooth.JetFinite
import Q484.Compression.DualGrid

namespace Q484.Smooth

open scoped Kronecker
open Q484.Compression

variable {A B F J : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J] [AddCommGroup B] [Fintype B] [DecidableEq B]

noncomputable def jetRegisterShift (v : B) : Matrix B B ℂ :=
  Matrix.of fun b c => if v + b = c then 1 else 0

noncomputable def jetCharacterMatrix (χ : F → AddChar B ℂ) : Matrix B F ℂ :=
  Matrix.of fun b f => χ f b

theorem jetRegisterShift_eigen (v : B) (χ : F → AddChar B ℂ) (b : B) (f : F) :
    (jetRegisterShift v * jetCharacterMatrix χ) b f = χ f v * jetCharacterMatrix χ b f := by
  simp [Matrix.mul_apply, jetRegisterShift, jetCharacterMatrix, ite_mul, AddChar.map_add_eq_mul]

theorem finiteJet_fourier (v : A → B) (χ : F → AddChar B ℂ) (z : F → J → ℂ)
    (C : Matrix ((A × B) × J) (A × F) ℂ)
    (hC : ∀ y t x, C (y,t) x = ((1 : Matrix A A ℂ) ⊗ₖ jetCharacterMatrix χ) y x * z x.2 t) :
    finiteJet J (fun a => jetRegisterShift (v a)) * C =
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => χ f (v a))) :=
  finiteJet_mul _ _ (fun a f => χ f (v a)) (fun a => jetRegisterShift_eigen (v a) χ) z C hC

theorem finiteJet_zmod {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (v : A → ι → ZMod N) (q : F → ι → ZMod N) (z : F → J → ℂ)
    (C : Matrix ((A × (ι → ZMod N)) × J) (A × F) ℂ)
    (hC : ∀ y t x, C (y,t) x =
      ((1 : Matrix A A ℂ) ⊗ₖ jetCharacterMatrix (fun f => gridCharacter (q f))) y x * z x.2 t) :
    finiteJet J (fun a => jetRegisterShift (v a)) * C =
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal
        (fun a => ∏ i, ZMod.stdAddChar (q f i * v a i))) :=
  finiteJet_fourier v (fun f => gridCharacter (q f)) z C hC

theorem finiteJet_multiplicative {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (v : A → G) (χ : F → G →* ℂˣ) (z : F → J → ℂ)
    (C : Matrix ((A × G) × J) (A × F) ℂ)
    (hC : ∀ y t x, C (y,t) x =
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.of (fun g f => (χ f g : ℂ))) y x * z x.2 t) :
    finiteJet J (fun a => Matrix.of fun g k => if v a * g = k then (1 : ℂ) else 0) * C =
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => (χ f (v a) : ℂ))) := by
  refine finiteJet_mul _ (Matrix.of (fun g f => (χ f g : ℂ)))
    (fun a f => (χ f (v a) : ℂ)) ?_ z C hC
  intro a g f
  simp [Matrix.mul_apply, ite_mul, map_mul]

end Q484.Smooth
