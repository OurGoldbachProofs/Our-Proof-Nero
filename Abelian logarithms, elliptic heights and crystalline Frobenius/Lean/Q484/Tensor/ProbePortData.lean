import Q484.Spectral.LatticeCellStage
import Q484.Tensor.ProbeImage
import Q484.Tensor.ProbeTriple
import Q484.Spectral.LatticeCellFamily
import Q484.Spectral.FullDiagonal

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096

structure ProbePortData {r : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (I : Set (Fin r))
    (b q : ℕ) (ε : ℝ) (ok : ProbeImage → Prop) (vZ vE vG : ProbeImage → ℝ) where
  g : Fin r → ℝ
  injective : Function.Injective g
  c : ∀ R, PortChoice (P R) g
  E : ∀ R, CellArray (c R) ℝ
  Z : ∀ R, CellArray (c R) ℝ
  G : ∀ R, CellArray (c R) ℝ
  split : ∀ R x y, latticeCellMatrix (c R) x y =
    ((E R x y + (Z R x y + G R x y) : ℝ) : ℂ)
  error : ∀ R, Real.sqrt (frobeniusSq (fun x y => (E R x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix (c R))) = ε
  den : ∀ R x y, ∃ a : ℤ, Z R x y = (a : ℝ) / 2 ^ b
  divisible : ∀ R x y, ∃ a : ℤ, G R x y = 2 ^ q * (a : ℝ)
  sites : ∀ R j, ∀ s ∈ (P R j).sites, s ∈ I
  read : ∀ R f, ok f →
    (E R ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet (P R)) (latticeCellArray (c R) (E R)) ≤ vE f) ∧
    (Z R ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet (P R)) (latticeCellArray (c R) (Z R)) ≤ vZ f) ∧
    (G R ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet (P R)) (latticeCellArray (c R) (G R)) ≤ vG f)

end
end Q484.Tensor
