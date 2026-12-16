import Q484.Spectral.LatticeLocalValue
import Q484.Spectral.LatticeCellStage
import Q484.Spectral.ATG

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) {ι : Type}
    (e : ι ≃ cellRows c × (∀ a, ZMod (P a).m))

def probeOriginal (V : ι → ℝ) : CellArray c ℝ :=
  Matrix.of fun x y => V (e.symm (x,y))

theorem probeOriginal_split (Y Z G : ι → ℝ)
    (hY : ∀ z, latticeCellMatrix c (e z).1 (e z).2 = (Y z : ℂ)) :
    ∀ x y, latticeCellMatrix c x y =
      ((probeOriginal c e (Y - Z - G) x y +
        (probeOriginal c e Z x y + probeOriginal c e G x y) : ℝ) : ℂ) := by
  intro x y
  have h := hY (e.symm (x,y))
  rw [e.apply_symm_apply] at h
  rw [h]
  simp only [probeOriginal, Matrix.of_apply, Pi.sub_apply, Complex.ofReal_add,
    Complex.ofReal_sub]
  ring

theorem probeOriginal_den (Z : ι → ℝ) (b : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b) :
    ∀ x y, ∃ a : ℤ, probeOriginal c e Z x y = (a : ℝ) / 2 ^ b :=
  fun x y => hZ (e.symm (x,y))

theorem probeOriginal_divisible (G : ι → ℝ) (q : ℕ)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) :
    ∀ x y, ∃ a : ℤ, probeOriginal c e G x y = 2 ^ q * (a : ℝ) :=
  fun x y => hG (e.symm (x,y))

variable [Fintype ι]

theorem probeOriginal_frob (V : ι → ℝ) (M : CellArray c ℂ)
    (hM : ∀ z, M (e z).1 (e z).2 = (V z : ℂ)) :
    Real.sqrt (frobeniusSq M) = frob V := by
  unfold frobeniusSq frob
  rw [Finset.sum_comm]
  have h := Fintype.sum_equiv e (fun z => (V z)^2)
    (fun xy => ‖M xy.1 xy.2‖ ^ 2) (by
      intro z
      simp only [hM, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  rw [Fintype.sum_prod_type] at h
  exact congrArg Real.sqrt h.symm

theorem probeOriginal_error (Y Z G : ι → ℝ)
    (hY : ∀ z, latticeCellMatrix c (e z).1 (e z).2 = (Y z : ℂ)) :
    Real.sqrt (frobeniusSq (fun x y => (probeOriginal c e (Y - Z - G) x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = frob (Y - Z - G) / frob Y := by
  rw [probeOriginal_frob c e Y _ hY]
  exact congrArg (fun a => a / frob Y) (probeOriginal_frob c e (Y - Z - G)
    (fun x y => (probeOriginal c e (Y - Z - G) x y : ℂ)) (by
      intro z
      change ((Y - Z - G) (e.symm (e z)) : ℂ) = _
      rw [e.symm_apply_apply]))

end
end Q484.Tensor
