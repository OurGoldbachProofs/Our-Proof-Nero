import Q484.Stopping.LabelSampling
import Q484.Smooth.CharacterProduct
import Q484.Smooth.JointSampling

namespace Q484.Smooth
open Q484.Stopping

variable {F G : Type*} [Group G] {m : ℕ}

noncomputable def sampleForward (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ) :
    Matrix (Fin m × G) F ℂ :=
  Matrix.of fun y i => sampleJets χ x m (y.2, y.1) i

noncomputable def sampleBackward (L : Matrix F (G × Fin m) ℂ) :
    Matrix F (Fin m × G) ℂ :=
  Matrix.of fun i y => L i (y.2, y.1)

theorem sampleSwap [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    (χ : F → G →* ℂˣ) (x : F → ℂ) (L : Matrix F (G × Fin m) ℂ)
    {a b : ℝ} (hda : L * sampleJets χ x m = 1)
    (had : sampleJets χ x m * L = 1)
    (ha : ∀ p i, ‖sampleJets χ x m p i‖ ≤ a)
    (hd : ∀ i p, ‖L i p‖ ≤ b) :
    sampleBackward L * sampleForward χ x m = 1 ∧
    sampleForward χ x m * sampleBackward L = 1 ∧
    (∀ p i, ‖sampleForward χ x m p i‖ ≤ a) ∧
    (∀ i p, ‖sampleBackward L i p‖ ≤ b) := by
  refine ⟨?_, ?_, fun p i => ha (p.2,p.1) i, fun i p => hd i (p.2,p.1)⟩
  · ext i j
    calc
      _ = (L * sampleJets χ x m) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Equiv.sum_comp (Equiv.prodComm (Fin m) G)
          (fun y => L i y * sampleJets χ x m y j)
      _ = _ := by rw [hda]
  · ext p q
    change (sampleJets χ x m * L) (Prod.swap p) (Prod.swap q) = _
    rw [had, Matrix.one_apply, Matrix.one_apply]
    simp only [show Prod.swap p = Prod.swap q ↔ p = q from (Equiv.prodComm (Fin m) G).injective.eq_iff]

theorem sampleGridColumn {n N : ℕ} [NeZero N] (m : ℕ)
    (χ : F → G →* ℂˣ) (x : F → ℂ) (f : (Fin n → Fin N) → F)
    (v : G → Fin n → ZMod N) (H : Fin n → ℂ)
    (hc : ∀ i g, (χ (f i) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v g p).val / N))
    (hx : ∀ i, x (f i) = ∑ p, ((i p).val : ℂ) * H p)
    (y : Fin m × G) (i : Fin n → Fin N) :
    sampleForward χ x m y (f i) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v y.2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H p) y.1 := by
  change (χ (f i) y.2 : ℂ) * characterJet m (x (f i)) y.1 = _
  rw [hc, hx]

end Q484.Smooth

