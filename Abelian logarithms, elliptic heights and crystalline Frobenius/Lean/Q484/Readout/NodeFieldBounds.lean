import Q484.Readout.NodeDerivativeBound
import Q484.PositiveSection.ZeroDeriv
import Q484.Readout.NodeGeometryJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
local notation "Σ₀" => Unit ⊕ (Option (Fin n) × σ)

noncomputable def nodeField (P : Fin n → σ → MvPolynomial σ K)
    (i : Fin n) : Σ₀ → MvPolynomial Σ₀ F
  | .inl _ => 0
  | .inr (none,j) => rename (fun k => Sum.inr (none,k)) (MvPolynomial.map (algebraMap K F) (P i j))
  | .inr (some _,_) => 0

theorem nodeField_X (P : Fin n → σ → MvPolynomial σ K)
    (i : Fin n) (j : Σ₀) :
    zeroWordD (nodeField (F := F) P) i (X j) = nodeField (F := F) P i j := by
  rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
  · intro b _ hb
    rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
  · simp

theorem nodeField_mass (P : Fin n → σ → MvPolynomial σ K)
    (q : MvPolynomial Σ₀ F) (ψ : F →+* ℂ) (A : ℕ) (u : Fin n → F)
    {B M W R : ℝ} {d Q : ℕ} (hB : 0 ≤ B)
    (hM : ∀ i j, simplexMass (MvPolynomial.map ψ (nodeField P i j)) ≤ B)
    (hD : ∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d)
    (hq : simplexMass (MvPolynomial.map ψ q) ≤ M) (hQ : q.totalDegree ≤ Q)
    (hW : 1 ≤ W) (hR : 1 ≤ R) (hu : ∀ i, ‖ψ (u i)‖ ≤ R) :
    let p := nodeDiscPoly A (discParameter u)
      (nodeDerivativePolynomial (zeroWordD (nodeField (F := F) P)) q)
    (∑ a ∈ p.support, ‖ψ (p.coeff a)‖) * W^p.totalDegree ≤
      ((discIndices n A).card : ℝ) * (R^A *
        ((1 + (n : ℝ) * (Fintype.card (Σ₀) * B * ((Q : ℝ) + d)))^A * M)) *
          W^(A + (Q + A*d)) := by
  let D := zeroWordD (nodeField (F := F) P)
  have hd := nodeDerivativeBound (A := A) (d := d) D q ψ hB
    (fun i j => by rw [show D i (X j) = _ from nodeField_X P i j]; exact hM i j)
    (fun i j => by rw [show D i (X j) = _ from nodeField_X P i j]; exact hD i j) hq hQ
  intro p
  have hM0 := (simplexMass_nonneg _).trans hq
  refine mul_le_mul (nodeDiscPoly_mass A (discParameter u) (nodeDerivativePolynomial D q) ψ
    hR hu (fun a ha => (hd a ha).2)) ?_ (by positivity) (by positivity)
  exact pow_le_pow_right₀ hW (nodeDiscPoly_degree A (discParameter u)
    (nodeDerivativePolynomial D q) (fun a ha => (hd a ha).1))

end Q484.Readout



