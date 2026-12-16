import Q484.Readout.NodeDiscPoly
import Q484.Readout.NodeExtract
import Q484.Readout.NodeDiscMap
import Q484.FourierCut.JetValue
import Q484.FourierCut.Polynomial
namespace Q484.Readout
open Filter Topology Q484.Local Q484.FourierCut MvPolynomial
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem nodeJetCore {n l : ℕ} {F σ : Type} [Field F]
    (A : ℕ) (y : Fin n → F) (ψ : F →+* ℂ)
    (P : (Fin n → ℕ) → MvPolynomial (Unit ⊕ σ) F)
    (z : (Fin l → ℂ) → Unit ⊕ σ → ℂ) (v : Fin l → Fin l → ℂ) (x : Fin l → ℂ)
    (b : (Fin l → ℕ) → (Fin n → ℕ) → ℂ)
    (f : (Fin l → ℂ) → (Fin n → ℂ) → ℂ)
    (hp : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
        b p.1 p.2 * (∏ i, ξ i ^ p.1 i) * ∏ u, w u ^ p.2 u) (f ξ w))
    (hr : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      let Z := z (x + ∑ i, ξ i • v i)
      HasSum (fun a : Fin n → ℕ => (Z (.inl ()) ^ (∑ i, a i) *
        eval Z (MvPolynomial.map ψ (P a))) * ∏ u, w u ^ a u) (f ξ w))
    (ha : AnalyticAt ℂ (conjugatePolynomial ψ (nodeDiscPoly A (discParameter y) P) z) x)
    (j : Fin l → ℕ) :
    (∑ a ∈ discIndices n A, b j a * ∏ u, (ψ ∘ y) u ^ a u) =
      holoMultiDeriv v j (conjugatePolynomial ψ (nodeDiscPoly A (discParameter y) P) z) x /
        ∏ i, ((j i).factorial : ℂ) := by
  let R := fun (ξ : Fin l → ℂ) (a : Fin n → ℕ) =>
    let Z := z (x + ∑ i, ξ i • v i)
    Z (.inl ()) ^ (∑ i, a i) * eval Z (MvPolynomial.map ψ (P a))
  have hs := nodeExtract_disc b R f hp hr A
  refine (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos (j i)).ne' : ((j i).factorial : ℂ) ≠ 0))).mpr ?_
  symm
  apply holoMultiDeriv_eq_coeff (fun k => ∑ a ∈ discIndices n A, b k a * ∏ u, (ψ ∘ y) u ^ a u) v x ha
  filter_upwards [hs] with ξ hξ
  unfold conjugatePolynomial
  rw [nodeDiscPoly_eval]
  convert hξ (ψ ∘ y) using 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [R, discParameter, Function.comp_apply]
  ring

end Q484.Readout
