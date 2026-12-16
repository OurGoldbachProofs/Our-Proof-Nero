import Q484.Tensor.UniformSize
import Q484.Tensor.UniformExtra
import Q484.Tensor.ActualRank

namespace Q484.Tensor
open Q484.Smooth
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1100

noncomputable def uniformActive (S r V : ℕ) := ⌈(S:ℝ)/r*(1+1/(V:ℝ)^800)⌉₊

theorem uniform_shape {S r V : ℕ} (hr : 0 < r) (hv : 2 ≤ V) (hs : r*V^1000 ≤ S) :
    S ≤ uniformActive S r V * r ∧
    (uniformActive S r V:ℝ)*r ≤ S*(1+1/(V:ℝ)^700) := by
  constructor
  · have h : (S:ℝ)/r ≤ (uniformActive S r V:ℝ) := by
      unfold uniformActive
      refine le_trans ?_ (Nat.le_ceil _)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < r)).mp h
  · refine (uniformSize S 1 S r V hr hv hs hs ?_).2
    rw [Nat.cast_one,one_mul]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem uniform_fiber_cost {A I Y : Type} [Fintype A] [Fintype I] [Fintype Y]
    {S X r V U n r₁ err fee : ℕ} (x : ℝ)
    (hU : 2 ≤ U) (hV : U ≤ V) (hr : 0 < r) (hs : r*V^1000 ≤ S)
    (hi : r*V^1000 ≤ Fintype.card I) (hx : X = S * Fintype.card Y)
    (hS : S ≤ Fintype.card A * Fintype.card I)
    (hvol : (Fintype.card A:ℝ)*Fintype.card I ≤ S*(1+1/(V:ℝ)^1000))
    (hsize : uniformActive S r V*r*Fintype.card Y ≤ 2^U)
    (hw : 8*(waveIndices x).card*n*U^500 ≤ V^700)
    (hr₁ : r₁ ≤ X/(2*U^500))
    (he : (waveIndices x).card*n*err ≤ X/(4*U^500))
    (hf : (waveIndices x).card*n*fee ≤ X/(8*U^500)) :
    let a := uniformActive S r V
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let charge := n * (err + (fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a ∧ charge ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
        (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ := by
  intro a gap charge
  have hs' := uniform_shape hr (hU.trans hV) hs
  have h₁ : X ≤ a*r*Fintype.card Y := hx.le.trans (Nat.mul_le_mul_right _ hs'.1)
  have hfee : (waveIndices x).card*n*(fee+gap) ≤ X/(4*U^500) := by
    simp only [gap,Fintype.card_prod,Fintype.card_fin]
    exact uniformExtra hx hS hs'.2 hV hU hw hf
  have h := actualRank x (fun _ : Unit => err) (fun _ => fee+gap)
    hU h₁ hsize hr₁ (fun _ => he) (fun _ => hfee)
  refine ⟨(uniformSize S (Fintype.card A) (Fintype.card I) r V hr (hU.trans hV) hi hs hvol).1,h.1 (),?_⟩
  simp only [Fintype.card_fin]
  exact h.2 ()

end Q484.Tensor
