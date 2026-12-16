import Q484.Tensor.ShiftStation
import Q484.Tensor.PathAssembly

namespace Q484.Tensor
open MvPolynomial

theorem shifted_chain_pairs {I T K F W U Z : Type*} [Fintype I] [DecidableEq I]
    [Field K] [NormedField F] [Algebra K F]
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (stations : List Z) (s : Z → Finset W) (w : Z → W → F)
    (c : Z → Matrix I I F) (letters : Z → W → List U) (last : Z → W → U)
    (Lop correction : U → Matrix I I F) (sample : U → Matrix I I (MvPolynomial T F))
    (lift : U → Matrix I I K) (x : T → F) (P B : ℝ) (n : ℕ)
    (hB : 1 ≤ B) (hw : ∀ z k, k ∈ s z → ‖w z k‖ ≤ B)
    (hc : ∀ z i j, ‖c z i j‖ ≤ B * B ^ (n+1))
    (hl : ∀ z k, k ∈ s z → (letters z k).length ≤ n)
    (hp : ∀ u i j, localPair B ((2 : ℝ) ^ (-40 * P)) (Lop u i j)
      (eval x ((shiftPolynomial (sample u) (correction u) (lift u)) i j))) :
    let S := fun u => shiftPolynomial (sample u) (correction u) (lift u)
    List.Forall₂ (fun (A : Matrix I I F) (D : Matrix I I (MvPolynomial T F)) =>
      ∀ i j, localPair (B * B ^ (n+1)) (B * ((2 : ℝ) ^ (-40 * P) * B ^ n))
        (A i j) (eval x (D i j)))
      (stations.map fun z => Matrix.of fun i j => c z i j +
        ∑ k ∈ s z, w z k * (((letters z k).map Lop).prod * Lop (last z k)) i j)
      (stations.map fun z => Matrix.of fun i j => C (c z i j) +
        ∑ k ∈ s z, C (w z k) * (((letters z k).map S).prod * S (last z k)) i j) := by
  intro S
  induction stations with
  | nil => exact .nil
  | cons z zs ih =>
    exact .cons (shiftStation ultra (s z) (w z) (c z) (letters z) (last z)
      Lop correction sample lift x P B n hB (hw z) (hc z) (hl z) hp) ih

end Q484.Tensor
