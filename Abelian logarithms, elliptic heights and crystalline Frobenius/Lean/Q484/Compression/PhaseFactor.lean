import Q484.Compression.RetainedExp
import Q484.Compression.PhaseLinear
import Q484.Compression.PhaseWeights

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {ι σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

theorem phase_factor_entry (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ)
    (r : ι → ℂ) (full : Finset σ) (m J : ℕ) (a b : RetainedBox full m J) :
    let K := J + full.card*(m-1)
    let v := phaseCoordinates S E r
    let A := retainedBoxEquiv full m J a
    let B := retainedBoxEquiv full m J b
    let Q := phaseCoupling K expWeight (∑ i ∈ fullᶜ, C (v i) * X i)
    retainedMatrix full m J (polyMul (phaseCoupling K expWeight (phase S (rowForm E) r))) a b =
      (if B.1 ≤ A.1 then ∏ x : ↥full, (v x.val) ^ ((A.1 x).val - (B.1 x).val) /
        (((A.1 x).val - (B.1 x).val).factorial : ℂ) else 0) *
      (if B.2.val ≤ A.2.val then Q.coeff (properExponent full (A.2.val - B.2.val)) else 0) := by
  intro K v A B Q
  let P := phaseCoupling K expWeight (∑ i ∈ full, C (v i) * X i)
  have hp : ∀ d ∈ P.support, ∀ x ∉ full, d x = 0 :=
    phaseCoupling_linear_support full v K expWeight
  have hq : ∀ d ∈ Q.support, ∀ x ∈ full, d x = 0 :=
    fun d hd x hx => phaseCoupling_linear_support fullᶜ v K expWeight d hd x
      (fun h => Finset.mem_compl.mp h hx)
  rw [phase_linear_split S E r full, retained_exp_add full m J _ _
    (phaseLinear_zero full v) (phaseLinear_zero fullᶜ v)]
  exact split_phase_entry full P Q hp hq m J
    (fun x k => (v x.val)^k / (k.factorial : ℂ)) (phaseWeights_coeff full v K) a b

end Q484.Compression
