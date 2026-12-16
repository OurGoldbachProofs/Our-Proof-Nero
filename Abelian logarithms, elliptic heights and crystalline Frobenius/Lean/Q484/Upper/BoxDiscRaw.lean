import Q484.Readout.NodeSpecializedRaw
import Q484.Criterion.DiscMasks
import Q484.Criterion.BoundedExtension
import Q484.Readout.ShiftConjugate

namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Arch Q484.PositiveSection Q484.Readout Q484.Criterion
open NumberField IsDedekindDomain
open scoped Classical
variable {n N d : ℕ} [NeZero N]

theorem boxDiscRaw {F : Type} [Field F] (J : ℕ)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
    let G := Multiplicative (FullGrid (Fin n) N)
    let order := fun x : JetIndex d J × G => (x.2.toAdd, (globalJetOrder G d J x).2)
    shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
      (fun x j => zeroSpecialize (a x j)) =
      ((polyGridJet (jetIndices d J) a).map zeroSpecialize).submatrix order order := by
  intro G order
  ext y x : 1
  change (if y.2 = x.2 ∧ x.1.val ≤ y.1.val then zeroSpecialize (a x.2 (y.1.val - x.1.val)) else 0) =
    zeroSpecialize (if y.2 = x.2 then (if x.1.val ≤ y.1.val then a x.2 (y.1.val - x.1.val) else 0) else 0)
  split_ifs <;> simp_all

theorem boxDiscPermutation {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {place : Ideal (𝓞 K)} [place.IsMaximal]
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N) (J : ℕ) :
    let places := primesOverFinset place (𝓞 F)
    let shift := fun v => if hv : v ∈ places then b ⟨v,hv⟩ else 0
    let perm := fun v => shiftPerm (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J)
      (discPermutation b v)
    ∀ v ∈ places, ∀ j (g : Multiplicative (FullGrid (Fin n) N)),
      perm v (j,g) = (j,markMulEquiv (shift v) g) := by
  intro places shift perm v hv j g
  dsimp only [perm, shift]
  rw [dif_pos hv, show discPermutation b v = discShear (b ⟨v,hv⟩) from discPermutation_apply b ⟨v,hv⟩,
    discShear_eq]
  rfl
end Q484.Upper


