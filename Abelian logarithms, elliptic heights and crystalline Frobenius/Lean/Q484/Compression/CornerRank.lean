import Q484.Compression.BoxRank
import Q484.Compression.BoxLayer
import Q484.Compression.CornerSlots

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

def fullSlots (σ ι : Type*) [Fintype σ] [Fintype ι] [DecidableEq ι] :=
  Finset.univ.filter (fun i : σ × Finset ι => i.2 = Finset.univ)

theorem corner_truncated_rank (ρ : σ → ι → ℂ) (m J : ℕ)
    (p : MvPolynomial (σ × Finset ι) ℂ)
    (hd : 0 < ((fullSlots σ ι)ᶜ).card) :
    let full := fullSlots σ ι
    let K := J + full.card * (m-1)
    let P : Matrix (ExponentBox full m K) (ExponentBox full m K) ℂ :=
      properProjection (fun i => blockDegree fullᶜ i.val) J
    let C := boxMatrix full m K (subEnd (cornerSlotsMatrix ρ))
    let D := boxMatrix full m K (subEnd (cornerSlotsMatrix (-ρ)))
    let M := boxMatrix full m K (polyMul p)
    let M' := boxMatrix full m K (polyMul (aeval (linearFormSub (cornerSlotsMatrix ρ)) p))
    J * (P * M' * P - P * C * P * M * P * (D * P)).rank ≤
      (fullᶜ).card * (full.card * (m-1)) * Fintype.card (RetainedBox full m J) := by
  intro full K P C D M M'
  have fix (r : σ → ι → ℂ) (x : σ × Finset ι) (hx : x ∈ full) :
      linearFormSub (cornerSlotsMatrix r) x = X x :=
    cornerSlots_fixed r x (Finset.mem_filter.mp hx).2
  exact (Nat.mul_le_mul_left J (box_truncated_conjugation full m K J
    (cornerSlotsMatrix ρ) (cornerSlotsMatrix (-ρ)) (fix ρ) (fix (-ρ))
    (cornerSlots_neg_mul ρ) p)).trans (box_terminal_ratio full m J hd)

end Q484.Compression
