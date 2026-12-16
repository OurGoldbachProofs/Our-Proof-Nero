import Q484.Compression.LocalRank
import Q484.Compression.PhaseRank

noncomputable section
namespace Q484.Compression
open MvPolynomial
set_option synthInstance.maxSize 1024

variable {ι U I : Type*} [DecidableEq ι] [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

theorem local_phase (S : Finset (Finset ι))
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (full : Finset ↥S) (H : Matrix ↥full U ℂ)
    (fixing : ∀ r : ι → ℂ, ∀ i ∈ full, ∀ j,
      cornerDownMatrix S r i j = if i = j then 1 else 0)
    (ρ : I → ι → ℂ) (m J : ℕ)
    (hd : 0 < ((collapsedFull ↥(fullᶜ) U)ᶜ).card) :
    let F := collapsedFull ↥(fullᶜ) U
    let X := RetainedBox F m J
    let M := fun (n : ℕ) (w : ℕ → ℂ) (r : I → ι → ℂ) =>
      Matrix.blockDiagonal (fun i => retainedMatrix F m J (polyMul
        (phaseCoupling n w (phase S (rowForm (expandMatrix full H)) (r i)))))
    ∃ C D : Matrix (X × I) (X × I) ℂ,
      C * D = 1 ∧ D * C = 1 ∧
      (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j) →
        D * registerShift X Z * C = registerShift X Z) ∧
      ∀ (n : ℕ) (w : ℕ → ℂ) (Δ : I → ι → ℂ),
        J * (M n w (ρ + Δ) - C * M n w Δ * D).rank ≤
        (Fᶜ).card * (Fintype.card U * (m-1)) * Fintype.card (X × I) := by
  intro F X M
  let A := fun r => retainedMatrix F m J (subEnd (collapsedSub full H (cornerDownMatrix S r)))
  let C := fun i => A (ρ i)
  let D := fun i => A (-ρ i)
  have h (i : I) := phase_conjugation S hS full H fixing (ρ i) 0 m J 0 0 hd
  have hcd (i : I) : C i * D i = 1 := (h i).1
  have hdc (i : I) : D i * C i = 1 := (h i).2.1
  refine ⟨Matrix.blockDiagonal C,Matrix.blockDiagonal D,local_inverse C D hcd,
    local_inverse D C hdc,?_,?_⟩
  · intro Z hz
    apply local_conjugation D C Z _ hdc
    intro i j hij
    exact congrArg (fun r => A (-r)) (hz i j hij)
  · intro n w Δ
    exact local_rank C D _ _ J _ (fun i =>
      (phase_conjugation S hS full H fixing (ρ i) (Δ i) m J n w hd).2.2)

end Q484.Compression
