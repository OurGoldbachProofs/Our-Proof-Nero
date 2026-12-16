import Q484.Main.UniformReceiving
import Q484.Main.GridDiscard
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
variable {K Ω L : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}

set_option maxHeartbeats 1700000
theorem receiving_blocks (rows : receivingRows E e v Z Y B k m D Q label) :
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] (σ : D r →ₐ[K] L),
    ∃ (b : Fin n → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin n) (m r ^ k))),
      bad.card * (m r ^ k)^2 ≤ (n+1)*(2*C) * Nat.card (FullGrid (Fin n) (m r ^ k)) ∧
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + e (((j : L) / ((m r ^ k : ℕ) : L)) • v)) ∧
      ∀ x ∉ bad, (∀ j, rowBound E Z Y B (receivingPoints E σ (gridBlock (Q r) (label r) x j))) ∧
        rowBound E Z Y B (receivingPoints E σ (label r x.2.1)) ∧
        rowBound E Z Y B (receivingPoints E σ (label r (x.2.1 + x.1.val • b))) := by
  obtain ⟨C,h⟩ := rows
  refine ⟨C,?_⟩
  filter_upwards [h] with r hr
  intro _ σ
  obtain ⟨b,hb,split,slices⟩ := hr σ
  choose bad hbad bounds using fun a : Fin (m r ^ k) => slices a.val
  obtain ⟨S,hS,keep⟩ := grid_discard bad (2*C) hbad
  refine ⟨b,S,hS,hb,split,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := bounds x.1 x.2.1 (keep x hx none)
  refine ⟨?_,h₁,h₂⟩
  rintro (_ | j)
  · exact h₃
  · exact (bounds x.1 (x.2.2 j) (keep x hx (some j))).1

end Q484.Main

