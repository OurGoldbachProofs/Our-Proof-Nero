import Q484.Local.ReceivingTests

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Filter
open scoped CategoryTheory.MonObj Fin.CommRing
namespace Q484.Local

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)

set_option maxHeartbeats 1900000 in
theorem receivingRows_zero {Ω : Type} [Field Ω] [Algebra K Ω]
    {e : (Fin n → L) → E.ambientPoints L} {v : Fin n → L}
    {k : ℕ} {m : ℕ → ℕ} {F : ℕ → IntermediateField K Ω}
    {R : ∀ r, fieldRows E.total (F r)}
    {lab : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (F r)}
    (rows : receivingRows E e v Z Y B k m F R lab) :
    receivingRows E (fun _ : Fin n → L => 0) 0 Z Y B k m F (fun _ => 0) lab := by
  obtain ⟨C, hc⟩ := rows
  refine ⟨C, ?_⟩
  filter_upwards [hc] with r hr
  intro τ
  obtain ⟨_, _, _, hb⟩ := hr τ
  obtain ⟨bad, hcard, hgood⟩ := hb 0
  refine ⟨0, ?_, ?_, ?_⟩
  · intro j
    simp only [smul_zero, add_zero]
    exact ⟨fun _ _ h => h, fun x => ⟨x,rfl⟩⟩
  · intro j x
    simp only [smul_zero, zero_add, add_zero]
  · intro j
    refine ⟨bad, hcard, ?_⟩
    intro x hx
    have h := (hgood x hx).1
    simp only [smul_zero, zero_add, add_zero]
    exact ⟨h, h, h⟩

set_option maxHeartbeats 1900000 in
theorem receivingGood_zero_iff {D : Type} [Field D] [Algebra K D]
    {N gridCount : ℕ} (label : (Fin n → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (x : Fin gridCount → FullGrid (Fin n) N) :
    receivingGood E Z Y B 0 label σ 0 x ↔
      ∀ i, rowBound E Z Y B (receivingPoints E σ (label (x i).2.1)) ∧
        ∀ j, rowBound E Z Y B (receivingPoints E σ (label ((x i).2.2 j))) := by
  constructor
  · intro h i
    refine ⟨?_, fun j => (h i (some j)).1⟩
    simpa only [gridBlock, smul_zero, zero_add] using (h i none).1
  · intro h i j
    cases j with
    | none =>
      simp only [receivingResidual, gridBlock, smul_zero, zero_add, sub_zero]
      exact ⟨(h i).1, (h i).1⟩
    | some j =>
      simp only [receivingResidual, gridBlock, sub_zero]
      exact ⟨(h i).2 j, (h i).2 j⟩

end Q484.Local
