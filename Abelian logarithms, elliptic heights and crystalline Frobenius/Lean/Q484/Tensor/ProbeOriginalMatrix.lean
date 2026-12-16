import Q484.Tensor.ProbeOriginalEquiv
import Q484.Tensor.ProbeDiagonal

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {S J : Type} [Fintype S] [Fintype J] {r : ℕ} (R : ℕ) (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    {g : Fin r → ℝ} (c : PortChoice (originalPorts R e support A ha) g)

def originalMatrixEquiv :
    (∀ i, D i) ≃ cellRows c × (∀ j, ZMod (originalPorts R e support A ha j).m) :=
  (originalEquiv R e support A ha D read).trans (latticeCellEquiv c)

theorem originalMatrix (x : ∀ i, D i) :
    latticeCellMatrix c (originalMatrixEquiv R e support A ha D read c x).1
      (originalMatrixEquiv R e support A ha D read c x).2 =
    ((if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
      then 1 else 0 : ℝ) : ℂ) := by
  let P := originalPorts R e support A ha
  let z := originalEquiv R e support A ha D read x
  change probeTensor c z = _
  rw [probeDiagonal]
  change (∏ j, portGate (∃ b : ZMod (P j).m, ∀ s (h : s ∈ (P j).sites),
    z s ⟨j,h⟩ = b)) = _
  rw [prod_portGate]
  have he : (∀ j, ∃ b : ZMod (P j).m, ∀ s (h : s ∈ (P j).sites), z s ⟨j,h⟩ = b) ↔
      ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j := by
    constructor
    · intro hb
      choose b hb using hb
      refine ⟨fun j => (originalLetter A ha j).symm (b j), ?_⟩
      intro i j h
      apply (originalLetter A ha j).injective
      exact (originalEquiv_apply R e support A ha D read x i j h).symm.trans
        ((hb j (e i) ((originalPorts_mem R e support A ha j i).mpr h)).trans
          ((originalLetter A ha j).apply_symm_apply (b j)).symm)
    · rintro ⟨a,ha'⟩ j
      refine ⟨originalLetter A ha j (a j), ?_⟩
      intro s hs
      obtain ⟨i,hi,rfl⟩ := (originalPorts_site R e support A ha j s).mp hs
      exact (originalEquiv_apply R e support A ha D read x i j hi).trans
        (congrArg (originalLetter A ha j) (ha' i j hi))
  rw [he]
  unfold portGate
  split <;> simp

end
end Q484.Tensor
