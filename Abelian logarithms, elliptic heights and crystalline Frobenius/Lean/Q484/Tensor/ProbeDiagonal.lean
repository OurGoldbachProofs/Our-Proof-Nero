import Q484.Tensor.ProbeLiftFamily
import Q484.Spectral.NetworkProduct
import Q484.Spectral.FullDiagonal

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {A : Type}

def probeIncidence (U : A → FixedPorts r R) (s : Fin r) :
    latticeSiteAlphabet U s ≃ (∀ j, s ∈ (U j).sites → ZMod (U j).m) where
  toFun x j h := x ⟨j,h⟩
  invFun y j := y j.val j.property
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] {U : A → FixedPorts r R} {g : Fin r → ℝ} (d : PortChoice U g)

theorem probeDiagonal (x : ∀ s, latticeSiteAlphabet U s) :
    probeTensor d x =
      siteProduct (d := fun j s => s ∈ (U j).sites → ZMod (U j).m)
        (fun j => fullDiagonal ((U j).sites : Set (Fin r)) (ZMod (U j).m))
        (fun s => probeIncidence U s (x s)) := by
  unfold probeTensor latticeCellMatrix siteProduct
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [prod_portGate]
  have he : (∀ i : ↥((U j).sites.erase (d.star j)),
      (latticeCellEquiv d x).1 j i = (latticeCellEquiv d x).2 j) ↔
      ∃ a : ZMod (U j).m, ∀ s (h : s ∈ (U j).sites), probeIncidence U s (x s) j h = a := by
    constructor
    · intro h
      refine ⟨(latticeCellEquiv d x).2 j, ?_⟩
      intro s hs
      by_cases eq : s = d.star j
      · subst s
        rfl
      exact h ⟨s, Finset.mem_erase.mpr ⟨eq, hs⟩⟩
    · rintro ⟨a,ha⟩ i
      exact (ha i.val (Finset.mem_erase.mp i.property).2).trans
        (ha (d.star j) (d.mem j)).symm
  unfold fullDiagonal
  exact congrArg portGate (propext he)

theorem probeDiagonal_symm (z : ∀ s : Fin r, ∀ j, s ∈ (U j).sites → ZMod (U j).m) :
    probeTensor d (fun s => (probeIncidence U s).symm (z s)) =
      siteProduct (d := fun j s => s ∈ (U j).sites → ZMod (U j).m)
        (fun j => fullDiagonal ((U j).sites : Set (Fin r)) (ZMod (U j).m)) z := by
  rw [probeDiagonal]
  simp only [Equiv.apply_symm_apply]

end
end Q484.Tensor
