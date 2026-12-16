import Q484.CompareFull.TransportLetters

namespace Q484.CompareFull
open Q484.Smooth Q484.Corners Q484.Compression Q484.Tensor Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k d N m L J : ℕ} [NeZero N] {β σ G Ξ : Type}
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Group G] [Fintype G] [DecidableEq G]
    (κ : (ZMod N)ˣ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (full : Finset σ)

local notation "Y₀" => Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N)))
local notation "Y₁" => Subtype (allowedLabels β (relabelGroup g S : Set ((Fin k → Fin d) → ZMod N)))
local notation "T₁" => RetainedBox full m L
local notation "I" => (Fin k × β)
local notation "X₀" => (Y₀ × ((T₁ × (I → G)) × (I → JetIndex d J)))

/-- A single simultaneous change of labels transports all letters. In
particular the active one-register matrix need not be altered. -/
theorem transport_family (hs : S.index = m)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → ℂ)
    (χ : I → G → G →* ℂˣ) (q : I → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (s : Ξ → ℤ) (shift : Ξ → Prop) (reg : Ξ → I)
    (Z : Ξ → Matrix X₀ X₀ ℂ)
    (right : ∀ l, ¬shift l → Z l = globalBlocks (fun x : Y₀ =>
      globalJet full m L J (fun i j => (s l : ℂ)*v i j) χ (ZMod.stdAddChar κ.val ^ s l) q x.val)) :
    (relabelGroup g S).index = m ∧
    (∀ r, Function.Bijective (globalFrequencies κ (↑g⁻¹) q r)) ∧
    ∃ p : Y₀ ≃ Y₁, (∀ l, (p l).val = globalRelabel κ g.val l.val) ∧
      let f := p.symm.prodCongr (Equiv.refl ((T₁ × (I → G)) × (I → JetIndex d J)))
      let Z' := fun l => (Z l).submatrix f f
      (∀ l M, Z l = originalShift T₁ Y₀ (reg l) M →
        Z' l = originalShift T₁ Y₁ (reg l) M) ∧
      ∀ l, ¬shift l → Z' l = globalBlocks (fun x : Y₁ =>
        globalJet full m L J (fun i j => (s l : ℂ)*v i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l)
          (globalFrequencies κ (↑g⁻¹) q) x.val) := by
  obtain ⟨p,hp⟩ := transport_labels κ g S β
  refine ⟨transport_index g S hs,fun r =>
    globalFrequencies_bijective κ g.val (↑g⁻¹) q g.inv_mul r (hq r),p,hp,?_⟩
  intro f Z'
  constructor
  · intro l M he
    unfold Z'
    rw [he]
    exact transport_shift p (reg l) M
  · intro l hl
    unfold Z'
    rw [right l hl]
    exact transport_right full m L J (fun i j => (s l : ℂ) * v i j) χ κ g q (s l) p hp

#print axioms transport_family
end Q484.CompareFull
