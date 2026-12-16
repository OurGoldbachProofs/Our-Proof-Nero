import Q484.CompareFull.TransportLabels
import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalSignedResidue
import Q484.Smooth.GlobalReindex
import Q484.TraceNext.LiftPassive

namespace Q484.CompareFull
open Q484.Smooth Q484.Corners Q484.Compression Q484.Tensor Q484.TraceNext
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem transport_shift {T Y Y' I G A : Type} [DecidableEq T] [DecidableEq Y] [DecidableEq Y']
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    (p : Y ≃ Y') (i : I) (M : Matrix (A × G) (A × G) ℂ) :
    (originalShift T Y i M).submatrix (p.symm.prodCongr (Equiv.refl _))
      (p.symm.prodCongr (Equiv.refl _)) = originalShift T Y' i M := by
  ext x y : 1
  simp [originalShift, originalEquiv, registerShift]

variable {α β σ G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    {N d : ℕ} [NeZero N]

theorem transport_jet (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → ℂ)
    (χ : α × β → G → G →* ℂˣ) (κ : (ZMod N)ˣ)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) (s : ℤ) :
    globalJet full m L J v χ (ZMod.stdAddChar κ.val ^ s) q l =
      globalJet full m L J v χ (ZMod.stdAddChar (1 : ZMod N) ^ s)
        (globalFrequencies κ (↑g⁻¹) q) (globalRelabel κ g.val l) := by
  have he (a : α × β → G) :
      (ZMod.stdAddChar κ.val ^ s) ^ (globalResidue l (fun r => q r (a r))).val =
      (ZMod.stdAddChar (1 : ZMod N) ^ s) ^ (globalResidue (globalRelabel κ g.val l)
        (fun r => globalFrequencies κ (↑g⁻¹) q r (a r))).val := by
    exact (globalSignedResidue κ g.val l (fun r => q r (a r))
      (fun r => globalFrequencies κ (↑g⁻¹) q r (a r))
      (fun r => globalFrequencies_mul κ g.val (↑g⁻¹) q g.inv_mul r (a r))
      (RingHom.id ℂ) _ rfl s).trans
      (globalSignedRoot (RingHom.id ℂ) _ (N := N) rfl s _).symm
  unfold globalJet
  simp only [he]

theorem transport_right (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → ℂ)
    (χ : α × β → G → G →* ℂˣ) (κ : (ZMod N)ˣ)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (q : α × β → G → Fin d → ZMod N) (s : ℤ)
    {P P' : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop}
    [DecidableEq (Subtype P)] [DecidableEq (Subtype P')]
    (p : Subtype P ≃ Subtype P') (hp : ∀ l, (p l).val = globalRelabel κ g.val l.val) :
    (globalBlocks (fun x : Subtype P =>
      globalJet full m L J v χ (ZMod.stdAddChar κ.val ^ s) q x.val)).submatrix
        (p.symm.prodCongr (Equiv.refl _)) (p.symm.prodCongr (Equiv.refl _)) =
    globalBlocks (fun x : Subtype P' =>
      globalJet full m L J v χ (ZMod.stdAddChar (1 : ZMod N) ^ s)
        (globalFrequencies κ (↑g⁻¹) q) x.val) := by
  symm
  apply globalBlocks_relabel p.symm
  intro l
  rw [transport_jet full m L J v χ κ g q (p.symm l).val s, ← hp, p.apply_symm_apply]

#print axioms transport_shift
#print axioms transport_right
end
end Q484.CompareFull
