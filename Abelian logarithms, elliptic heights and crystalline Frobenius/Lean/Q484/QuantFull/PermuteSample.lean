import Q484.QuantFull.SideBudget
import Q484.Stopping.ActualSampling

namespace Q484.QuantTheta
open Q484.Stopping
open scoped Classical

variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1800000 in
theorem permuteSample (e : J ≃ κ) {h : κ → ℂ} {m k N : ℕ} [NeZero N]
    {S : AddSubgroup (κ → ZMod N)} [Fintype S]
    [Fintype (S.map (permute e N).toAddMonoidHom)] (hs : sampledBounds h m k N S) :
    sampledBounds (h ∘ e) m k N (S.map (permute e N).toAddMonoidHom) := by
  let S' := S.map (permute e N).toAddMonoidHom
  let f : Multiplicative (κ → ZMod N) ≃ Multiplicative (J → ZMod N) :=
    (Multiplicative.toAdd.trans (permute e N).toEquiv).trans Multiplicative.ofAdd
  let g : Multiplicative S → Multiplicative S' := fun x =>
    Multiplicative.ofAdd ⟨permute e N x.toAdd.val, x.toAdd.val, x.toAdd.property, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      exact (permute e N).injective (congrArg (fun x : Multiplicative S' => x.toAdd.val) hab)
    · intro b
      obtain ⟨x,hx,he⟩ := b.toAdd.property
      refine ⟨Multiplicative.ofAdd ⟨x,hx⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      exact Subtype.ext he
  let p := (Equiv.ofBijective g hg).prodCongr (Equiv.refl (Fin m))
  let A := sampleJets (latticePair S) (latticeNode h) m
  let B := sampleJets (latticePair S') (latticeNode (h ∘ e)) m
  have heq : B = A.submatrix p.symm f.symm := by
    ext i j : 1
    obtain ⟨a,rfl⟩ := p.surjective i
    obtain ⟨b,rfl⟩ := f.surjective j
    rw [Matrix.submatrix_apply, p.symm_apply_apply, f.symm_apply_apply]
    have hc : (latticePair S' (f b) (p a).1 : ℂ) = (latticePair S b a.1 : ℂ) := by
      rw [latticePair_apply, latticePair_apply]
      congr 1
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hn : latticeNode (h ∘ e) (f b) = latticeNode h b := by
      rw [latticeNode, latticeNode, integralForm_apply, integralForm_apply]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    simp only [A, B, sampleJets, Matrix.of_apply, hc, hn]
    <;> rfl
  obtain ⟨T,h₁,h₂,hA,hT⟩ := hs
  refine ⟨T.submatrix f.symm p.symm, ?_, ?_, ?_, fun i j => hT _ _⟩
  · change T.submatrix f.symm p.symm * B = 1
    rw [heq, Matrix.submatrix_mul_equiv]
    exact (congrArg (fun W => W.submatrix f.symm f.symm) h₁).trans
      (Matrix.submatrix_one_equiv f.symm)
  · change B * T.submatrix f.symm p.symm = 1
    rw [heq, Matrix.submatrix_mul_equiv]
    exact (congrArg (fun W => W.submatrix p.symm p.symm) h₂).trans
      (Matrix.submatrix_one_equiv p.symm)
  · intro i j
    change ‖B i j‖ ≤ _
    rw [heq]
    exact hA _ _

end Q484.QuantTheta

