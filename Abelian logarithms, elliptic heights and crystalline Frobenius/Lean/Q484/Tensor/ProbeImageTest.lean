import Q484.Tensor.ProbeImage
import Q484.Tensor.ProbeFour

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

structure ImageTest (s : Finset (ℝ × ℝ)) (origin : ℝ × ℝ) (ok : ProbeImage → Prop)
    (V : ProbeImage → ℝ) (b : ℝ) : Prop where
  bounded : ∃ C, ∀ f, ok f → V f ≤ C
  flat : probeFlatLimit s origin cartesianLength (fun _ => ok) ProbeImage.metric V b

theorem imageTestGrid {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (origin : ℝ × ℝ) (ok : ProbeImage → Prop)
    (Z E G J : ProbeImage → ℝ) (M A L η : ℝ) (hη : 0 < η)
    (hz : ImageTest (Finset.univ.image p) origin ok Z M)
    (he : ImageTest (Finset.univ.image p) origin ok E A)
    (hg : ImageTest (Finset.univ.image p) origin ok G A)
    (hj : ImageTest (Finset.univ.image p) origin ok J L) :
    ∃ (s : Finset (ℝ × ℝ)) (n r : ℕ) (idx : ↥s ≃ Fin r) (x : Fin r → ℝ × ℝ)
      (e : S ↪ Fin r), Function.Injective x ∧ (∀ i, x (idx i) = i.val) ∧
      (∀ i, x (e i) = p i) ∧ 0 ≤ probeWeight s n cartesianLength ∧
      ∀ f, ok f →
        let loss := probeWeight s n cartesianLength - probeWeight s n f.metric
        0 ≤ loss ∧ Z f ≤ M + η + loss ∧ E f ≤ A + η + loss ∧
          G f ≤ A + η + loss ∧ J f ≤ L + η + loss := by
  obtain ⟨cz,hz'⟩ := hz.bounded
  obtain ⟨ce,he'⟩ := he.bounded
  obtain ⟨cg,hg'⟩ := hg.bounded
  obtain ⟨cj,hj'⟩ := hj.bounded
  obtain ⟨s,n,hs,h⟩ := probe_four (Finset.univ.image p) origin cartesianLength
    (fun _ => ok) ProbeImage.metric Z E G J cz ce cg cj M A L η hη
    (fun _ f _ i _ j _ => f.short i j) (fun _ _ _ _ _ hf => hf)
    (fun _ _ => hz') (fun _ _ => he') (fun _ _ => hg') (fun _ _ => hj')
    hz.flat he.flat hg.flat hj.flat
  let idx := Fintype.equivFin ↥s
  let x := fun i => (idx.symm i).val
  have hsub : Finset.univ.image p ⊆ s :=
    (@Finset.subset_insert _ (fun _ _ => Classical.propDecidable _) origin (Finset.univ.image p)).trans hs
  let inc : S ↪ ↥s := ⟨fun i => ⟨p i,hsub
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩,
    fun _ _ heq => hp (congrArg Subtype.val heq)⟩
  refine ⟨s,n,_,idx,x,inc.trans idx.toEmbedding,Subtype.val_injective.comp idx.symm.injective,
    ?_,?_,?_,h⟩
  · intro i
    simp [x]
  · intro i
    change (idx.symm (idx (inc i))).val = _
    rw [idx.symm_apply_apply]
    rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

end
end Q484.Tensor
