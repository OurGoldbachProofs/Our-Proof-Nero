import Q484.Mixed.RadicalInertia
import Q484.Mixed.InertiaRoot
import Q484.Division.Milne

open NumberField Q484.Division

namespace Q484.Mixed

theorem radical_unramified {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] (D F : IntermediateField K Ω)
    [NumberField D] [NumberField F] [IsGalois K D] [IsGalois K F]
    (S B : Finset ℕ) (N : ℕ) (hn : 0 < N)
    (hu : unramifiedOutside K D (S ∪ N.primeFactors))
    (b c : T → 𝓞 K) (y : T → Ωˣ)
    (hy : ∀ i, (y i : Ω) ^ N = algebraMap K Ω ((b i : K) / (c i : K)))
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v)
    (he : F = D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))) :
    unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) := by
  have hDF : D ≤ F := he.symm ▸ le_sup_left
  apply unramifiedOutside_of_inertia
  intro q hq hqS v hv hvq w hw hwv σ hσ x
  simp only [Finset.mem_union, not_or] at hqS
  have hfix := lift_fixes_unramified D F hDF _ hu q hq
    (by simp only [Finset.mem_union, not_or]; exact ⟨hqS.1.1, hqS.2⟩)
    v hv hvq w hw hwv σ hσ
  have hroot (i : T) : σ.liftNormal Ω (y i : Ω) = (y i : Ω) := by
    have mem : (y i : Ω) ∈ F := by
      rw [he]
      exact (show IntermediateField.adjoin K (Set.range (fun i => (y i : Ω))) ≤
        D ⊔ _ from le_sup_right) (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
    let z : F := ⟨y i, mem⟩
    have hz : z ^ N = algebraMap K F ((b i : K) / (c i : K)) := by
      apply Subtype.ext
      exact (map_pow F.val z N).trans (hy i)
    obtain ⟨hb, hc⟩ := hB q hq hqS.1.2 v hv hvq i
    have eq := inertia_root v w hwv σ hσ N hn
      (natCast_notMem_above hn hq hqS.2 v hvq w hwv) _ _ hb hc z hz
    change σ.liftNormal Ω (algebraMap F Ω z) = algebraMap F Ω z
    rw [AlgEquiv.liftNormal_commutes, eq]
  have h := (radical_fixed_iff D y (σ.liftNormal Ω)).mpr ⟨hfix, hroot⟩
  have hx := h (algebraMap F Ω x) (by rw [← he]; exact x.property)
  rw [AlgEquiv.liftNormal_commutes] at hx
  exact (algebraMap F Ω).injective hx

end Q484.Mixed
