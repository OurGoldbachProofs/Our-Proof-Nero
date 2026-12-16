import Q484.HeightFull.WittResidue
import Q484.HeightFull.ReceiveBase
import Q484.HeightFull.AlgebraicDVR
import Q484.HeightFull.DVRFibre

namespace Q484.Height
open IsLocalRing NumberField

theorem maximal_base {K O : Type} [Field K] [NumberField K]
    [CommRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
    (l : ℕ) [Fact l.Prime] (uniform : maximalIdeal O = Ideal.span {(l : O)})
    (v : Ideal (𝓞 K)) [v.IsMaximal] [hv : v.LiesOver (Ideal.span {(l : ℤ)})]
    [Algebra.IsEtaleAt ℤ v] :
    ∃ base : 𝓞 K →+* O, Ideal.map base v = maximalIdeal O := by
  have : CharP (ResidueField O) l := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).mpr
    rw [← map_natCast (residue O),residue_eq_zero_iff,uniform]
    exact Ideal.subset_span rfl
  obtain ⟨base,h⟩ := integral_etale_base (O := O) l v
  refine ⟨base,le_antisymm (Ideal.map_le_iff_le_comap.mpr h.le) ?_⟩
  rw [uniform,Ideal.span_singleton_le_iff_mem,← map_natCast base]
  apply Ideal.mem_map_of_mem
  have hm : (l : ℤ) ∈ Ideal.span {(l : ℤ)} := Ideal.subset_span rfl
  rw [hv.1] at hm
  change algebraMap ℤ (𝓞 K) (l : ℤ) ∈ v at hm
  simpa using hm

theorem witt_algebraic_dvr (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l]
    [IsAlgClosed k] :
    let O := algebraicLocal (WittVector l k)
    IsDiscreteValuationRing O ∧ HenselianLocalRing O ∧
      maximalIdeal O = Ideal.span {(l : O)} := by
  let W := WittVector l k
  let O := algebraicLocal W
  have : HenselianLocalRing W := (witt_strict l k).1
  have hp : Irreducible (((l : O) : W)) := by
    simpa [O,W] using (WittVector.irreducible l (k := k))
  have : IsDiscreteValuationRing O := algebraicLocal_dvr _ hp
  exact ⟨inferInstance,inferInstance,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (algebraicLocal_irreducible _ hp)⟩

end Q484.Height

