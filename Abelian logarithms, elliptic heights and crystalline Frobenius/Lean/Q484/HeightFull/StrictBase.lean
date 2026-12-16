import Q484.HeightFull.WittBase
import Q484.HeightFull.FractionModel

namespace Q484.Height
open NumberField IsLocalRing

theorem strict_base (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (l : ℕ) (hl : l.Prime) (v : Ideal (𝓞 K)) [v.IsMaximal]
    [v.LiesOver (Ideal.span {(l : ℤ)})] [Algebra.IsEtaleAt ℤ v] :
    ∃ (H : IntermediateField K Ω) (O : Type) (_ : CommRing O) (_ : IsDomain O)
      (_ : IsDiscreteValuationRing O) (_ : HenselianLocalRing O)
      (_ : IsAlgClosed (ResidueField O)) (_ : CharP (ResidueField O) l)
      (_ : Algebra O H) (_ : IsFractionRing O H) (base : 𝓞 K →+* O),
      (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) ∧
      Ideal.map base v = maximalIdeal O := by
  have : Fact l.Prime := ⟨hl⟩
  let k := AlgebraicClosure (ZMod l)
  let O := algebraicLocal (WittVector l k)
  obtain ⟨dvr,hensel,uniform⟩ := witt_algebraic_dvr l k
  have : IsAlgClosed (ResidueField O) := algebraicLocal_witt_residue l k
  obtain ⟨base,he⟩ := maximal_base l uniform v
  obtain ⟨char,_,_⟩ := dvr_fibre_arithmetic hl v inferInstance base he
  obtain ⟨H,alg,frac,compat⟩ := exists_fractionModel K Ω base
  exact ⟨H,O,inferInstance,inferInstance,dvr,hensel,inferInstance,char,alg,frac,base,compat,he⟩

end Q484.Height
