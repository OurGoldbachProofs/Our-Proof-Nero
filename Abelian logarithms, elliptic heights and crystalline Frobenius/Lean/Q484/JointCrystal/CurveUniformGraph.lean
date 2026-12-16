import Q484.JointCrystal.CurveGraphClear
import Q484.JointCrystal.CurveGraphCleared
import Q484.JointCrystal.CurveExceptionalUnit

open NumberField MvPolynomial
namespace Q484.JointCrystal

theorem curve_uniform_graph_units {K I J : Type} [Field K] [NumberField K] [Finite J]
    (P : J → MvPolynomial I K) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ (x : I → Localization.AtPrime w) (a b : J),
          let y := fun t => curveFrameInclusion w (x t)
          aeval y (P a) * aeval y (P b) = (1 : F) →
          ∃ u : (Localization.AtPrime w)ˣ, aeval y (P a) = curveFrameInclusion w u := by
  obtain ⟨d,hd,Q,hQ⟩ := curveGraphClear P
  obtain ⟨S,hS,hgood⟩ := curve_exceptional_unit d hd
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv x a b y hp
  let j := (algebraMap (𝓞 F) (Localization.AtPrime w)).comp (algebraMap (𝓞 K) (𝓞 F))
  have comm : ∀ z, (curveFrameInclusion w).toRingHom (j z) =
      algebraMap K F (algebraMap (𝓞 K) K z) := by
    intro z
    change curveFrameInclusion w (algebraMap (𝓞 F) (Localization.AtPrime w)
      (algebraMap (𝓞 K) (𝓞 F) z)) = _
    rw [(curveFrameInclusion w).commutes]
    rfl
  exact curve_graph_cleared_unit (algebraMap (𝓞 K) K) j
    (curveFrameInclusion w).toRingHom comm (curve_inclusion_injective w) x d
    (hgood q hq hn v hv hvq F w) (P a) (P b) (Q a) (Q b) (hQ a) (hQ b) hp

end Q484.JointCrystal
