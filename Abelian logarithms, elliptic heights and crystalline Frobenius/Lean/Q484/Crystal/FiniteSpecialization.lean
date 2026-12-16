import Q484.Crystal.FiniteEvaluation
import Q484.Crystal.SeriesEvaluation
import Q484.Crystal.SliceSpecialize

namespace Q484.Crystal
open IsLocalRing PowerSeries WeierstrassCurve

variable {A F K : Type*} [CommRing A] [IsLocalRing A]
  [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  [CompleteSpace F] [CompleteSpace K]

theorem finite_specialization
    (i : A →+* F) (z : K) (hz : ‖z‖ < 1)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (L : IntermediateField F K) [FiniteDimensional F L] (hL : z ∈ L)
    (B : Subring K) [IsLocalRing B] (hB : ∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1)
    (unit : ∀ x : B, IsUnit x ↔ ‖(x : K)‖ = 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (v : Fin 5 → PowerSeries A) (hu : IsUnit (1 + v 0))
    (hv : ∀ j, v j ∈ maximalIdeal (PowerSeries A))
    (eq : sliceChange v hu • W = sliceShift T l (v 4))
    (hs : HasSum (fun n : ℕ => algebraMap F K (i ((v 4).coeff n)) * z ^ n) z) :
    ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ (g X : K) = z ∧
      (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
      ∃ e : VariableChange B, e • W.map g = sliceShift (T.map g) l (g X) ∧
        e.map (residue B) = 1 := by
  obtain ⟨f,hx,hf⟩ := series_evaluation ((algebraMap F K).comp i) hb z hz
  obtain ⟨r,hr'⟩ := finite_evaluation i z L hL f hf
  have norm (s : PowerSeries A) := finite_evaluation_small i z hz ultra hb hr s _ (hf s)
  have mem (s : PowerSeries A) : f s ∈ B := (hB _).mpr
    ⟨hr' s ▸ (r s).property, (norm s).1⟩
  let g := f.codRestrict B mem
  haveI hg : IsLocalHom g := by
    constructor
    intro s h
    by_contra hn
    exact ((norm s).2 hn).ne ((unit _).mp h)
  have fix : g (v 4) = g X := Subtype.ext (((hf (v 4)).unique hs).trans hx.symm)
  refine ⟨g,hg,hx,?_,slice_specialize_local g W T l v hu hv fix eq⟩
  intro a
  apply (hf (C a)).unique
  refine (hasSum_ite_eq (0 : ℕ) (algebraMap F K (i a))).congr_fun ?_
  intro n
  by_cases hn : n = 0 <;> simp [coeff_C,hn]

end Q484.Crystal
