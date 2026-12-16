import Q484.Curve.SchemeTrace
import Q484.Curve.TraceDifference

namespace Q484.Curve
open Module Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

theorem traceRankOfNaturalEquiv {G B : Type} {X : Type*}
    [AddCommGroup G] [AddCommGroup B] [AddCommGroup X]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (tr : G →+ B) (inc : B →+ G) (deg : ∀ y, tr (inc y) = 5 • y)
    (d : X ≃+ tr.ker) :
    finrank ℤ G = finrank ℤ B + finrank ℤ X := by
  obtain ⟨s,b,ib,fb⟩ := free_lattice B
  obtain ⟨r,g,ig,fg⟩ := free_lattice G
  have hr := traceKernelRankFormula tr inc deg g ig fg b ib fb
  rw [(LinearEquiv.ofBijective d.toAddMonoidHom.toIntLinearMap d.bijective).finrank_eq]
  unfold Module.finrank
  rw [rank_of_index_lattice g ig fg, rank_of_index_lattice b ib fb]
  simpa [Module.finrank] using hr

local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)

variable [DecidableEq DescentField] [DecidableEq Ω]
  (A : AbelianVariety ℚ)
  (e : A.pointsOver Ω ≃+ geometricTrace (descentCurve Ω).Point)
  (he : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
    descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
      (e (σ • x)).val (absoluteFive σ j))

abbrev arithmeticTraceKernel {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (tr : X →+ Y) := tr.ker

def schemeTraceKernelEquiv :
    A.points ≃+ arithmeticTraceKernel (X := G) (Y := B) globalPointTrace := by
  let f := kernelEmbedding globalPointTrace algebraicFiveMap (globalPointTrace_sum algebraicFive)
  have hf := kernelEmbedding_injective globalPointTrace algebraicFiveMap
    (globalPointTrace_sum algebraicFive)
  let g := f.codRestrict quinticTraceGroup (fun x => ⟨x,rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ h => hf (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩
  exact (schemeTraceEquiv A e he).trans (AddEquiv.ofBijective g hg).symm

include he in
theorem schemeTraceRankDifference [Module.Finite ℤ G] [Module.Finite ℤ B] :
    finrank ℤ G = finrank ℤ B + finrank ℤ A.points :=
  traceRankOfNaturalEquiv («G» := G) («B» := B) globalPointTrace
    (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree
    (schemeTraceKernelEquiv A e he)

include he in
theorem schemeTraceRankTwoIff [Module.Finite ℤ G] [Module.Finite ℤ B] :
    finrank ℤ A.points = 2 ↔ finrank ℤ G = finrank ℤ B + 2 := by
  rw [schemeTraceRankDifference A e he, Nat.add_left_cancel_iff]

end
end Q484.Curve
