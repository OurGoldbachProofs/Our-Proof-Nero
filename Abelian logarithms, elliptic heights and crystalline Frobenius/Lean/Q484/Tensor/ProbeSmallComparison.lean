import Q484.Tensor.ProbeCode
import Q484.Tensor.ProbeSmallRange

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

abbrev ProbeIndex (δ : Set (ℝ × ℝ) → ℝ) : Type :=
  ↥(Set.range (probeEncode (δ := δ)))

def probeRepresentative {δ : Set (ℝ × ℝ) → ℝ} (i : ProbeIndex δ) :
    FlatCost (finiteHullExtension δ) :=
  Classical.choose i.property

theorem probeSmallComparison {δ : Set (ℝ × ℝ) → ℝ}
    (h : fullComparison (fun F : FlatCost (finiteHullExtension δ) => F.plane)) :
    fullComparison (fun i : ProbeIndex δ => (probeRepresentative i).plane) := by
  intro S _ x hx ap D _ ι _ e J _ support anchor A _ hA read Y hY
  have ho := h S x hx ap D ι e J support anchor A hA read Y hY
  let g := fun (X : ι → ℝ) (F : FlatCost (finiteHullExtension δ)) =>
    finiteHullExtension δ (Set.range x) *
      (log ((F.plane.atSites S x hx ap).value D (fun u => (X (e.symm u) : ℂ))) / log 2)
  have he : (fun X => ⨆ i : ProbeIndex δ, g X (probeRepresentative i)) =
      (fun X => ⨆ F, g X F) := by
    funext X
    refine probeSmallRange probeEncode (g X) ?_
    intro F G hfg
    let V := fun u => (X (e.symm u) : ℂ)
    change finiteHullExtension δ (Set.range x) *
        (log ((F.plane.atSites S x hx ap).value D V) / log 2) =
      finiteHullExtension δ (Set.range x) *
        (log ((G.plane.atSites S x hx ap).value D V) / log 2)
    by_cases hv : V = 0
    · have hz (Q : OrdinarySystem S) : Q.value D V = 0 := by
        rw [hv]
        exact Q.zero D
      rw [hz, hz]
    · rw [← (F.atNormal x hx ap).value D V hv, ← (G.atNormal x hx ap).value D V hv]
      exact probeCodePrice F G hfg S x hx ap D V hv
  exact (congrArg (fun f => exactComparison Y f
    (sSup (Set.range fun ij : S × S => cartesianLength (x ij.1) (x ij.2)))
    (finiteHullExtension δ (Set.range x))) he).mpr ho

end
end Q484.Tensor
