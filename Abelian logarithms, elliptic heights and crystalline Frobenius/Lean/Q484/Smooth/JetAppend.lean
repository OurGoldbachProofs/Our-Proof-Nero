import Q484.Smooth.TensorJet
import Q484.Compression.ProductMatrix

namespace Q484.Smooth

open Q484.Compression

variable {R : Type*} [Fintype R] [DecidableEq R] {d : ℕ}

private theorem tensorJetWord_pi (J : ℕ) (w : R → List (Fin d)) :
    tensorJetWord ℂ J w =
      piMatrix (X := fun _ : R => JetIndex d J) (Y := fun _ : R => JetIndex d J)
        (fun r => ((w r).map (jetPartial ℂ J)).prod) := rfl

theorem tensorJetWord_append (J : ℕ) (w v : R → List (Fin d)) :
    tensorJetWord ℂ J (fun r => w r ++ v r) = tensorJetWord ℂ J w * tensorJetWord ℂ J v := by
  simp only [tensorJetWord_pi, piMatrix_mul, List.map_append, List.prod_append]

theorem tensorJetWord_nil (J : ℕ) :
    tensorJetWord ℂ J (fun _ : R => ([] : List (Fin d))) = 1 := by
  simp only [tensorJetWord_pi, List.map_nil, List.prod_nil]
  exact piMatrix_one (fun _ : R => JetIndex d J)

end Q484.Smooth
