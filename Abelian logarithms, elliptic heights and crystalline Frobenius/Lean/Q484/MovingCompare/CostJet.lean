import Q484.Upper.SelectedChain
import Q484.Tensor.Block

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression

theorem jetBound {K A I H L S : Type} [Field K] [DecidableEq A] [DecidableEq I]
    [Fintype H] [DecidableEq H]
    (σ : K →+* ℂ) (terms : S → List (K × List L)) (M : L → A → Matrix H H ℂ)
    {B P E : ℝ} (hB : 1 ≤ B) (hm : ∀ l a j k, ‖M l a j k‖ ≤ B)
    (hs : ∀ a, stationCost (Fintype.card H) B ((terms a).map fun c => (σ c.1,c.2)) ≤ P)
    (hp : 0 ≤ P) (he : P * B ≤ E) :
    ∀ a j l, ‖repeatedBlock I (Matrix.blockDiagonal (fun b =>
      station (fun z => M z b) ((terms a).map fun c => (σ c.1,c.2)))) j l‖ ≤ E := by
  rintro a ⟨⟨j,b⟩,i⟩ ⟨⟨k,c⟩,i'⟩
  have h0 := zero_le_one.trans hB
  have hE := (mul_nonneg hp h0).trans he
  have h (v : A) := (selected_station_norm (fun z => M z v) B hB
    (fun z => hm z v) _ j k).trans ((mul_le_mul_of_nonneg_right (hs a) h0).trans he)
  simp only [repeatedBlock, Matrix.blockDiagonal_apply]
  split_ifs <;> first | exact h _ | simpa only [norm_zero] using hE

end Q484.MovingCompare
