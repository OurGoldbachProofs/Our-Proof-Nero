import Q484.Upper.ActualError

namespace Q484.Tensor

theorem sampledEpsilon {D U n P : ℕ} {B δ W : ℝ}
    (hd : D ≤ 2^(U/2)) (hn : n ≤ U) (hb : 1 ≤ B) (hδ : 0 ≤ δ)
    (hbase : B + δ ≤ (2:ℝ)^W)
    (hround : δ ≤ (2:ℝ)^(-((P+U+2:ℕ):ℝ)-(((U/2:ℕ):ℝ)+1+W)*(U:ℝ))) :
    (D:ℝ)^n * ((n+1:ℕ):ℝ) * (B+δ)^n * δ ≤ 1/(2:ℝ)^(P+U+2) := by
  have hsize : Fintype.card (Fin D) ≤ 2^(U/2) := by
    simpa only [Fintype.card_fin] using hd
  have hexp : (2:ℝ)^(-((P+U+2:ℕ):ℝ)) ≤ 1/(2:ℝ)^(P+U+2) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, one_div]
  simpa only [Fintype.card_fin] using
    Q484.Upper.actualError hsize hn hb hδ hbase hround hexp

end Q484.Tensor
