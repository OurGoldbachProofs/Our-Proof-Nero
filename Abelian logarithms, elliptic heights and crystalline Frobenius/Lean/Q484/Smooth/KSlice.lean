import Q484.Compression.ChainBudget

namespace Q484.Smooth

variable {K I E S W : Type*} [Field K] [Fintype I] [DecidableEq I]

noncomputable def sliceK (A : S → Matrix I I K) (v : W → List S)
    (out : Matrix E I K) (input : Matrix I E K) (x : W × E × E) : K :=
  (out * ((v x.1).map A).prod * input) x.2.1 x.2.2

private theorem kSlice_mul {P Q : Type*} (σ : K →+* ℂ) (L : Matrix P I K)
    (R : Matrix I Q K) : (L * R).map σ = L.map σ * R.map σ := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem sliceK_map_add (σ : K →+* ℂ) (A C : S → Matrix I I K) (v : W → List S)
    (out : Matrix E I K) (input : Matrix I E K) (x : W × E × E) :
    σ (sliceK (A + C) v out input x) =
      Q484.Compression.slice (fun t => (A t).map σ + (C t).map σ)
        v (out.map σ) (input.map σ) x := by
  have h (l : List S) : (l.map (A + C)).prod.map σ =
      (l.map (fun t => (A t).map σ + (C t).map σ)).prod := by
    induction l with
    | nil =>
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, kSlice_mul, ih]
      have he : ((A + C) s).map σ = (A s).map σ + (C s).map σ := by
        ext i j : 1
        simp [Matrix.map_apply]
      rw [he]
  change (out * ((v x.1).map (A + C)).prod * input).map σ x.2.1 x.2.2 = _
  rw [kSlice_mul, kSlice_mul, h]
  rfl

end Q484.Smooth
